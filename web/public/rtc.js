import {version} from "./host.js"

export async function signal(data, signal) {
  const res=await fetch(data.op==="record"?"/signal/record":"/signal",{method:"POST",headers:{"Content-Type":"application/json"},
    body:JSON.stringify(data),signal})
  if(res.status===401) throw Object.assign(Error("もう一度パスキーでログインしてください。"),{status:401})
  if(res.status===409) throw Object.assign(Error(data.op==="create"?"ほかのタブで募集中のロビーがあります。" :
    data.op==="cancel"?"対戦相手が参加しました。" : "このロビーの募集は終了しました。"),{status:409})
  if(res.status===429) throw Error("接続が集中しています。1分ほど待ってから再試行してください。")
  if(res.status===403 && data.op==="cancel") return {closed:true}
  if(res.status===403 && data.op==="enter") throw Error("このロビーの募集は終了しました。")
  if(res.status===403 && data.op==="resume") throw Error("参加時のアカウントと部屋の有効期限を確認してください。")
  if(!res.ok) throw Error(res.status===403?"招待の有効期限、使用状況、友人限定の設定を確認してください。":"接続情報を交換できません。")
  return res.json()
}

// One invitation, one guest. A new connection has a new generation; late
// answers, channel callbacks and responses from an older attempt are ignored.
export function link(session, host, callbacks) {
  const controller = new AbortController()
  const {room,secret,iceServers,iceTransportPolicy}=session
  let socket, reconnect, advertising=host && session.listed
  const post=async(op,message)=>{
    if(!session.socket) return signal({room,secret,op,message},controller.signal)
    if(socket?.readyState!==WebSocket.OPEN) throw Error("接続を待っています。")
    socket.send(JSON.stringify(message))
  }
  let pc, channel, id, timer, connected=false, disposed=false
  function closePeer() {
    clearTimeout(timer)
    connected=false
    const old=pc
    pc=channel=null
    old?.close()
  }
  function write(message) {
    if(channel?.readyState!=="open") return false
    const text=JSON.stringify(message)
    if(text.length>60000 || channel.bufferedAmount>524288) { lost();return false }
    try {channel.send(text);return true} catch {lost();return false}
  }
  function lost() {
    if(disposed) return
    closePeer()
    callbacks.offline()
    if (!host) timer=setTimeout(retry,1500)
  }
  async function retry() {
    if (disposed || host) return
    if (session.socket && socket?.readyState!==WebSocket.OPEN) return
    closePeer()
    id=crypto.randomUUID()
    timer=setTimeout(lost,28000)
    try {await post("send",{type:"ready",id})} catch {lost()}
  }
  function attach(peer,ch) {
    if(peer!==pc || channel || ch.label!=="table") {ch.close();return}
    channel=ch
    ch.onopen=()=>{if(pc===peer) write({type:"hello",version})}
    ch.onclose=ch.onerror=()=>{if(pc===peer) lost()}
    ch.onmessage=async event=>{
      if(pc!==peer)return
      try {
        if(typeof event.data!=="string" || event.data.length>(host?4096:60000)) throw Error("size")
        const data=JSON.parse(event.data)
        if(!connected){
          if(data?.type!=="hello" || data.version!==version) {
            stop()
            callbacks.error("対戦形式かルール版が異なります。")
            return
          }
          clearTimeout(timer)
          connected=true
          await callbacks.online()
        } else {
          await callbacks.message(data, value=>pc===peer && write(value))
        }
      } catch (error) {
        if(pc===peer) {lost();callbacks.error(error.message)}
      }
    }
  }

  async function negotiate(m) {
    if(m.type==="answer" && host && pc && m.id===id && pc.signalingState==="have-local-offer") {
      await pc.setRemoteDescription({type:"answer",sdp:m.sdp})
      return
    }
    if(host ? m.type!=="ready" : (m.type!=="offer" || m.id!==id))return
    if(host && !connected) {advertising=false;callbacks.matching?.()}
    if(connected) callbacks.offline()
    closePeer()
    id=m.id
    const peer=new RTCPeerConnection({iceServers:session.socket?m.iceServers:iceServers,iceTransportPolicy})
    pc=peer
    timer=setTimeout(lost,25000)
    peer.onconnectionstatechange=()=>{
      if(pc===peer && ["disconnected","failed","closed"].includes(peer.connectionState))lost()
    }
    if(host) attach(peer,peer.createDataChannel("table",{ordered:true}))
    else {
      peer.ondatachannel=e=>attach(peer,e.channel)
      await peer.setRemoteDescription({type:"offer",sdp:m.sdp})
    }
    await peer.setLocalDescription()
    if(peer.iceGatheringState!=="complete") {
      await new Promise(resolve=>{
        const limit=setTimeout(resolve,7000)
        peer.onicegatheringstatechange=()=>{
          if(peer.iceGatheringState==="complete"){clearTimeout(limit);resolve()}
        }
      })
    }
    if(pc===peer) {
      const {type,sdp}=peer.localDescription
      await post("send",{type,id,sdp})
    }
  }
  async function listen(){
    while(!disposed) {
      try {
        const message=await post("listen")
        if(message && !disposed)await negotiate(message)
      } catch(error) {
        if(disposed) return
        if(!connected)callbacks.error(error.message)
        await new Promise(resolve=>setTimeout(resolve,3000))
      }
    }
  }
  function connectSocket() {
    if(disposed)return
    const url=new URL("/signal/"+room,location.origin)
    url.protocol=location.protocol==="https:"?"wss:":"ws:"
    const ws=new WebSocket(url,["table",secret])
    socket=ws
    let heartbeat, pong=true
    ws.onopen=()=>{
      heartbeat=setInterval(()=>{
        if (!pong) return ws.close()
        pong=false
        if(ws.readyState===WebSocket.OPEN) ws.send(advertising?"waiting":"ping")
      },30000)
      if(!host && !connected && !pc) retry()
    }
    ws.onmessage=async({data})=>{
      if(disposed || ws!==socket)return
      if(data==="pong"){pong=true;return}
      try {
        const message=JSON.parse(data)
        if(message.type==="listed" || message.type==="unlisted") {
          if(advertising) callbacks.published(message.type==="listed")
          return
        }
        if(message.type==="host-online") {
          if(!host && !connected) retry()
        } else await negotiate(message)
      } catch {
        if(ws===socket && !connected) lost()
      }
    }
    ws.onclose=event=>{
      clearInterval(heartbeat)
      if(disposed || ws!==socket)return
      socket=null
      if(advertising) callbacks.published(false)
      if([4000,4001,1008].includes(event.code)) {
        stop()
        callbacks.offline()
        callbacks.error(event.code===4001?"別の接続でこの席に復帰しました。":"接続期限が切れました。新しい部屋を作成してください。")
        return
      }
      if(!connected) callbacks.error("接続情報を再取得しています。")
      reconnect=setTimeout(connectSocket,2500)
    }
  }
  function stop(){
    disposed=true
    clearTimeout(reconnect)
    controller.abort()
    socket?.close()
    closePeer()
  }
  if(session.socket) connectSocket()
  else {
    listen()
    if(!host)retry()
  }
  return {write,stop}
}
