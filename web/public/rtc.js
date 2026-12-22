import {version} from "./host.js"

export async function signal(data, signal) {
  const res=await fetch("/signal",{method:"POST",headers:{"Content-Type":"application/json"},
    body:JSON.stringify(data),signal})
  if(!res.ok) throw Error(res.status===403?"招待が期限切れか、すでに使用されています。":"接続情報を交換できません。")
  return res.json()
}

// One invitation, one guest. A new connection has a new generation; late
// answers, channel callbacks and responses from an older attempt are ignored.
export function link(session, host, callbacks) {
  const controller = new AbortController()
  const {room,secret,iceServers,iceTransportPolicy}=session
  const post=(op,message)=>signal({room,secret,op,message},controller.signal)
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
    if(connected) callbacks.offline()
    closePeer()
    id=m.id
    const peer=new RTCPeerConnection({iceServers,iceTransportPolicy})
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
  function stop(){ disposed=true;controller.abort();closePeer() }
  listen()
  if(!host)retry()
  return {write,stop}
}
