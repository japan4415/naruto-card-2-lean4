import {signal} from "./rtc.js"

const $=s=>document.querySelector(s)
const labels={friend:"友人",incoming:"届いた申請",outgoing:"申請中"}

export function friends(refresh,expired) {
  const panel=$("#friends"), list=$("#people"), status=$("#friendStatus")
  let pending
  function clear() {
    pending?.abort()
    pending=null
    panel.inert=false
    list.replaceChildren()
    $("#friendCode").value=$("#theirCode").value=status.textContent=""
  }
  function row({name,code,state}) {
    const item=document.createElement("div")
    item.className="person"
    const title=document.createElement("strong")
    title.textContent=name
    const info=document.createElement("small")
    info.textContent=labels[state]+"　"+code
    title.append(info)
    item.append(title)
    function button(label,action) {
      const b=document.createElement("button")
      b.textContent=label
      b.onclick=()=>{
        if(state==="friend" && !confirm(name+" さんを友人から削除しますか？")) return
        run(action,code)
      }
      item.append(b)
    }
    if(state==="incoming") button("承認","accept")
    if(state==="friend") button("削除","remove")
    else if(state==="incoming") button("辞退","decline")
    else button("取消","cancel")
    return item
  }
  async function run(action,code) {
    if(pending || !panel.open) return
    pending=new AbortController()
    const abort=pending.signal
    panel.inert=true
    status.textContent="確認中…"
    try {
      let message=""
      if(action!=="list") {
        const {changed}=await signal({op:"friends",action,code},abort)
        if(abort.aborted) return
        message=changed ? ({request:"申請を送りました。",accept:"友人になりました。",remove:"一覧を更新しました。"})[action] :
          "変更できませんでした。コードと申請状況を確認してください。"
        if(changed) {$("#theirCode").value="";refresh()}
      }
      const data=await signal({op:"friends",action:"list"},abort)
      if(abort.aborted) return
      $("#friendCode").value=data.code
      list.replaceChildren(...data.people.map(row))
      status.textContent=message || (data.people.length?"":"友人や申請はありません。")
    } catch(e) {
      if(abort.aborted) return
      if(e.status===401) expired()
      else status.textContent=e.message
    } finally {
      if(!abort.aborted) {pending=null;panel.inert=false}
    }
  }
  $("#copyCode").onclick=async()=>{
    $("#friendCode").select()
    try {await navigator.clipboard.writeText($("#friendCode").value);status.textContent="コピーしました。"}
    catch {status.textContent="選択したコードをコピーしてください。"}
  }
  $("#friendForm").onsubmit=e=>{
    e.preventDefault()
    run("request",$("#theirCode").value.trim().toLowerCase())
  }
  $("#refreshFriends").onclick=()=>run("list")
  panel.ontoggle=()=>panel.open ? run("list") : clear()
  $("#lobby").addEventListener("close",()=>{panel.open=false;clear()})
  return show=>{
    panel.open=false
    panel.hidden=!show
    clear()
  }
}
