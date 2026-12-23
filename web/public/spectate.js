import {signal} from "./rtc.js"
import {live} from "./viewer.js"
import {resultText} from "./snapshot.js"

const $=s=>document.querySelector(s)
const label=m=>"紅　"+(m.seat?m.guest:m.host)+"　対　青　"+(m.seat?m.host:m.guest)

export function spectating(expired) {
  const panel=$("#live"),list=$("#liveList"),status=$("#liveStatus")
  let pending,watching
  function clear() {
    pending?.abort()
    pending=null
    $("#refreshLive").disabled=false
    list.replaceChildren()
    status.textContent=""
    if(watching && !watching.signal.aborted) {
      watching.end("観戦を終了しました。")
      $("#viewer").close()
    }
    watching=null
  }
  async function watch(match) {
    const view=watching=live(label(match))
    let last=-1,timer
    const done=()=>view.signal.aborted || watching!==view
    view.signal.addEventListener("abort",()=>{
      clearTimeout(timer)
      if(watching===view) {watching=null;refresh()}
    })
    async function poll() {
      if(done()) return
      try {
        const row=await signal({op:"watch",room:match.room},AbortSignal.any([view.signal,AbortSignal.timeout(10000)]))
        if(done()) return
        if(!row) return view.end("この対戦は終了したか、観戦できなくなりました。")
        if(last!==row.n) {
          last=row.n
          view.update(row.step)
        }
        if(!resultText(row.step)) timer=setTimeout(poll,3000)
      } catch(e) {
        if(done()) return
        if(e.status===401) {clear();expired();return}
        view.end("接続を確認して一覧から開き直してください。")
      }
    }
    await poll()
  }
  async function refresh() {
    if(!panel.open || panel.hidden || pending) return
    pending=new AbortController()
    const abort=pending.signal
    $("#refreshLive").disabled=true
    status.textContent="対戦を確認中…"
    try {
      const rows=await signal({op:"watch"},abort)
      if(abort.aborted) return
      list.replaceChildren(...rows.map(row=>{
        const button=document.createElement("button")
        button.textContent=label(row)+(row.audience==="friends"?"　友人のみ":"")+"　観戦"
        button.onclick=()=>watch(row)
        return button
      }))
      status.textContent=rows.length?"観戦中は3秒ごとに盤面を更新します。":"観戦できる対戦はありません。"
    } catch(e) {
      if(abort.aborted) return
      if(e.status===401) expired()
      else status.textContent=e.message
    } finally {
      if(!abort.aborted) {pending=null;$("#refreshLive").disabled=false}
    }
  }
  panel.ontoggle=()=>panel.open?refresh():clear()
  $("#refreshLive").onclick=refresh
  $("#lobby").addEventListener("close",clear)
  return show=>{clear();panel.open=false;panel.hidden=!show}
}
