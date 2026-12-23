import {publicBoard} from "./draw.js"
import {resultText,actions} from "./snapshot.js"

const $=s=>document.querySelector(s)
const viewer=$("#viewer"),board=$("#publicBoard"),slider=$("#seek")
export const caption=s=>"ターン "+s.view.turn+"　"+(resultText(s) ||
  (s.by==null?"":s.by?"青　":"紅　")+actions[s.action]+
  (s.action==="auto"?"　"+({draw:"ドロー",refresh:"リフレッシュ",main:"メイン",combat:"戦闘",window:"カットイン"}[s.view.phase] || "進行"):""))

let timer
function pause() {
  clearInterval(timer)
  timer=null
  $("#play").textContent="再生"
}
viewer.addEventListener("close",()=>{
  pause()
  board.replaceChildren()
  $("#prev").onclick=$("#next").onclick=$("#play").onclick=slider.oninput=null
})
$("#closeViewer").onclick=()=>viewer.close()
board.addEventListener("click",pause)
board.addEventListener("contextmenu",pause)

function display(step) {
  publicBoard(board,step.view)
  $("#moment").textContent=caption(step)
}

export function replay(title,steps) {
  if(!steps.length) return
  let i=0
  const last=steps.length-1
  $("#viewerTitle").textContent="リプレイ"
  $("#versus").textContent=title
  $("#playback").hidden=false
  slider.max=last
  $("#play").disabled=slider.disabled=!last
  function show(pos) {
    i=Math.max(0,Math.min(last,pos))
    slider.value=i
    $("#prev").disabled=i===0
    $("#next").disabled=i===last
    $("#progress").textContent=(i+1)+" / "+steps.length
    display(steps[i])
    if(i===last) pause()
  }
  slider.oninput=()=>{pause();show(+slider.value)}
  $("#prev").onclick=()=>{pause();show(i-1)}
  $("#next").onclick=()=>{pause();show(i+1)}
  $("#play").onclick=()=>{
    if(timer) return pause()
    if(i===last) show(0)
    $("#play").textContent="一時停止"
    timer=setInterval(()=>show(i+1),1500)
  }
  show(0)
  viewer.showModal()
}

export function live(title) {
  $("#viewerTitle").textContent="観戦中"
  $("#versus").textContent=title
  $("#moment").textContent="盤面を取得中…"
  $("#playback").hidden=true
  viewer.showModal()
  const abort=new AbortController()
  viewer.addEventListener("close",()=>abort.abort(),{once:true})
  return {
    signal:abort.signal,
    update(step) {
      display(step)
      if(resultText(step)) $("#viewerTitle").textContent="対戦終了"
    },
    end(message) {
      board.replaceChildren()
      $("#viewerTitle").textContent="観戦終了"
      $("#moment").textContent=message
    }
  }
}
