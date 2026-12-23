import { signal, link } from "./rtc.js"
import { record,archives } from "./records.js"
import { accounts } from "./account.js"
import { matching, preferences } from "./matching.js"
import { engine, Match, delivery } from "./host.js"
import { draw, panel, cards, enlarge, previewCard } from "./draw.js"
import { clearMotion, feedback, returnCard } from "./feedback.js"
import { actionHints, fillPayment, placement, targets } from "./guide.js"

const $ = s => document.querySelector(s)
const status = message => $("#status").textContent = message
const tell = message => $("#notice").textContent = message
const fresh = () => ({source:"",kind:"",cost:[],targets:[]})
let match, frame, local = true, sending = false, connected = true, ui = fresh(), hand = []
let sendRemote, disconnect, lastRequest = 0
let drawTimer, clockTimer, due, feedbackTimer
const handOrder = [null,null]
const modes = {main:"メイン",window:"カットイン",choice:"効果の選択",won:"対戦終了"}
const prompts = {top:"山札の上に戻す手札を選びます",exile:"除外する手札を選びます",
  block:"対象のリーダーかキャラクターを選びます",search:"登場させる札を選びます",inspect:"山札の上の札を確認します"}
const reasons = {
  "first turn":"最初のターンには攻撃できません。","entered this turn":"登場したターンには攻撃できません。",
  "attacker rested":"レスト中の札は攻撃できません。","leader rested":"リーダーがレスト中です。",
  "target active":"攻撃できるのはレスト中のキャラクターかリーダーです。",
  "support timing or cost":"発動のタイミングかチャクラの枚数を確認してください。",
  "already used":"このターンはすでに使用しました。","chakra":"表のチャクラを必要枚数選んでください。",
  "multiple support resolution order":"複数のサポートの解決順が未確定です。",
  "attack prohibited":"このターンは攻撃を封じられています。",
  "first attack with haste":"最初のターンの速攻は裁定待ちです。","input":"対象か操作できる席を確認してください。",
  "immediate use with full support area":"サポートが5枚あるときの即時発動は裁定待ちです。",
  "empty deck on reveal":"公開する札が山札にありません。",
  "empty deck on inspection":"確認する札が山札にありません。",
  "deck exhaustion during draw":"ドローに必要な枚数が足りません。",
  "first personal turn":"自分の2ターン目から回復できます。",
  "summon rested":"登場カードが横向きです。次の自分のターンに起きます。",
  "unmarked repeat":"同じ能力を再び使えるか未確定です。",
  "already activated":"このカードは発動済みです。",
  "definition of same card":"同じカードとみなす条件が未確定です。",
  "shuffle after search":"検索後にシャッフルするか未確定です。",
  "insufficient power":"EX登場に必要なパワーが足りません。",
  "own field":"自分の前列から選んでください。",
  "own character":"自分のキャラクターを選んでください。",
  "character type":"その札は対象に選べません。",
  "rested character targets":"横向きのキャラクターを選んでください。",
  "stale":"局面が進みました。現在の盤面から選び直してください。",
}
const selected = () => frame && cards(frame.view).find(c=>c.key===ui.source)
const toggle = (xs,x) => xs.includes(x) ? xs.filter(v=>v!==x) : [...xs,x]
const ownTurn = () => frame.view.player === frame.view.self.seat
function cancel() { ui=fresh(); tell(""); render() }

function payment(c) {
  if (ui.kind==="support") return c?.support?.cost
  if (ui.kind==="main") return c?.mainCost
}

function render() {
  if (!frame) return
  hidePeek()
  const restore=$("#panel").contains(document.activeElement) && document.activeElement.matches(":focus-visible")
  const v = frame.view, c = selected(), mine = ownTurn()
  const ended=!!frame.result || v.winner!==null
  const ready = (connected || ended) && !sending && !drawTimer && !frame.stopped
  $("#surrender").hidden=ended || !!frame.stopped
  $("#surrender").disabled=!ready
  const play = ready && mine && !frame.opening && !ended
  const main = play && v.phase==="main"
  const inHand = c?.key.startsWith("H")
  const place=placement(v,c)
  const canSet=main && place.slots && !ui.kind
  const canSummon=main && place.field && !ui.kind
  const issue=v.hints.support?.[c?.key]?.issue
  const options=play?targets(v,c,ui.kind):[]
  const hints=play && !c ? actionHints(v) : new Map()
  const cost=play ? payment(c) : undefined
  const buttons = []
  const add = (...args) => buttons.push(args)
  const confirm = (label,kind,disabled=false,extra={})=>add(label,()=>send(kind,extra),"primary",disabled)
  const pick = (kind) => {ui={...fresh(),source:ui.source,kind}; render()}
  let heading = modes[v.phase] || "処理中"
  let description = mine ? (v.phase==="window"?"あなたが応答できます":"あなたの操作です") : "相手の操作を待っています"
  let hint = ""
  let requiredTargets=0
  if (play && !c && v.phase==="window") {
    const available = v.self.support.find(slot=>slot && hints.has(slot.face.key))
    if (available) {
      hint="光っている伏せ札を選んで応答できます。"
      add("伏せ札を確認",()=>select(available.face.key),"primary")
    }
  }
  if(ended) {
    heading="対戦終了"
    const winner=frame.result ? frame.result.winner : v.winner
    const reason=frame.result?.reason==="timeout"?"時間切れ　":frame.result?"サレンダー　":""
    description=winner==null?"両者が時間切れで引き分け":reason+(local?(winner?"青":"紅")+"の勝利":winner===v.self.seat?"あなたの勝利":"相手の勝利")
    add("ロビーに戻る",()=>{backToDirectory();showLobby()},"primary")
  }
  else if (!connected) { heading="接続待ち"; description="接続が戻るまでこの局面を維持します。" }
  else if (frame.stopped) {
    heading=({unresolved:"裁定待ち",unsupported:"未対応",illegal:"自動処理を停止"})[frame.stopped.kind]
    description=frame.stopped.message+" 勝敗は確定していません。"
  }
  else if (frame.opening) {
    heading="初手の確認"
    description=frame.ready?"相手の選択を待っています":"5枚を確認し、全て引き直すかを選びます。"
    if(!c) hint="札の詳細はマウスを重ねるか長押しで確認できます。"
    if (!frame.ready) {confirm("このまま","keep");add("全部引き直す",()=>send("redraw"))}
  } else if (play) {
    if (v.choice) {
      description=prompts[v.choice.kind]
      if (["top","exile","block"].includes(v.choice.kind)) confirm("決定する","card",!options.includes(c?.key))
      if (v.choice.kind==="inspect") {confirm("上に残す","top");add("下に送る",()=>send("bottom"))}
      if (v.choice.kind==="search") {
        for (const o of v.choice.options) add((o.deck?"山札":"トラッシュ")+"　"+o.number,()=>send("search",{index:o.index}))
        add("見送る",()=>send("skip"))
      }
    } else if (ui.kind==="support" && c) {
      const type=c.support.target
      const needs=type==="normal" || type==="any"
      requiredTargets=needs?1:0
      hint=needs?"対象のキャラクターを1枚選びます。":type==="rested"?"レスト中のキャラクターを2枚まで選べます。":""
      hint+="確定するまで支払いません。"
      const index=type==="activation" ? v.pending[0]?.index : null
      if(index!=null) hint="対象は発動 "+(index+1)+" の "+v.pending[0].number+" です。"+hint
      confirm("発動する","support",ui.cost.length!==cost || (needs && ui.targets.length!==1) ||
        (type==="activation" && index==null),{index,windowStart:index==null?null:v.windowStart})
    } else if (ui.kind==="attack") {
      requiredTargets=1
      const target=cards(v).find(x=>x.key===ui.targets[0])
      hint=!target?"相手のリーダーかレスト中のキャラクターを選びます。":
        "攻撃予測　"+(target.kind==="leader"?"ライフ "+v.other.life+" → "+Math.max(0,v.other.life-c.dmg):
        "POW "+(c.pow??"未確定")+" ／ 残りHP "+target.hp)
      confirm("攻撃する","attack",!ui.targets.length)
    } else if (ui.kind==="ex") {
      requiredTargets=c.single?1:2
      hint="自分の前列から"+requiredTargets+"枚を選びます。"
      confirm("EX登場","ex",ui.targets.length!==requiredTargets)
    } else if (ui.kind==="main") {
      requiredTargets=cost?1:0
      hint=cost?"強化する自分のキャラクターとチャクラを選びます。":"1枚引き、手札から1枚を山札の上に戻します。"
      confirm("起動する","main",ui.cost.length!==cost || (cost>0 && !ui.targets.length))
    } else if (c && !c.key.startsWith("x")) {
      if (main && inHand && c.kind==="normal") confirm("登場させる","summon",!canSummon)
      if (canSet) add("伏せてセット",()=>send("set"))
      if (main && inHand && c.kind==="ex") add("EX登場を選ぶ",()=>pick("ex"),"primary")
      if (c.support && (inHand || c.key.startsWith("S"))) {
        add("今すぐ発動",()=>pick("support"),"",!!issue)
        hint=issue || ""
      }
      if (main && /^(F|L)/.test(c.key)) {
        const attackIssue=v.hints.attack[c.key]
        if (attackIssue) hint=reasons[attackIssue] || "この札は攻撃できません。"
        add("攻撃先を選ぶ",()=>pick("attack"),"primary",!!attackIssue)
        if (c.kind==="leader") {
          add("起動メイン",()=>pick("main"))
          add("チャクラを回復",()=>send("recharge"),"",c.rest)
        }
      }
      if (main && inHand && c.kind==="normal") {
        if (!canSummon) hint+=reasons["summon rested"]
        if (c.support && !canSet) hint+="サポートに空き枠がありません。"
        if (canSet && !hint) hint="セットする場合は空き枠を選べます。"
      }
    } else if (main) {
      hint="手札から登場・セット。攻撃できる札は場で光ります。"
      confirm("ターンを終える","end")
    }
    if (cost>0) {
      const picks=fillPayment(v.self.chakra,ui.cost,cost)
      add("チャクラを自動選択",()=>{ui.cost=picks;render()},"",picks.length!==cost || ui.cost.length===cost)
    }
    if(ui.kind) {
      const remaining=(cost??0)-ui.cost.length
      if(options.length<requiredTargets) description="条件を満たす札が足りません"
      else if(remaining>0) description="チャクラをあと"+remaining+"枚選んでください"
      else if(ui.targets.length<requiredTargets) description="点線の枠から対象を選んでください"
      else description="選択内容を確認してください"
    }
    if (v.phase==="window") add("パスする",()=>send("pass"))
  }
  if (c && inHand && !ui.kind && !v.choice && hand.length > 1) {
    const i=hand.findIndex(other=>other.key===c.key)
    for(const step of [-1,1]) {
      if (!hand[i+step]) continue
      add(step<0?"左に移す":"右に移す",()=>{
        hand.splice(i+step,0,...hand.splice(i,1))
        handOrder[v.self.seat]=hand.map(card=>card.number)
        render()
      },"quiet")
    }
  }
  if (c) add("選択を取り消す",cancel,"quiet")
  const state = {...ui,opening:frame.opening,selected:c,canSet,canSummon,options,hints,heading,description,hint,ready,payment:cost,hand}
  closeZoom()
  if ($("#wide").open) $("#wide").close()
  $("#positions").replaceChildren()
  $("#expand").disabled=!ready
  draw(v,state)
  if (sending && c) table.querySelector('[data-key="'+c.key+'"]')?.classList.add("sending")
  panel(v,state,buttons)
  if (restore && ready) ($("#panel button:enabled") || $("#expand")).focus()
  const logs = frame.history.toReversed().map(item=>{
    const li=document.createElement("li")
    li.textContent=item.seq+"　"+item.text
    return li
  })
  $("#log ol").replaceChildren(...logs)
  $("#log summary").textContent=logs.length?"履歴　"+frame.history.at(-1).text:"対戦履歴"
}

function tick() {
  const clock=$("#clock")
  clock.hidden=due==null
  if(clock.hidden) return
  const seconds=Math.max(0,Math.ceil((due-performance.now())/1000))
  const who=frame.opening ? (frame.ready?"相手":"初手") : ownTurn()?"あなた":"相手"
  clock.textContent=who+"　残り "+Math.floor(seconds/60)+":"+String(seconds%60).padStart(2,"0")
  clock.classList.toggle("urgent",seconds<=30)
}

function receive(next) {
  if (frame?.matchId===next.matchId && next.seq<frame.seq) return
  release()
  clearTimeout(drawTimer)
  drawTimer=undefined
  const previous = frame
  frame=next
  due=next.remaining==null?null:performance.now()+next.remaining
  tick()
  ui=fresh()
  const self=next.view.self
  const remaining=[...self.hand]
  hand=[]
  if(previous?.opening && !next.opening) handOrder.fill(null)
  for(const number of handOrder[self.seat] || []) {
    const i=remaining.findIndex(c=>c.number===number)
    if(i>=0) hand.push(...remaining.splice(i,1))
  }
  hand.push(...remaining)
  if(handOrder[self.seat]) handOrder[self.seat]=hand.map(c=>c.number)
  tell("")
  if (local) status("練習 ・ "+(next.view.self.seat ? "青":"紅")+"の席")
  render()
  if (!previous || previous.view.self.seat!==self.seat || previous.matchId!==frame.matchId || next.seq>previous.seq+1) {
    clearMotion()
  } else if (next.seq===previous.seq+1) {
    const wait=feedback(previous.view,next.view)
    if (wait) {
      drawTimer=setTimeout(()=>{drawTimer=undefined;render()},wait)
      render()
    }
  }
}

function localFrame(seat,f) {
  const v=f.view
  if (f.opening ? seat===0 && !f.ready : seat===(v.player ?? v.actor)) receive(f)
}
function reset() {
  clearInterval(clockTimer)
  clearTimeout(feedbackTimer)
  $("#peerStatus").hidden=true
  due=null
  $("#clock").hidden=true
  $("#surrender").hidden=true
  clearTimeout(drawTimer)
  drawTimer=undefined
  clearMotion()
  release()
  closeZoom()
  $("#wide").close()
  $("#positions").replaceChildren()
  disconnect?.()
  directory.clear()
  disconnect=undefined
  match?.runtime.close()
  match=undefined
  frame=null
  handOrder.fill(null)
  lastRequest=0
  sending=false
  connected=true
  tell("")
}
async function start(mode="deal") {
  reset()
  local=true
  status("読み込み中")
  const game=new Match(engine(),localFrame)
  game.record=record(game.id,null)
  match=game
  try {
    await game.open(mode)
    if (match===game && !frame) receive(game.frame(0))
  } catch (e) { if (game===match) {status("起動失敗");tell(e.message)} }
}

async function send(kind, extra={}) {
  if (!frame || sending || drawTimer || !connected || frame.stopped || frame.result || frame.view.winner!==null) return
  const {matchId,seq,view} = frame
  const keyboard=document.activeElement?.matches("main button:focus-visible")
  // Passing never plays the inspected card, which can be an opponent's support.
  const action=kind==="pass" ? {kind} : {kind,source:ui.source,targets:ui.targets,cost:ui.cost,...extra}
  const request={type:"intent",matchId,baseSeq:seq,requestId:++lastRequest,action}
  sending=true
  tell("")
  render()
  try {
    const result=local ? await match.submit(view.self.seat,request) : await sendRemote(request)
    if (frame?.matchId!==matchId) return
    if (result.error) {
      const prefix={unresolved:"裁定待ち",unsupported:"未対応",illegal:"実行できません"}[result.error]
      tell((prefix||"保留")+"　"+(reasons[result.message]||result.message))
    } else if (local && match.opening) receive(match.frame(1))
  } catch (error) { tell(error.message) }
  finally {
    if (frame?.matchId===matchId) {
      sending=false
      render()
      if (keyboard && document.activeElement===document.body) {
        const slot=kind==="set" && extra.slot!=null ? table.querySelector('[data-key="S'+extra.slot+'"]') : null
        const next=slot || $("#expand")
        next.focus({preventScroll:true})
      }
    }
  }
}

function select(key) {
  if (!frame || sending || drawTimer || !connected) return
  tell("")
  const v=frame.view, c=selected()
  if (c && ui.source!==key && /^(x?[FL])/.test(key) && ownTurn() && !v.choice) {
    if (!ui.kind && /^[LF]/.test(c.key) && key.startsWith("x") && v.phase==="main") {
      const reason=v.hints.attack[c.key]
      if (reason) return tell(reasons[reason] || "この札は攻撃できません。")
      ui.kind="attack"
    }
    if (["attack","main","support","ex"].includes(ui.kind)) {
      const max = ui.kind==="ex" ? (c.single?1:2) :
        ui.kind!=="support" ? 1 : ({none:0,activation:0,rested:2}[c.support.target] ?? 1)
      if (!targets(v,c,ui.kind).includes(key)) {
        render()
        return tell("この札は対象に選べません。")
      }
      if (max>0) {
        ui.targets=toggle(ui.targets,key).slice(-max)
        render()
        return
      }
    }
  }
  ui=fresh()
  ui.source=key
  if (key.startsWith("S") && !v.choice && ownTurn() && v.hints.support?.[key]?.issue==="") ui.kind="support"
  render()
}

const table=$("#table")
let drag, ignoreClick=false
function activate(target) {
  const item=target.closest("[data-pay],[data-key],[data-zone]")
  if (!item || !frame || !connected || sending || drawTimer) return
  const {pay,key,zone}=item.dataset
  const c=selected()
  if (pay!=null) {
    const n=payment(c)
    if (n) { ui.cost=toggle(ui.cost,+pay).slice(-n);render() }
    else tell("先に発動する札か起動メインを選んでください。")
  } else if (key) select(key)
  else if (zone && ownTurn() && frame.view.phase==="main" && c?.key.startsWith("H") && !frame.opening && !ui.kind) {
    if (zone==="field" && c.kind==="normal" && !frame.view.self.summonRest) send("summon")
    if (zone==="field" && c.kind==="ex") {ui.kind="ex";render()}
    if (zone.startsWith("slot") && c.support) send("set",{slot:Number(zone.slice(4))})
  }
}
const peek=$("#peek")
// Only faces and our own set supports have a card key on the table.
const peekable=".card[data-key]"
let peekSource,peekTimer
function hidePeek() {
  clearTimeout(peekTimer)
  peekSource=null
  if(!peek.hidden) {
    peek.hidden=true
    peek.replaceChildren()
  }
}
function queuePeek(b,hold=false) {
  if(!b || b===peekSource || (!hold && b.matches(".face.picked"))) return
  hidePeek()
  peekSource=b
  peekTimer=setTimeout(()=>{
    if(!frame || !b.isConnected || $("dialog[open]") || drag?.ghost) return
    if(hold && drag?.b!==b) return
    previewCard(frame.view,b)
    if(hold && !peek.hidden) drag.inspected=true
  },hold?420:190)
}
table.addEventListener("pointerover",e=>{
  if(!drag && !e.buttons && e.pointerType==="mouse") queuePeek(e.target.closest(peekable))
})
table.addEventListener("pointerout",e=>{
  if(!drag && peekSource?.contains(e.target) && !peekSource.contains(e.relatedTarget)) hidePeek()
})
table.addEventListener("focusin",e=>{
  if(!drag && e.target.matches(peekable+":focus-visible")) queuePeek(e.target)
})
table.addEventListener("focusout",()=>{if(!drag) hidePeek()})
document.addEventListener("pointerdown",hidePeek,true)
window.addEventListener("scroll",hidePeek,true)
window.addEventListener("resize",hidePeek)
window.addEventListener("blur",hidePeek)

// Move the already visible image into the top layer. The placeholder keeps
// the picker at the same scroll position, even with two copies of one card.
const zoom=$("#zoom")
let imageSlot
function closeZoom() {
  if (!zoom.open) return
  imageSlot.replaceWith(zoom.querySelector("img"))
  imageSlot=null
  $("#zoomTitle").textContent=""
  zoom.close()
}
function inspectCard(e) {
  if((drag?.touch || e.pointerType==="touch") && e.target.closest(peekable)) {
    e.preventDefault()
    return
  }
  const card=e.target.closest(".card:not(.back,.ghost),.wideRow button")
  const image=card?.querySelector("img.cardImage:not([hidden])")
  if (!image?.naturalWidth || (!frame && !$("#viewer").open) || zoom.open || drag?.ghost) return
  e.preventDefault()
  release()
  imageSlot=document.createElement("span")
  imageSlot.className="cardImage"
  image.replaceWith(imageSlot)
  $("#zoomTitle").textContent="カード画像　"+image.dataset.number
  zoom.append(image)
  zoom.showModal()
}
$("#publicBoard").onclick=inspectCard
for (const region of [table,$("#positions"),$("#publicBoard")]) {
  region.oncontextmenu=inspectCard
  region.addEventListener("keydown",e=>{
    if (e.shiftKey && e.key==="F10") inspectCard(e)
  })
}
zoom.oncancel=e=>{e.preventDefault();closeZoom()}
zoom.onclick=closeZoom
zoom.oncontextmenu=e=>{e.preventDefault();closeZoom()}

$("#expand").onclick=()=>{ if (frame && connected && !sending) enlarge(activate) }
$("#collapse").onclick=()=>$("#wide").close()
table.onclick=e=>{if(!ignoreClick || !e.detail)activate(e.target)}
function release() {
  hidePeek()
  drag?.ghost?.remove()
  drag=null
}
table.onpointerdown=e=>{
  if(e.isPrimary) ignoreClick=false
  const b=e.target.closest("[data-key]")
  if(!b || !e.isPrimary || e.button!==0 || sending || drawTimer || !connected) return
  const rect=b.getBoundingClientRect()
  for (const anim of b.getAnimations()) anim.cancel()
  drag={b,id:e.pointerId,touch:e.pointerType==="touch",dx:e.clientX-rect.x,dy:e.clientY-rect.y,x:e.clientX,y:e.clientY}
  b.setPointerCapture(e.pointerId)
  if(drag.touch && b.matches(peekable)) queuePeek(b,true)
}
table.onpointermove=e=>{
  if(!drag || e.pointerId!==drag.id || drag.inspected) return
  const {b,dx,dy}=drag
  if(!drag.ghost) {
    if(Math.hypot(e.clientX-drag.x,e.clientY-drag.y)<7)return
    hidePeek()
    const ghost=b.cloneNode(true)
    ghost.classList.add("ghost")
    ghost.removeAttribute("data-key")
    ghost.setAttribute("aria-hidden","true")
    ghost.tabIndex=-1
    b.parentNode.append(ghost)
    drag.ghost=ghost
    const source=cards(frame.view).find(c=>c.key===b.dataset.key)
    const place=placement(frame.view,source)
    for (const zone of table.querySelectorAll("[data-empty]")) zone.classList.toggle("drop",place.slots)
    table.querySelector("[data-zone=field]").classList.toggle("drop",place.field)
    for(const key of targets(frame.view,source,"attack")) table.querySelector('[data-key="'+key+'"]').classList.add("candidate")
  }
  drag.ghost.style.left=e.clientX-dx+"px"
  drag.ghost.style.top=e.clientY-dy+"px"
}
function abortDrag(e) {
  if (!drag || (e && e.pointerId!==drag.id)) return
  const key=drag.b.dataset.key, rect=drag.ghost?.getBoundingClientRect()
  release()
  if(!rect)return
  cancel()
  returnCard(key,rect)
}
table.onpointercancel=table.onlostpointercapture=abortDrag
table.onpointerup=e=>{
  if(!drag || e.pointerId!==drag.id)return
  const {b,ghost,inspected}=drag
  const source=b.dataset.key, rect=ghost?.getBoundingClientRect()
  release()
  if(!ghost && !inspected)return
  ignoreClick=true
  if(inspected)return
  const target=document.elementFromPoint(e.clientX,e.clientY)
  const key=target?.closest("[data-key]")?.dataset.key
  if(key?.startsWith("H") && source.startsWith("H")){
    const from=hand.findIndex(c=>c.key===source), to=hand.findIndex(c=>c.key===key)
    hand.splice(to,0,...hand.splice(from,1))
    handOrder[frame.view.self.seat]=hand.map(c=>c.number)
    cancel()
    return
  }
  const zone=target?.closest("[data-zone]")?.dataset.zone
  const slot=target?.closest("[data-empty]")?.dataset.empty
  if(ownTurn() && frame.view.phase==="main" && !frame.opening) {
    const place=placement(frame.view,cards(frame.view).find(c=>c.key===source))
    if(place.field && (zone==="field" || target?.closest(".field[data-zone]"))){
      select(source)
      if(selected().kind==="ex"){ui.kind="ex";render()} else send("summon")
      return
    }
    if(place.slots && slot!=null){
      select(source)
      if(selected().support) send("set",{slot:+slot})
      return
    }
    if(/^[LF]/.test(source) && targets(frame.view,{key:source},"attack").includes(key)) {
      ui=fresh()
      select(source)
      select(key)
      return
    }
  }
  cancel()
  returnCard(source,rect)
}
document.addEventListener("keydown",e=>{
  const modal=$("dialog[open]")
  if(modal && modal!==$("#wide"))return
  if(!modal && e.key==="Escape"){if (drag) abortDrag();else cancel()}
  if(!e.key.startsWith("Arrow") || !(modal || $("main")).contains(e.target))return
  const list=Array.from((modal || $("main")).querySelectorAll("button:enabled"))
  const i=list.indexOf(e.target)
  if(i<0)return
  e.preventDefault()
  const d=["ArrowRight","ArrowDown"].includes(e.key)?1:-1
  // The two sheets are mirrored. DOM order alternates support and chakra.
  // Prefer the closest visible control in the requested row or column.
  if (table.contains(e.target)) {
    const horizontal=["ArrowRight","ArrowLeft"].includes(e.key)
    const point=b=>{
      const r=b.getBoundingClientRect()
      const x=r.left+r.width/2, y=r.top+r.height/2
      return horizontal?[x,y]:[y,x]
    }
    const [x,y]=point(e.target)
    let next, distance=Infinity
    for (const b of table.querySelectorAll("button:enabled")) {
      const [u,v]=point(b)
      const ahead=(u-x)*d, across=Math.abs(v-y)
      if (ahead<4 || across>ahead || (horizontal && across>e.target.offsetHeight/2)) continue
      const score=ahead+across*2
      if(score<distance) {distance=score;next=b}
    }
    if(next) { next.focus();return }
  }
  list[(i+d+list.length)%list.length].focus()
})
$("#surrender").onclick=()=>{
  if(!frame) return
  const who=local?(frame.view.self.seat?"青":"紅")+"の席が":""
  if(confirm(who+"サレンダーしますか？　相手の勝利で対戦が終了します。")) send("surrender")
}
$("#start").onclick=()=>{ $("#practice").returnValue="cancel";$("#practice").showModal() }
$("#practice").onclose=()=>{
  const mode=$("#practice").returnValue
  if(mode && mode!=="cancel") {clearInvite();start(mode)}
}
const lobby=$("#lobby")
const locationHash=()=>new URLSearchParams(location.hash.slice(1))
const showArchives=archives()
const directory=matching(room=>initiate(false,room),()=>showLobby(),room=>initiate(false,undefined,room))
const refreshAccount=accounts(()=>{
  if(local) return
  const room=locationHash().get("room")
  if(room) {
    sessionStorage.removeItem("seat:"+room)
    sessionStorage.removeItem("pending:"+room)
  }
  $("#invite").value=""
  backToDirectory()
},renderLobby)
function clearInvite() {
  history.replaceState(null,"",location.pathname)
  $("#connect").textContent="通信対戦"
}

function renderLobby() {
  const params=locationHash()
  const view=directory.waiting?"wait":!local?"active":params.has("join")?"invite":params.has("room")?"resume":"find"
  directory.screen(view)
  showArchives(local && view==="find")
  if(local && !frame) $("#back").textContent="練習を始める"
  $("#logout").textContent=local ? "ログアウト" : "退席してログアウト"
}
function showLobby() {
  $("#lobbyError").textContent=""
  lobby.showModal()
  refreshAccount()
  renderLobby()
}
function waiting() {
  $("#expand").disabled=true
  $("#table").replaceChildren("相手との接続を待っています。")
  window.onresize=null
  $("#curve").removeAttribute("d")
  $("#aim").removeAttribute("d")
  $("#panel").replaceChildren()
  $("#log ol").replaceChildren()
  $("#log summary").textContent="対戦履歴"
}

async function connect(host,openRoom,recoverRoom) {
  if(!globalThis.isSecureContext || !globalThis.RTCPeerConnection) {
    throw Error("HTTPS または localhost で WebRTC 対応ブラウザを使用してください。")
  }
  const gameOptions=preferences()
  const {mode,hostSeat,starter}=gameOptions
  const guestSeat=1-hostSeat
  const params=locationHash()
  let session
  const watch=$("#watchConsent").checked
  const creating=host
  if(creating) session=await signal({
    op:"create",watch,managed:true,game:{mode,hostSeat,starter},
    listing:gameOptions.visibility==="private"?undefined:gameOptions
  })
  else if(recoverRoom || params.has("room")){
    const room=recoverRoom || params.get("room")
    const secret=sessionStorage.getItem("seat:"+room)
    session=await signal({op:recoverRoom || !secret?"recover":"resume",room,secret,managed:true})
    host=!!session.host
  } else {
    const [room,secret]=openRoom?[openRoom]:params.get("join").split(".")
    session=await signal({op:openRoom?"enter":"join",room,secret,watch,managed:true})
  }
  function remember() {
    sessionStorage.setItem("seat:"+session.room,session.secret)
    history.replaceState(null,"","#room="+session.room)
  }
  if(!creating) remember()
  reset()
  local=false
  connected=false
  waiting()
  status("接続待ち")
  if(creating) {
    clearInvite()
    $("#connect").textContent="対戦ロビー"
    $("#logout").textContent="待機を終了してログアウト"
    directory.wait(session,gameOptions)
    if(!lobby.open) lobby.showModal()
  } else {
    $("#connect").textContent="接続情報"
    lobby.close()
  }
  let pending, synced=false
  const pendingKey="pending:"+session.room
  const game = host && !session.managed ? new Match(engine(),(seat,f)=>{
    if(match!==game || (!synced && !f.result))return
    if(seat===hostSeat) receive(f)
    else if(connected) wire.write(f)
  },180000) : null
  if(game && session.socket) game.record=record(session.room,session)
  match=game
  clockTimer=setInterval(()=>{game?.expire();tick()},500)
  let initializing, direct=false
  const peerStatus=$("#peerStatus")
  function showConnection() {
    clearTimeout(feedbackTimer)
    peerStatus.hidden=!session.managed || !synced
    peerStatus.textContent=direct?"相手と接続済み":"サーバーに接続済み"
  }
  function joined() {
    directory.clear()
    status(host?"通信 ・ ホスト":"通信 ・ ゲスト")
    $("#connect").textContent="通信対戦"
    lobby.close()
  }
  const wire=link(session,host,{
    peer(active){direct=active;showConnection()},
    submitted(seq){
      if(!synced || !frame || frame.seq!==seq || frame.opening || frame.result || frame.view.winner!=null || ownTurn()) return
      peerStatus.textContent="相手が操作を送信しました"
      clearTimeout(feedbackTimer)
      feedbackTimer=setTimeout(showConnection,1200)
    },
    matching:directory.pairing,
    published:directory.published,
    error:(message,closed)=>{
      if(closed) status("接続終了")
      tell(message)
      $("#lobbyError").textContent=message
    },
    offline(){
      if(game)game.connected=false
      synced=false
      showConnection()
      connected=false
      status("再接続中")
      release()
      ui=fresh()
      pending?.resolve({error:"illegal",message:"送信結果を再接続後の盤面で確認してください。"})
      pending=null
      render()
    },
    async online(){
      joined()
      if(!game)return
      game.connected=true
      initializing ??= game.open(mode,starter)
      await initializing
      await game.tail
      if(match!==game || !game.connected)return
      if(!wire.write(game.snapshot(guestSeat)))return
      synced=connected=true
      receive(game.frame(hostSeat))
    },
    async message(data,reply) {
      if(game) {
        if (synced && data?.type==="resync" && data.matchId===game.id) {
          await game.tail
          reply(game.snapshot(guestSeat))
          return
        }
        if(!synced || data?.type!=="intent" || !Number.isSafeInteger(data.requestId))return
        const result=await game.submit(guestSeat,data)
        reply({type:"result",id:data.requestId,result})
      } else if(data.type==="sync") {
        if(synced || delivery(frame,data.frame,true)!=="apply") return
        const unconfirmed=sessionStorage.getItem(pendingKey)
        lastRequest=Math.max(lastRequest,data.last)
        synced=connected=true
        if(session.managed) {
          remember()
          joined()
          showConnection()
        }
        receive(data.frame)
        if(unconfirmed) {
          const accepted=Number(unconfirmed)===data.last && data.receipt?.ok
          if(pending && pending.id===data.last && data.receipt) {
            pending.resolve(data.receipt)
            pending=null
          }
          tell(accepted?"切断前の操作は反映済みです。":"切断前の操作は未反映です。盤面を確認してください。")
          sessionStorage.removeItem(pendingKey)
        }
      } else if(synced && data.type==="frame") {
        const decision=delivery(frame,data)
        if(decision==="apply") {showConnection();receive(data)}
        if(decision==="sync") {
          synced=connected=false
          release()
          cancel()
          wire.write({type:"resync",matchId:frame.matchId,seq:frame.seq})
        }
      } else if(data.type==="result" && pending && data.id===pending.id){
        sessionStorage.removeItem(pendingKey)
        pending.resolve(data.result)
        pending=null
      }
    }
  })
  sendRemote=request=>game ? game.submit(hostSeat,request) : new Promise(resolve=>{
    sessionStorage.setItem(pendingKey,String(request.requestId))
    pending={id:request.requestId,resolve}
    if(!wire.write(request)){sessionStorage.removeItem(pendingKey);pending=null;resolve({error:"illegal",message:"接続を確認してください。"})}
  })
  disconnect=()=>{
    pending?.resolve({error:"illegal",message:"接続を終了しました。"})
    wire.stop()
  }
}
let joining=false
async function initiate(host,openRoom,recoverRoom){
  if(joining) return
  joining=true
  $("#online").inert=true
  $("#create").disabled=$("#join").disabled=true
  $("#lobbyError").textContent=""
  try {await connect(host,openRoom,recoverRoom)} catch(e) {
    if(e.status===401 || !lobby.open) showLobby()
    else if(openRoom || recoverRoom) directory.refresh()
    $("#lobbyError").textContent=e.message
    tell(e.message)
  }
  finally {
    joining=false
    $("#online").inert=false
    $("#create").disabled=$("#join").disabled=false
  }
}

function backToDirectory() {
  clearInvite()
  reset()
  local=true
  status("ロビー")
  waiting()
  $("#table").replaceChildren()
  $("#lobbyError").textContent=""
  renderLobby()
}
$("#withdraw").onclick=async()=>{
  $("#withdraw").disabled=true
  try {
    await directory.withdraw()
    if(directory.waiting) backToDirectory()
  } catch(error) {
    if(error.status===409) directory.pairing()
    else if(error.status===401) showLobby()
    else $("#lobbyError").textContent=error.message
  } finally {$("#withdraw").disabled=false}
}
$("#exitRoom").onclick=backToDirectory
$("#connect").hidden=false
$("#connect").onclick=showLobby
$("#create").onclick=()=>initiate(true)
$("#join").onclick=()=>initiate(false,undefined,locationHash().get("room"))
$("#copy").onclick=async()=>{
  $("#invite").select()
  try {await navigator.clipboard.writeText($("#invite").value);$("#lobbyError").textContent="コピーしました"}
  catch {$("#lobbyError").textContent="選択したリンクをコピーしてください。"}
}
lobby.oncancel=e=>{if(local && !frame) e.preventDefault()}
$("#back").onclick=()=>{
  lobby.close()
  if(!frame && local){clearInvite();start()}
}
if(locationHash().has("join")||locationHash().has("room")){
  waiting()
  status("招待")
  if(locationHash().has("room") && sessionStorage.getItem("seat:"+locationHash().get("room")))initiate(false)
  else showLobby()
} else {
  status("ロビー")
  $("#table").replaceChildren()
  showLobby()
}
