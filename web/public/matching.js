import {spectating} from "./spectate.js"
import {friends} from "./friends.js"
import {signal} from "./rtc.js"

const $=s=>document.querySelector(s)
const seat=(game,i)=>(i===0?"紅":"青")+" ・ "+(game.starter===i?"先攻":"後攻")

function duration(ms) {
  const seconds=Math.floor(ms/1000)
  const pad=n=>String(n).padStart(2,"0")
  const hours=Math.floor(seconds/3600)
  return (hours?hours+":":"")+pad(Math.floor(seconds/60)%60)+":"+pad(seconds%60)
}

export function preferences() {
  return {mode:"deal",visibility:$("#visibility").value,hostSeat:Number($("#hostSeat").value),starter:Number($("#starter").value)}
}

export function matching(enter,expired,recover) {
  const lobby=$("#lobby"), rooms=$("#rooms"), info=$("#listStatus")
  let timer, request, previous, hosting
  function options() {
    const select=$("#visibility")
    select.querySelector('[value="friends"]').hidden=$("#signedIn").hidden
    $("#scope").textContent=select.value==="friends" ?
      "承認済みの友人だけに表示します。招待リンクでも友人だけが参加できます。" :
      select.value==="private" ?
      "招待リンクを渡した相手だけが参加できます。" :
      $("#signedIn").hidden ? "同じ端末の別タブからロビーに参加できます。" :
      "ログイン中の人にプレイヤー名と対戦条件を公開します。"
  }
  $("#visibility").onchange=options
  function render(rows) {
    const next=JSON.stringify(rows)
    if(previous===next) return
    previous=next
    $("#count").textContent=rows.length+"件"
    // Keep the same button focused during a refresh if the seat is still free.
    const focus=document.activeElement?.dataset.room
    rooms.replaceChildren()
    if(!rows.length) {
      const empty=document.createElement("div")
      empty.className="noRooms"
      const title=document.createElement("strong")
      title.textContent="募集中のロビーはありません"
      empty.append(title,"ロビーを作って相手を待てます。")
      rooms.append(empty)
    }
    for(const row of rows) {
      const item=document.createElement("div"), name=document.createElement("strong")
      const details=document.createElement("span"), join=document.createElement("button")
      item.className="openRoom "+(row.hostSeat===0?"blue":"red")
      name.textContent=row.name
      details.textContent=(row.visibility==="friends"?"友人のみ":"初手から")+"　あなたは"+seat(row,1-row.hostSeat)
      join.textContent="参加"
      join.setAttribute("aria-label",row.name+"のロビーに参加")
      join.dataset.room=row.room
      join.onclick=()=>enter(row.room)
      item.append(name,details,join)
      rooms.append(item)
      if(focus===row.room) join.focus({preventScroll:true})
    }
  }
  let lastActive, elapsedTimer
  function renderActive(rows) {
    // Only replace buttons when the list changes. A tick or a clock resync
    // must leave keyboard focus and any press in progress intact.
    const index=JSON.stringify(rows,["room","name","seat","updated"])
    const list=$("#currentGames")
    if(lastActive===index) return
    lastActive=index
    const focus=document.activeElement?.dataset.recover
    list.replaceChildren()
    $("#recoverable").hidden=!rows.length
    for(const row of rows) {
      const button=document.createElement("button")
      button.dataset.recover=row.room
      const name=document.createElement("strong"), action=document.createElement("span")
      name.textContent="対 "+row.name
      action.textContent="復帰する"
      action.className="returnAction"
      const meta=document.createElement("span"), elapsed=document.createElement("span")
      const updated=document.createElement("span")
      meta.className="matchDetails"
      meta.id="match-details-"+row.room
      // Keep the button name stable while its timing details change.
      button.setAttribute("aria-label",row.name+"との対戦に復帰する")
      button.setAttribute("aria-describedby",meta.id)
      elapsed.className="elapsed"
      updated.textContent=new Date(row.updated).toLocaleTimeString("ja-JP",{hour:"2-digit",minute:"2-digit"})+" 更新"
      meta.append((row.seat?"青":"紅")+"の席",elapsed,updated)
      button.append(name,meta,action)
      button.onclick=()=>recover(row.room)
      list.append(button)
      if(focus===row.room) button.focus({preventScroll:true})
    }
  }
  function recoverable(rows,received=performance.now()) {
    renderActive(rows)
    clearInterval(elapsedTimer)
    if(!rows.length) return
    const labels=$("#currentGames").querySelectorAll(".elapsed")
    function tick() {
      const delta=performance.now()-received
      labels.forEach((label,i)=>{
        const ms=rows[i].elapsedMs
        label.textContent=ms==null?"経過 —":"経過 "+duration(ms+delta)
      })
    }
    tick()
    elapsedTimer=setInterval(tick,1000)
  }

  function stop() {
    clearInterval(elapsedTimer)
    clearTimeout(timer)
    request?.abort()
    request=null
    $("#refresh").disabled=false
  }
  function browsing() {
    return lobby.open && !$("#online").hidden && !$("#finder").hidden && !document.hidden
  }
  async function refresh() {
    if(!browsing() || request) return
    clearTimeout(timer)
    request=new AbortController()
    const {signal:abort}=request
    $("#refresh").disabled=true
    try {
      // The public list may finish later than the private match clocks.
      const [rows,active]=await Promise.all([
        signal({op:"list"},abort),
        $("#signedIn").hidden?{rows:[]}:signal({op:"active"},abort).then(rows=>({rows,received:performance.now()}))
      ])
      if(abort.aborted) return
      render(rows)
      recoverable(active.rows,active.received)
      info.textContent="10秒ごとに自動更新"
    } catch(error) {
      if(abort.aborted) return
      if(error.status===401) {expired();return}
      info.textContent="更新できませんでした。"+error.message
    } finally {
      if(!abort.aborted) {
        request=null
        $("#refresh").disabled=false
        if(browsing()) timer=setTimeout(refresh,10000)
      }
    }
  }
  $("#refresh").onclick=refresh
  document.addEventListener("visibilitychange",()=>document.hidden ? stop() : refresh())
  lobby.addEventListener("close",stop)

  const showLive=spectating(expired)
  const showFriends=friends(refresh,expired)
  function screen(view) {
    const signedIn=!$("#signedIn").hidden
    showLive(view==="find" && signedIn)
    $("#consentLine").hidden=!signedIn || !["find","invite"].includes(view)
    if($("#consentLine").hidden) $("#watchConsent").checked=false
    showFriends(view==="find" && signedIn)
    stop()
    previous=null
    recoverable([])
    rooms.replaceChildren()
    $("#finder").hidden=view!=="find"
    $("#roomLink").hidden=view!=="wait"
    $("#join").hidden=view!=="invite" && view!=="resume"
    $("#join").textContent=view==="resume"?"対戦に復帰する":"対戦に参加する"
    $("#exitRoom").hidden=view!=="active"
    $("#matchInfo").hidden=view==="wait"
    $("#matchInfo").textContent=signedIn ?
      "操作は1回3分です。退席中も時間は進みます。同じアカウントでロビーから復帰できます。公開盤面を対戦ログに保存します。接続情報は相手と共有されます。" :
      "端末内検査ではホストが両者の手札と山札を管理します。ホストのタブを閉じると対戦は終了します。"
    $("#back").textContent=view==="wait"?"待機したまま閉じる":"戻る"
    $("#lobbyTitle").textContent=view==="find"?"対戦ロビー":view==="wait"?"対戦ロビー":"通信対戦"
    if(view==="find") {
      options()
      $("#count").textContent=""
      info.textContent="ロビーを確認中…"
      refresh()
    }
  }
  function wait(session,game) {
    hosting={...session,visibility:game.visibility}
    $("#hostName").textContent=$("#accountName").textContent || "あなた"
    $("#hostInfo").textContent=seat(game,game.hostSeat)
    $("#guestInfo").textContent=seat(game,1-game.hostSeat)
    $("#waitDescription").textContent="初手から"+"　／　"
    const publication=document.createElement("span")
    publication.id="publication"
    publication.textContent=session.listed ? (session.socket?"一覧に掲載中…":"一覧に公開中") : "招待のみ"
    $("#waitDescription").append(publication)
    $("#waitTitle").textContent="対戦相手を待っています"
    $("#vacancy").textContent="空席"
    $("#inviteTools").hidden=false
    $("#withdraw").textContent="募集を取り消す"
    $("#invite").value=location.origin+"/#join="+session.room+"."+session.invite
    screen("wait")
    lobby.scrollTop=0
  }
  function published(active) {
    if(hosting?.listed && !$("#inviteTools").hidden)
      $("#publication").textContent=active?(hosting.visibility==="friends"?"友人に公開中":"一覧に公開中"):"一覧に未掲載。接続を確認してください"
  }
  function pairing() {
    if(!hosting) return
    $("#waitTitle").textContent="対戦相手と接続しています"
    $("#publication").textContent="募集終了"
    $("#vacancy").textContent="参加中"
    $("#inviteTools").hidden=true
    $("#withdraw").textContent="接続を中止"
  }
  function clear() {
    stop()
    hosting=null
    recoverable([])
    $("#hostName").textContent=""
    $("#invite").value=""
  }
  async function withdraw() {
    if(!hosting || $("#inviteTools").hidden) return
    const {room,secret}=hosting
    await signal({op:"cancel",room,secret})
  }
  return {screen,wait,pairing,published,clear,refresh,withdraw,get waiting(){return !!hosting}}
}
