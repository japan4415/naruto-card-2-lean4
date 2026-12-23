// Two isolated contexts, each with a separate virtual passkey and cookie jar.
import assert from "node:assert/strict"
import {launch,device,origin} from "./browser.mjs"

const browser=await launch()
async function player(url,name,guest) {
  assert.equal(new URL(url).origin,origin)
  const context=await browser.newContext(guest ? {viewport:{width:390,height:844}} : {})
  const page=await context.newPage()
  page.setDefaultTimeout(15000)
  page.on("pageerror",e=>console.error(e.message))
  page.on("response",r=>{
    if(r.status()===429) console.error("Rate limited",new URL(r.url()).pathname,r.request().postDataJSON()?.op)
  })
  await device(page)
  await page.goto(url,{waitUntil:"domcontentloaded"})
  await page.waitForSelector("#signedOut")
  assert.ok(await page.isVisible("#lobby") && !await page.isVisible(".hand"))
  assert.equal(await page.locator("#mode, [value=scene]").count(),0)
  assert.ok(!await page.isVisible("#create") && !await page.isVisible("#join"))
  await page.click("#signup summary")
  await page.fill("#playerName",name)
  await page.click("#register button")
  await page.getByText("登録しました。続けてパスキーでログインしてください。").waitFor()
  assert.ok(!await page.isVisible("#online"))
  await page.click("#login")
  await page.waitForSelector("#online")
  assert.equal(await page.textContent("#accountName"),name)
  assert.ok(await page.locator("#lobby").evaluate(e=>e.scrollWidth<=e.clientWidth))
  if(guest) assert.equal(page.url(),new URL(url).href)
  return page
}

const post=(p,data)=>p.evaluate(async body=>{
  const res=await fetch("/signal",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify(body)})
  return {status:res.status,result:await res.json()}
},data)

async function friends(then) {
  const host=await player(origin,"申請者",false)
  const guest=await player(origin,"受取人",true)
  const request=(page,action,code)=>post(page,{op:"friends",action,code}).then(r=>r.result)
  for(const p of [host,guest]) {
    await p.click("#friends summary")
    await p.waitForFunction(()=>!!document.querySelector("#friendCode").value)
  }
  const a=await host.inputValue("#friendCode"), b=await guest.inputValue("#friendCode")
  assert.match(a,/^[a-f0-9]{12}$/)
  assert.equal((await request(host,"request",a)).changed,false)
  await host.fill("#theirCode",b.toUpperCase())
  await host.click("#friendForm button")
  await host.getByText("申請を送りました。").waitFor()
  assert.equal((await request(host,"accept",b)).changed,false)
  assert.equal((await request(guest,"request",a)).changed,false)
  await guest.click("#refreshFriends")
  await guest.getByText("承認",{exact:true}).click()
  await guest.getByText("友人になりました。").waitFor()
  assert.deepEqual((await request(host,"list")).people,[{name:"受取人",state:"friend",code:b}])
  assert.ok(await guest.locator("#lobby").evaluate(e=>e.scrollWidth<=e.clientWidth))
  assert.equal((await request(host,"cancel",b)).changed,false)
  if(then) await then(host,guest)
  assert.equal((await request(guest,"remove",a)).changed,true)
  assert.deepEqual((await request(host,"list")).people,[])
  console.log("PASS friend request, reverse duplicate, acceptance, removal and mobile layout")
}

async function scopes(host,guest) {
  const other=await player(origin,"別の人",false)
  await host.click("#friends summary")
  for(const p of [host,guest]) await p.check("#watchConsent")
  await host.selectOption("#visibility","friends")
  await host.click("#create")
  await host.getByText("友人に公開中",{exact:true}).waitFor()
  const [room,secret]=new URL(await host.inputValue("#invite")).hash.slice(6).split(".")
  const listed=async p=>(await post(p,{op:"list"})).result.find(r=>r.room===room)
  assert.equal(await listed(other),undefined)
  assert.equal((await listed(guest)).visibility,"friends")
  assert.equal((await post(other,{op:"enter",room})).status,409)
  assert.equal((await post(other,{op:"join",room,secret})).status,403)
  await guest.click("#friends summary")
  await guest.click("#refresh")
  await guest.click("button[data-room='"+room+"']")
  for(const p of [guest,host]) await p.waitForSelector("#table.opening .hand")
  await host.getByText("このまま",{exact:true}).click()
  await guest.getByText("このまま",{exact:true}).click()
  await host.waitForSelector("#table:not(.opening) .hand")
  assert.deepEqual((await post(other,{op:"history",room})).result,[])
  assert.equal((await post(other,{op:"watch",room})).result,null)
  const code=(await post(host,{op:"friends",action:"list"})).result.code
  const outsider=(await post(other,{op:"friends",action:"list"})).result.code
  await post(other,{op:"friends",action:"request",code})
  await post(host,{op:"friends",action:"accept",code:outsider})
  assert.equal((await post(other,{op:"watch",room})).result.audience,"friends")
  await post(host,{op:"friends",action:"remove",code:outsider})
  assert.equal((await post(other,{op:"watch",room})).result,null)
  console.log("PASS friends-only listing, invitation and direct admission")
}

async function watch() {
  const host=await player(origin,"対戦者A",false)
  const guest=await player(origin,"対戦者B",false)
  const fan=await player(origin,"観戦者",true)
  const open=async(consent)=>{
    await host.check("#watchConsent")
    await host.click("#create")
    await host.getByText("一覧に公開中",{exact:true}).waitFor()
    const room=new URL(await host.inputValue("#invite")).hash.slice(6).split(".")[0]
    assert.equal(await guest.isChecked("#watchConsent"),false)
    if(consent) await guest.check("#watchConsent")
    await guest.click("#refresh")
    await guest.click("button[data-room='"+room+"']")
    for(const p of [host,guest]) await p.waitForSelector("#table.opening .hand")
    for(let attempt=0;attempt<20;attempt++) {
      if((await post(guest,{op:"history",room})).result.length) return room
      await host.waitForTimeout(250)
    }
    assert.fail("The initial position was not saved")
  }
  const hidden=await open(false)
  assert.equal((await post(fan,{op:"watch",room:hidden})).result,null)
  for(const p of [host,guest]) {
    await p.click("#connect")
    await p.click("#exitRoom")
    await p.waitForSelector("#finder")
  }
  const room=await open(true)
  const list=(await post(fan,{op:"watch"})).result
  assert.ok(list.some(r=>r.room===room) && !list.some(r=>r.room===hidden))
  assert.deepEqual((await post(fan,{op:"history",room})).result,[])
  await fan.click("#live summary")
  await fan.locator("#liveList button").filter({hasText:"対戦者A"}).first().click()
  await fan.waitForSelector("#publicBoard .sheet")
  assert.equal(await fan.isVisible("#playback"),false)
  assert.match(await fan.textContent("#moment"),/初手の確認/)
  for(const p of [host,guest]) await p.getByText("このまま",{exact:true}).click()
  await fan.waitForFunction(()=>document.querySelector("#publicBoard").innerText.includes("6 枚"))
  assert.equal(await fan.locator("#publicBoard .hand,#publicBoard [data-pay],#publicBoard .back img").count(),0)
  assert.ok(await fan.locator("#viewer").evaluate(e=>e.scrollWidth<=e.clientWidth))
  guest.once("dialog",dialog=>dialog.accept())
  await guest.click("#surrender")
  await fan.getByText("対戦終了",{exact:true}).waitFor()
  assert.match(await fan.textContent("#moment"),/サレンダー/)
  await fan.click("#closeViewer")
  assert.ok(!(await post(fan,{op:"watch"})).result.some(r=>r.room===room))
  console.log("PASS bilateral consent, read-only live board, updates, result and match privacy")
}

// Speak the authenticated seat protocol directly so the test also works
// across a browser restart and without a peer-to-peer transport.
async function authority() {
  const host=await player(origin,"時計の紅",false)
  const guest=await player(origin,"時計の青",false)
  const created=await post(host,{op:"create",managed:true,game:{mode:"deal",hostSeat:0,starter:1}})
  const {room,secret,invite}=created.result
  async function seat(page,key) {
    await page.evaluate(({room,key})=>{
      const socket=window.seatSocket=new WebSocket("/signal/"+room,["table",key])
      window.messages=[]
      socket.onmessage=e=>messages.push(JSON.parse(e.data))
      socket.onopen=()=>socket.send(JSON.stringify({type:"sync"}))
    },{room,key})
    await page.waitForFunction(()=>seatSocket.readyState===1)
  }
  await seat(host,secret)
  const join=await post(guest,{op:"join",room,secret:invite,managed:true})
  assert.equal(join.status,200)
  await seat(guest,join.result.secret)
  const frame=async p=>{
    await p.waitForFunction(()=>messages.some(m=>m.type==="sync"))
    return p.evaluate(()=>messages.find(m=>m.type==="sync").frame)
  }
  const a=await frame(host),b=await frame(guest)
  assert.equal(a.view.self.seat,0)
  assert.equal(b.view.self.seat,1)
  assert.deepEqual(a.view.other.hand,[])
  assert.ok(a.remaining>0 && a.remaining<=180000)
  assert.equal(a.matchId,b.matchId)
  const initial=(await post(guest,{op:"active"})).result.find(m=>m.room===room)
  assert.ok(Number.isSafeInteger(initial.elapsedMs) && initial.elapsedMs>=0)
  await host.evaluate(({matchId,seq})=>seatSocket.send(JSON.stringify({
    type:"intent",matchId,baseSeq:seq,requestId:1,action:{kind:"keep"}
  })),a)
  await host.waitForFunction(()=>messages.some(m=>m.type==="result" && m.result.ok))
  const hostContext=host.context()
  await host.close()
  if(process.argv.includes("--idle")) {
    const observer=await guest.context().newPage()
    await guest.close()
    console.log("Both seats closed, waiting for the real alarm")
    await observer.waitForTimeout(186000)
    await observer.goto(origin)
    // D1 history is independent of the object. Reading it cannot expire a turn.
    const log=(await post(observer,{op:"history",room})).result
    assert.equal(log.at(-1).action,"timeout")
    assert.equal(log.at(-1).winner,0)
    assert.equal(log.filter(s=>s.action==="timeout").length,1)
    console.log("PASS durable alarm recorded one timeout with both seats closed")
    return
  }
  await guest.waitForTimeout(1050)
  await guest.evaluate(({matchId,seq})=>seatSocket.send(JSON.stringify({
    type:"intent",matchId,baseSeq:seq,requestId:1,action:{kind:"keep"}
  })),b)
  await guest.waitForFunction(()=>messages.some(m=>m.type==="frame" && m.view.self.count===6))
  const returning=await hostContext.newPage()
  await returning.goto(origin)
  const row=(await post(returning,{op:"active"})).result.find(m=>m.room===room)
  assert.equal(row.seat,0)
  assert.equal(row.name,"時計の青")
  assert.deepEqual(Object.keys(row).sort(),["elapsedMs","expires","name","room","seat","updated"])
  assert.ok(row.updated>initial.updated)
  assert.ok(row.elapsedMs>=initial.elapsedMs+1000)
  const outsider=await player(origin,"別のプレイヤー",false)
  assert.equal((await post(outsider,{op:"recover",room})).status,403)
  assert.deepEqual((await post(outsider,{op:"active"})).result,[])
  const claimed=(await post(returning,{op:"recover",room})).result
  assert.equal(claimed.host,true)
  assert.equal((await post(returning,{op:"resume",room,secret})).status,403)
  await seat(returning,claimed.secret)
  const after=await frame(returning)
  assert.equal(after.matchId,a.matchId)
  assert.deepEqual(after.view.self.hand,a.view.self.hand)
  assert.equal(after.view.other.count,6)
  assert.equal(after.view.other.hand.length,0)
  console.log("PASS server Lean, guest play, passkey seat recovery and token rotation")
}

async function elapsed() {
  const page=await browser.newPage({viewport:{width:320,height:760}})
  const now=new Date("2026-12-23T10:00:00Z")
  await page.clock.install({time:now})
  await page.clock.pauseAt(new Date(now.getTime()+1000))
  // Exercise the minute/hour boundaries and pre-migration matches without
  // leaving a real match running for an hour.
  await page.route("**/auth/session",route=>route.fulfill({json:{name:"検査用",count:1}}))
  let polls=0
  await page.route("**/signal",route=>{
    if(route.request().postDataJSON().op!=="active") return route.fulfill({json:[]})
    // Each poll supplies a fresh reference independent of the local clock.
    const offset=polls++*12000
    const json=[59000+offset,3599000+offset,null].map((elapsedMs,i)=>({
      room:String(i),seat:i%2,updated:now.getTime(),elapsedMs,name:["山田","長".repeat(24),"旧対戦"][i]
    }))
    return route.fulfill({json})
  })
  await page.goto(origin)
  const labels=page.locator("#currentGames .elapsed")
  await labels.first().waitFor()
  const first=page.getByRole("button",{name:"山田との対戦に復帰する",exact:true})
  await first.focus()
  assert.deepEqual(await labels.allTextContents(),["経過 00:59","経過 59:59","経過 —"])
  await page.clock.runFor(1000)
  assert.deepEqual(await labels.allTextContents(),["経過 01:00","経過 1:00:00","経過 —"])
  assert.ok(await page.locator("#lobby").evaluate(e=>e.scrollWidth<=e.clientWidth))
  assert.equal(polls,1)
  const button=await first.elementHandle()
  await page.clock.runFor(9000)
  await page.locator("#refresh:enabled").waitFor()
  assert.equal(polls,2)
  assert.ok(await button.evaluate(el=>document.activeElement===el))
  assert.deepEqual(await labels.allTextContents(),["経過 01:11","経過 1:00:11","経過 —"])
  console.log("PASS elapsed time, old matches, mobile width, poll count and keyboard focus")
}

async function recovery() {
  const host=await player(origin,"復帰の検査",false)
  await host.selectOption("#visibility","private")
  await host.selectOption("#hostSeat","1")
  await host.click("#create")
  await host.waitForSelector("#invite")
  const guest=await player(await host.inputValue("#invite"),"待機の検査",true)
  await guest.click("#join")
  for(const p of [host,guest]) await p.waitForSelector("#table.opening .hand")
  const room=new URL(host.url()).hash.slice(6)
  const hand=p=>p.locator("#table .hand button").evaluateAll(nodes=>nodes.map(n=>n.dataset.number))
  await host.getByText("相手と接続済み",{exact:true}).waitFor()
  const original=await hand(host)
  assert.equal(original.length,5)
  await host.getByText("このまま",{exact:true}).click()
  await host.getByText("相手の選択を待っています",{exact:true}).waitFor()
  const context=host.context()
  await host.close()
  await guest.getByText("このまま",{exact:true}).click()
  await guest.waitForSelector("#table:not(.opening) .hand > :nth-child(6)")
  const restored=await context.newPage()
  restored.setDefaultTimeout(15000)
  await restored.setViewportSize({width:390,height:844})
  await restored.goto(origin,{waitUntil:"domcontentloaded"})
  const entry=restored.locator("button[data-recover='"+room+"']")
  await entry.waitFor()
  assert.match(await entry.innerText(),/待機の検査.*青の席/s)
  assert.ok(await restored.locator("#lobby").evaluate(e=>e.scrollWidth<=e.clientWidth))
  await entry.focus()
  const elapsed=entry.locator(".elapsed")
  const first=await elapsed.textContent()
  assert.match(first,/^経過 \d{2}:\d{2}$/)
  await restored.waitForFunction(old=>document.querySelector("#currentGames .elapsed")?.textContent!==old,first)
  assert.ok((await elapsed.textContent())>first)
  assert.ok(await entry.evaluate(el=>document.activeElement===el))
  await restored.keyboard.press("Enter")
  await restored.waitForSelector("#table:not(.opening) .hand")
  assert.equal(await restored.textContent("#status"),"通信 ・ ホスト")
  assert.deepEqual(await hand(restored),original)
  await guest.getByText("ターンを終える",{exact:true}).click()
  await restored.waitForSelector("#table .hand > :nth-child(7)")
  const after=await hand(restored)
  await restored.reload({waitUntil:"domcontentloaded"})
  await restored.waitForSelector("#table .hand > :nth-child(6)")
  assert.deepEqual(await hand(restored),after)
  await restored.getByText("ターンを終える",{exact:true}).click()
  await guest.getByText("ターンを終える",{exact:true}).waitFor()
  const replacement=await context.newPage()
  await replacement.goto(origin,{waitUntil:"domcontentloaded"})
  await replacement.click("button[data-recover='"+room+"']")
  await replacement.waitForSelector("#table:not(.opening) .hand")
  await restored.getByText("接続終了",{exact:true}).waitFor()
  assert.ok(await restored.isDisabled("#surrender"))
  assert.deepEqual(await hand(replacement),after)
  replacement.once("dialog",dialog=>dialog.accept())
  await replacement.click("#surrender")
  await guest.getByText("サレンダー　あなたの勝利",{exact:true}).waitFor()
  await replacement.getByText("ロビーに戻る",{exact:true}).click()
  await replacement.waitForSelector("#finder")
  assert.deepEqual((await post(replacement,{op:"active"})).result,[])
  assert.deepEqual((await post(guest,{op:"active"})).result,[])
  console.log("PASS host tab closure, guest turn, lobby recovery, keyboard, mobile, reload, next move and completion")
}

async function lifecycle() {
  const host=await player(origin,"募集の検査",false)
  const guest=await player(origin,"参加の検査",false)
  const create=async()=>{
    await host.click("#create")
    await host.getByText("一覧に公開中",{exact:true}).waitFor()
    const [room,secret]=new URL(await host.inputValue("#invite")).hash.slice(6).split(".")
    const row=(await post(guest,{op:"list"})).result.find(r=>r.room===room)
    assert.ok(row && row.name==="募集の検査")
    return {room,secret}
  }
  const gone=await create()
  if(process.argv.includes("--idle")) {
    // Span the server-side 95s lease with the waiting dialog closed.
    await host.click("#back")
    await guest.waitForTimeout(100000)
    assert.ok((await post(guest,{op:"list"})).result.some(r=>r.room===gone.room))
    await host.click("#connect")
    await host.waitForSelector("#roomLink")
  }
  await host.reload({waitUntil:"domcontentloaded"})
  for(let i=0;i<6;i++) {
    const listed=(await post(guest,{op:"list"})).result.some(r=>r.room===gone.room)
    if(!listed) break
    await new Promise(resolve=>setTimeout(resolve,500))
  }
  assert.equal((await post(guest,{op:"enter",room:gone.room,managed:true})).status,409)
  const open=await create()
  const results=await Promise.all([post(guest,{op:"join",...open,managed:true}),post(guest,{op:"enter",room:open.room,managed:true})])
  assert.equal(results.filter(r=>r.status===200).length,1)
  assert.ok(results.some(r=>[403,409].includes(r.status)))
  console.log("PASS host disconnect, re-listing and competing invite/list claims")
}

async function online() {
  const host=await player(origin,"先攻の検査",false)
  await host.selectOption("#visibility","private")
  await host.click("#create")
  await host.waitForSelector("#invite")
  const guest=await player(await host.inputValue("#invite"),"後攻の検査",true)
  const privateRoom=new URL(guest.url()).hash.slice(6).split(".")[0]
  assert.equal((await post(guest,{op:"enter",room:privateRoom})).status,409)
  assert.equal((await post(guest,{op:"list"})).result.some(r=>r.room===privateRoom),false)
  await guest.click("#join")
  for(const p of [guest,host]) await p.waitForSelector("#table.opening .hand")
  await host.getByText("このまま",{exact:true}).click()
  assert.equal(await guest.textContent("#status"),"通信 ・ ゲスト")
  const seat=await guest.evaluate(()=>{
    const room=location.hash.slice(6)
    return {room,secret:sessionStorage.getItem("seat:"+room)}
  })
  assert.equal((await post(host,{op:"resume",...seat})).status,403)
  await guest.reload({waitUntil:"domcontentloaded"})
  await guest.getByText("全部引き直す",{exact:true}).click()
  await host.waitForSelector("#table:not(.opening) .hand > :nth-child(6)")
  guest.once("dialog",dialog=>dialog.dismiss())
  await guest.click("#surrender")
  guest.once("dialog",dialog=>dialog.accept())
  await guest.click("#surrender")
  await host.getByText("サレンダー　あなたの勝利",{exact:true}).waitFor()
  await guest.getByText("サレンダー　相手の勝利",{exact:true}).waitFor()
  for(const page of [host,guest]) {
    await page.click("#connect")
    await page.click("#exitRoom")
    await page.waitForSelector("#finder")
  }
  for(const p of [host,guest]) {
    await p.click("#archives > summary")
    await p.locator("#records summary").filter({hasText:"サレンダー"}).first().click()
    await p.locator("#records li").first().waitFor()
    assert.ok(await p.locator("#records li").count()>=4)
    await p.getByText("リプレイを見る",{exact:true}).click()
    await p.locator("#viewer[open]").waitFor()
    assert.equal(await p.locator("#publicBoard .sheet").count(),2)
    assert.equal(await p.locator("#publicBoard .hand,#publicBoard [data-pay],#publicBoard .back img").count(),0)
    await p.click("#next")
    assert.match(await p.textContent("#moment"),/対戦開始/)
    await p.click("#prev")
    await p.focus("#seek")
    await p.keyboard.press("End")
    assert.match(await p.textContent("#moment"),/サレンダー/)
    await p.click("#play")
    await p.getByText("一時停止",{exact:true}).click()
    assert.ok(await p.locator("#viewer").evaluate(e=>e.scrollWidth<=e.clientWidth))
    await p.click("#closeViewer")
    await p.click("#archives > summary")
  }
  const steps=(await post(guest,{op:"history",room:privateRoom})).result
  assert.equal(steps.at(-1).winner,0)
  assert.equal(steps[0].view.self.count,5)
  assert.doesNotMatch(JSON.stringify(steps),/"(hand|hints|choice|setup|secret)":/)
  await host.selectOption("#visibility","public")
  await host.selectOption("#hostSeat","1")
  const create=async()=>{
    await host.click("#create")
    await host.waitForSelector("#invite")
    const [room,secret]=new URL(await host.inputValue("#invite")).hash.slice(6).split(".")
    await host.getByText("一覧に公開中",{exact:true}).waitFor()
    await guest.waitForSelector("button[data-room='"+room+"']")
    return {room,secret}
  }
  const cancelled=await create()
  assert.equal((await post(guest,{op:"cancel",...cancelled})).status,403)
  await host.click("#withdraw")
  await host.waitForSelector("#finder")
  assert.equal((await post(guest,{op:"join",...cancelled})).status,403)
  const open=await create()
  const row=(await post(guest,{op:"list"})).result.find(r=>r.room===open.room)
  assert.deepEqual(Object.keys(row).sort(),["hostSeat","mode","name","room","starter","visibility"])
  assert.equal(row.name,"先攻の検査")
  assert.equal((await post(host,{op:"enter",room:open.room})).status,409)
  await host.click("#back")
  await host.click("#connect")
  await host.waitForSelector("#roomLink")
  const entry=guest.locator("button[data-room='"+open.room+"']")
  assert.match(await entry.locator("..").innerText(),/あなたは紅 ・ 先攻/)
  await entry.click()
  await guest.waitForSelector("#table.opening .hand")
  await host.waitForSelector("#table.opening .hand")
  assert.equal(await guest.textContent("#status"),"通信 ・ ゲスト")
  await host.getByText("このまま",{exact:true}).click()
  await host.getByText("相手の選択を待っています",{exact:true}).waitFor()
  await host.waitForSelector("#clock")
  await host.evaluate(()=>{
    const now=Date.now
    Date.now=()=>now()+181000
  })
  // Changing the host's wall clock must not advance the server deadline.
  await host.waitForFunction(()=>document.querySelector("#clock").textContent.includes("残り 2:"))
  assert.ok(await host.isVisible("#clock"))
  await guest.getByText("このまま",{exact:true}).click()
  await guest.waitForSelector("#table:not(.opening) .hand")
  guest.once("dialog",dialog=>dialog.accept())
  await guest.click("#surrender")
  await host.getByText("サレンダー　あなたの勝利",{exact:true}).waitFor()
  await guest.getByText("サレンダー　相手の勝利",{exact:true}).waitFor()
  assert.equal((await post(guest,{op:"join",...open})).status,403)
  assert.equal((await post(guest,{op:"list"})).result.some(r=>r.room===open.room),false)
  await guest.click("#connect")
  await guest.click("#signedIn summary")
  await guest.click("#logout")
  await guest.waitForSelector("#signedOut")
  await guest.click("#back")
  await guest.waitForSelector("#table.opening .hand")
  assert.ok(!new URL(guest.url()).hash)
  console.log("PASS practice, signup, invite-only, resume, move, public list, cancel, auto refresh, matching and logout")
}

try {
  if(process.argv.includes("--authority")) await authority()
  else if(process.argv.includes("--elapsed")) await elapsed()
  else if(process.argv.includes("--recovery")) await recovery()
  else if(process.argv.includes("--lifecycle")) await lifecycle()
  else if(process.argv.includes("--watch")) await watch()
  else if(process.argv.includes("--scopes")) await friends(scopes)
  else if(process.argv.includes("--friends")) await friends()
  else await online()
} finally {
  await browser.close()
}
