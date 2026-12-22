// Two isolated contexts, each with a separate virtual passkey and cookie jar.
import assert from "node:assert/strict"
import {launch,device,origin} from "./browser.mjs"

const browser=await launch()
async function player(url,name,guest) {
  assert.equal(new URL(url).origin,origin)
  const page=await browser.newPage(guest ? {viewport:{width:390,height:844}} : {})
  page.setDefaultTimeout(15000)
  page.on("pageerror",e=>console.error(e.message))
  page.on("response",r=>{
    if(r.status()===429) console.error("Rate limited",new URL(r.url()).pathname,r.request().postDataJSON()?.op)
  })
  await device(page)
  let requests=0
  page.on("request",r=>{if(r.url().includes("/auth/")) requests++})
  await page.goto(url,{waitUntil:"domcontentloaded"})
  if(!guest) {
    await page.waitForSelector("#table.opening .hand")
    assert.equal(requests,0)
    await page.click("#connect")
  }
  await page.waitForSelector("#signedOut")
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
  if(guest) assert.equal(page.url(),url)
  return page
}

const post=(p,data)=>p.evaluate(async body=>{
  const res=await fetch("/signal",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify(body)})
  return {status:res.status,result:await res.json()}
},data)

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
  assert.equal((await post(guest,{op:"enter",room:gone.room})).status,409)
  await host.click("#connect")
  const open=await create()
  const results=await Promise.all([post(guest,{op:"join",...open}),post(guest,{op:"enter",room:open.room})])
  assert.equal(results.filter(r=>r.status===200).length,1)
  assert.ok(results.some(r=>[403,409].includes(r.status)))
  console.log("PASS host disconnect, re-listing and competing invite/list claims")
}

async function online() {
  const host=await player(origin,"先攻の検査",false)
  await host.selectOption("#visibility","private")
  await host.selectOption("#mode","scene")
  await host.click("#create")
  await host.waitForSelector("#invite")
  const guest=await player(await host.inputValue("#invite"),"後攻の検査",true)
  const privateRoom=new URL(guest.url()).hash.slice(6).split(".")[0]
  assert.equal((await post(guest,{op:"enter",room:privateRoom})).status,409)
  assert.equal((await post(guest,{op:"list"})).result.some(r=>r.room===privateRoom),false)
  await guest.click("#join")
  await guest.waitForSelector('[data-key="S0"]')
  await host.waitForSelector("#curve[d]")
  assert.equal(await guest.textContent("#status"),"通信 ・ ゲスト")
  const seat=await guest.evaluate(()=>{
    const room=location.hash.slice(6)
    return {room,secret:sessionStorage.getItem("seat:"+room)}
  })
  assert.equal((await post(host,{op:"resume",...seat})).status,403)
  await guest.reload({waitUntil:"domcontentloaded"})
  await guest.waitForSelector('[data-key="S0"]')
  await guest.click('[data-key="S0"]')
  await guest.getByText("チャクラを自動選択",{exact:true}).click()
  await guest.getByText("発動する",{exact:true}).click()
  await host.getByText("パスする",{exact:true}).waitFor()
  for(const page of [host,guest]) {
    await page.click("#connect")
    await page.click("#exitRoom")
    await page.waitForSelector("#finder")
  }
  await host.selectOption("#visibility","public")
  await host.selectOption("#mode","deal")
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
  assert.deepEqual(Object.keys(row).sort(),["hostSeat","mode","name","room","starter"])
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
  if(process.argv.includes("--lifecycle")) await lifecycle()
  else await online()
} finally {
  await browser.close()
}
