// Two isolated contexts, each with a separate virtual passkey and cookie jar.
import assert from "node:assert/strict"
import {launch,device,origin} from "./browser.mjs"

const browser=await launch()
async function player(url,name,guest) {
  assert.equal(new URL(url).origin,origin)
  const page=await browser.newPage(guest ? {viewport:{width:390,height:844}} : {})
  page.setDefaultTimeout(15000)
  page.on("pageerror",e=>console.error(e.message))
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

try {
  const host=await player(origin,"先攻の検査",false)
  await host.selectOption("#mode","scene")
  await host.click("#create")
  await host.waitForSelector("#invite")
  const guest=await player(await host.inputValue("#invite"),"後攻の検査",true)
  await guest.click("#join")
  await guest.waitForSelector('[data-key="S0"]')
  await host.waitForSelector("#curve[d]")
  assert.equal(await guest.textContent("#status"),"通信 ・ ゲスト")
  const seat=await guest.evaluate(()=>{
    const room=location.hash.slice(6)
    return {room,secret:sessionStorage.getItem("seat:"+room)}
  })
  const status=await host.evaluate(async seat=>(await fetch("/signal",{method:"POST",
    headers:{"Content-Type":"application/json"},body:JSON.stringify({op:"resume",...seat})})).status,seat)
  assert.equal(status,403)
  await guest.reload({waitUntil:"domcontentloaded"})
  await guest.waitForSelector('[data-key="S0"]')
  await guest.click('[data-key="S0"]')
  await guest.getByText("チャクラを自動選択",{exact:true}).click()
  await guest.getByText("発動する",{exact:true}).click()
  await host.getByText("パスする",{exact:true}).waitFor()
  await guest.click("#connect")
  await guest.click("#signedIn summary")
  await guest.click("#logout")
  await guest.waitForSelector("#signedOut")
  await guest.click("#back")
  await guest.waitForSelector("#table.opening .hand")
  assert.ok(!new URL(guest.url()).hash)
  console.log("PASS practice, signup, signed invitation, two-seat WebRTC, account-bound resume, move and logout")
} finally {
  await browser.close()
}
