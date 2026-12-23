// Run against the local Worker only. No real profiles, authenticators or accounts.
import assert from "node:assert/strict"
import {launch,device,origin} from "./browser.mjs"

const browser=await launch()
try {
  const page=await browser.newPage()
  const replaceDevice=await device(page)
  await page.goto(origin)
  assert.equal(new URL(page.url()).origin,origin)
  const post=(path,body={})=>page.evaluate(async({path,body})=>{
    const r=await fetch(path,{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify(body)})
    return {status:r.status,data:await r.json()}
  },{path,body})
  const challenge=async(action,name)=>{
    const {status,data}=await post("/auth/start",{action,name})
    assert.equal(status,200)
    return page.evaluate(async({action,data})=>{
      const create=action!=="login"
      const publicKey=create ? PublicKeyCredential.parseCreationOptionsFromJSON(data):
        PublicKeyCredential.parseRequestOptionsFromJSON(data)
      const key=await navigator.credentials[create?"create":"get"]({publicKey})
      return key.toJSON()
    },{action,data})
  }
  const finish=async credential=>(await post("/auth/finish",{credential})).status
  for(const op of ["create","join","resume","enter","list","cancel","active","recover","friends","history","watch"]) assert.equal((await post("/signal",{op})).status,401)
  assert.equal((await post("/auth/start",{action:"add"})).status,401)
  assert.equal((await post("/auth/start",{action:"register",name:" "})).status,400)
  const registration=await challenge("register","練習者")
  assert.equal(await finish(registration),200)
  assert.equal((await post("/signal",{op:"create"})).status,401)
  const wrong=await challenge("login")
  wrong.response.userHandle="AAAA"
  assert.equal(await finish(wrong),401)
  const invalid=await challenge("login")
  invalid.response.signature="AAAA"
  assert.equal(await finish(invalid),401)
  assert.equal((await post("/auth/session")).data,null)
  const signed=await challenge("login")
  const attempts=await Promise.all([finish(signed),finish(signed)])
  assert.deepEqual(attempts.sort(),[200,400])
  assert.deepEqual((await post("/auth/session")).data,{name:"練習者",count:1})
  const session=(await page.context().cookies()).find(c=>c.name==="__Host-kagefusha")
  assert.ok(session?.httpOnly && session.secure && session.sameSite==="Lax")
  assert.equal((await post("/signal",{op:"create"})).status,426)
  const create=await post("/signal",{op:"create",managed:true,game:{mode:"deal",hostSeat:0,starter:0}})
  assert.equal(create.status,200)
  const {room,secret}=create.data
  const upgrade=()=>page.evaluate(({room,secret})=>new Promise(resolve=>{
    const ws=new WebSocket("/signal/"+room,["table",secret])
    ws.onopen=()=>{ws.close();resolve(true)}
    ws.onerror=()=>resolve(false)
  }),{room,secret})
  assert.equal(await upgrade(),true)
  await replaceDevice()
  assert.equal(await finish(await challenge("add")),200)
  assert.equal((await post("/auth/session")).data.count,2)
  assert.equal((await post("/auth/logout")).status,200)
  assert.equal(await upgrade(),false)
  await page.context().addCookies([session])
  assert.equal((await post("/auth/session")).data,null)
  assert.equal((await post("/signal",{op:"create"})).status,401)
  assert.equal(await finish(await challenge("login")),200)
  assert.equal(await upgrade(),true)
  console.log("PASS registration, login, replay, room and socket access, logout and backup passkey")
} finally {
  await browser.close()
}
