import test from "node:test"
import assert from "node:assert/strict"
import {once} from "node:events"
import {resolve} from "node:path"
import {assetPath,server} from "../server.js"

test("a hidden parent is allowed, hidden assets and escaped paths are not", () => {
  const root=resolve(".lake/package/public")
  assert.equal(assetPath(root,"/"),resolve(root,"index.html"))
  assert.equal(assetPath(root,"/engine/runtime.wasm"),resolve(root,"engine/runtime.wasm"))
  for (const path of ["/../server.js","/../public-copy/app.js","/.git/config","/assets/.env"]) {
    assert.equal(assetPath(root,path),null)
  }
})

test("one-use invitations and role-specific signaling", async t => {
  const app=server().listen(0,"127.0.0.1")
  t.after(()=>app.close())
  await once(app,"listening")
  const url="http://127.0.0.1:"+app.address().port
  const local=await fetch(url+"/auth/session",{method:"POST"})
  assert.deepEqual(await local.json(),{local:true})
  for (const path of ["/signal","/auth/session"]) {
    const foreign=await fetch(url+path,{method:"POST",headers:{
      "Content-Type":"application/json",Origin:"https://example.com"},body:'{"op":"create"}'})
    assert.equal(foreign.status,403)
  }
  const post=async (data,status=200)=>{
    const result=await fetch(url+"/signal",{method:"POST",headers:{"Content-Type":"application/json"},
      body:JSON.stringify(data)})
    assert.equal(result.status,status)
    return result.json()
  }
  const listing={mode:"deal",hostSeat:1,starter:1}
  const first=await post({op:"create",listing})
  await post({op:"cancel",room:first.room,secret:first.invite},403)
  await post({op:"cancel",room:first.room,secret:first.secret})
  await post({op:"join",room:first.room,secret:first.invite},403)
  assert.deepEqual(await post({op:"list"}),[])
  const open=await post({op:"create",listing})
  const rows=await post({op:"list"})
  assert.equal(rows.length,1)
  assert.deepEqual(Object.keys(rows[0]).sort(),["hostSeat","mode","name","room","starter"])
  assert.equal(rows[0].room,open.room)
  await post({op:"enter",room:open.room})
  await post({op:"enter",room:open.room},409)
  await post({op:"join",room:open.room,secret:open.invite},403)
  assert.deepEqual(await post({op:"list"}),[])
  const host=await post({op:"create"})
  await post({op:"enter",room:host.room},409)
  const {room,invite}=host
  await post({op:"join",room,secret:"wrong"},403)
  const guest=await post({op:"join",room,secret:invite})
  await post({op:"join",room,secret:invite},403)
  await post({op:"resume",room,secret:invite},403)
  await post({...guest,op:"resume"})
  await post({...guest,op:"send",message:{type:"offer",id:"a",sdp:"test"}},400)
  await post({...host,op:"send",message:{type:"intent"}},400)
  await post({...host,op:"send",message:{type:"offer",id:"a",sdp:"test"}})
  assert.deepEqual(await post({...guest,op:"listen"}),{type:"offer",id:"a",sdp:"test"})
  await post({op:"create",payload:"x".repeat(33000)},413)
  assert.equal((await fetch(url+"/%2e%2e%2fserver.js")).status,404)
})
