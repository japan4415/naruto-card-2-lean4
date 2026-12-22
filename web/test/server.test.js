import test from "node:test"
import assert from "node:assert/strict"
import {once} from "node:events"
import {server} from "../server.js"

test("one-use invitations and role-specific signaling", async t => {
  const app=server().listen(0,"127.0.0.1")
  t.after(()=>app.close())
  await once(app,"listening")
  const url="http://127.0.0.1:"+app.address().port
  const post=async (data,status=200)=>{
    const result=await fetch(url+"/signal",{method:"POST",headers:{"Content-Type":"application/json"},
      body:JSON.stringify(data)})
    assert.equal(result.status,status)
    return result.json()
  }
  const host=await post({op:"create"})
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
