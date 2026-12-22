import {test} from "node:test"
import assert from "node:assert/strict"
import {admit,seatFor,token,parseSignal} from "../src/protocol.ts"

test("one invitation, a separate guest seat and an absolute expiry",()=>{
  const invite=token()
  const room={host:token(),hostPlayer:"a",invite,expires:Date.now()+60000}
  assert.equal(admit(room,"resume",room.host,"a"),null)
  assert.equal(admit(room,"join",room.host,"b"),null)
  assert.equal(admit(room,"join",invite,undefined),null)
  assert.equal(admit({...room,hostPlayer:undefined},"join",invite,"b"),null)
  const guest=admit(room,"join",invite,"b")
  assert.ok(guest && guest!==invite && guest!==room.host)
  assert.equal(admit(room,"join",invite,"b"),null)
  assert.equal(admit(room,"join",undefined,"b"),null)
  assert.equal(admit(room,"resume",invite,"b"),null)
  assert.equal(admit(room,"resume",guest,"a"),null)
  assert.equal(admit(room,"resume",guest,"b"),guest)
  assert.equal(seatFor(room,guest,"b"),"guest")
  assert.equal(seatFor(room,guest,"a"),null)
  assert.equal(seatFor(room,room.host,"a"),"host")
  assert.equal(seatFor(room,room.host,"b"),null)
  assert.equal(seatFor(room,room.host,null),null)
  room.expires=Date.now()
  assert.equal(admit(room,"resume",guest,"b"),null)
  assert.equal(seatFor(room,room.host,"a"),null)
})

test("signaling filters roles, size, payload and transport settings",()=>{
  const id=crypto.randomUUID()
  const offer={id,type:"offer",sdp:"v=0"}
  const ready={id,type:"ready"}
  const answer={...offer,type:"answer"}
  for(const [seat,other,message] of [["guest","host",ready],["host","guest",offer],["guest","host",answer]]) {
    const raw=JSON.stringify({...message,iceServers:[{}],secret:"ignore",cards:["ignored"]})
    assert.deepEqual(parseSignal(seat,raw),message)
    assert.equal(parseSignal(other,raw),null)
  }
  for(const raw of [new ArrayBuffer(1),"not JSON","null",JSON.stringify({...offer,id:1}),
    JSON.stringify({...offer,type:"frame"}),JSON.stringify({...offer,sdp:"x".repeat(32768)})]) {
    assert.equal(parseSignal("host",raw),null)
  }
})
