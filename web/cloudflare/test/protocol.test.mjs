import {test} from "node:test"
import assert from "node:assert/strict"
import {admit,reclaim,seatFor,token,parseSignal,settings} from "../src/protocol.ts"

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

test("a closed browser can recover its own managed seat only",()=>{
  const room={host:token(),hostPlayer:"a",managed:{id:token(),starter:1},expires:Date.now()+120000}
  assert.equal(reclaim(room,"a"),null)
  room.guest=token()
  room.guestPlayer="b"
  const {host,guest}=room
  assert.equal(reclaim(room,"c"),null)
  assert.equal(reclaim({...room,managed:undefined},"a"),null)
  assert.equal(reclaim(room,"a"),"host")
  assert.equal(room.guest,guest)
  assert.equal(seatFor(room,host,"a"),null)
  assert.equal(seatFor(room,room.host,"a"),"host")
  assert.equal(reclaim(room,"b"),"guest")
  assert.equal(seatFor(room,guest,"b"),null)
  assert.equal(reclaim({...room,expires:Date.now()},"b"),null)
})

test("the match clock starts once when the second seat is taken",t=>{
  t.mock.timers.enable({apis:["Date"],now:100000})
  for(const op of ["join","enter"]) {
    const room={host:token(),hostPlayer:"a",listing:token(),invite:token(),
      managed:{id:token(),starter:0},expires:Date.now()+60000}
    assert.equal(admit(room,"join",token(),"b"),null)
    assert.equal(room.managed.started,undefined)
    t.mock.timers.tick(5000)
    const start=Date.now()
    const guest=admit(room,op,room.invite,"b")
    assert.ok(guest)
    assert.equal(room.managed.started,start)
    t.mock.timers.tick(10000)
    assert.equal(admit(room,"resume",guest,"b"),guest)
    assert.equal(reclaim(room,"a"),"host")
    assert.equal(room.managed.started,start)
  }
})

test("a listed seat can be claimed once, through the list or an invitation",()=>{
  const invite=token(), listing=token()
  const room={host:token(),hostPlayer:"host",invite,listing,expires:Date.now()+60000}
  assert.equal(admit({...room,listing:undefined},"enter",undefined,"other"),null)
  assert.equal(admit(room,"enter",undefined,"host"),null)
  const byLink={...room}
  assert.ok(admit(byLink,"join",invite,"guest"))
  assert.equal(admit(byLink,"enter",undefined,"other"),null)
  const key=admit(room,"enter",undefined,"guest")
  assert.ok(key && key!==invite)
  assert.equal(room.listing,undefined)
  assert.equal(admit(room,"join",invite,"other"),null)
  assert.equal(admit(room,"enter",undefined,"other"),null)
  assert.equal(admit(room,"resume",key,"guest"),key)
})

test("public match options are limited to the two seats and supported starting positions",()=>{
  const game={mode:"deal",hostSeat:0,starter:1}
  assert.deepEqual(settings({...game,name:"ignored",invite:"ignored"}),game)
  assert.equal(settings({...game,mode:"scene"}),null)
  assert.equal(settings({...game,visibility:"friends"}).visibility,"friends")
  assert.equal(settings({...game,visibility:"private"}),null)
  for(const input of [null,{},1,{...game,mode:"ordered"},{...game,starter:"1"},{...game,hostSeat:2}])
    assert.equal(settings(input),null)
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
