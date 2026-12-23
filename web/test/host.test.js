import test from "node:test"
import assert from "node:assert/strict"
import { Match, normalize, delivery } from "../public/host.js"

const frame = seq => ({seq, player:0, events:[], pending:[],
  self:{life:17,field:[],chakra:[!seq]},other:{life:15,field:[],chakra:[]}})
function fixture() {
  const calls = [], messages = []
  const runtime = { async call(command) {
    calls.push(command)
    const seq = calls.length - 1
    return {views:[frame(seq), frame(seq)]}
  }}
  const game = new Match(runtime, (seat,m) => messages.push({seat,m}))
  const ask = (action, requestId=1, baseSeq=0) => ({action, requestId, baseSeq, matchId:game.id})
  return {game,calls,messages,ask}
}

test("duplicate before sequence check, including concurrent requests", async () => {
  const {game,calls,ask} = fixture()
  await game.open("ordered")
  const play = ask({kind:"support",source:"S0",cost:[0]})
  const received = await Promise.all([game.submit(0,play),game.submit(0,play)])
  assert.deepEqual(received,[{ok:true},{ok:true}])
  assert.equal(calls.length,2)
  assert.equal((await game.submit(0,ask({kind:"pass"}))).message,"duplicate")
  assert.equal((await game.submit(0,ask({kind:"pass"},2))).message,"stale")
  assert.equal(game.frame(0).history.length,1)
  game.connected = false
  assert.equal((await game.submit(0,ask({kind:"end"},3,1))).message,"session")
  assert.equal(calls.length,2)
})

test("connection owns seat, deal order and redraw decision stay at host", async () => {
  const {game,calls,messages,ask} = fixture()
  await game.open("deal",1)
  await game.submit(0,ask({kind:"redraw"}))
  assert.deepEqual(messages.map(m=>m.seat),[0,1,0])
  assert.equal(game.frame(1).ready,false)
  await game.submit(1,ask({kind:"keep"}))
  const setup = JSON.parse(calls[1])
  assert.equal(new Set(setup.first.redraw).size,30)
  assert.equal(setup.second.redraw,undefined)
  assert.equal(JSON.stringify(messages).includes("redraw"),false)
  assert.equal((await game.submit(1,{...ask({kind:"end"},2,1),seat:0})).message,"input")
  assert.equal(calls.length,2)
})

test("surrender is tied to the submitting seat and final across reconnects",async()=>{
  for(const mode of ["deal","ordered"]) {
    const {game,ask,calls}=fixture()
    await game.open(mode)
    const intent=ask({kind:"surrender",seat:0})
    assert.equal((await game.submit(1,intent)).ok,true)
    assert.equal((await game.submit(1,intent)).ok,true)
    for(const seat of [0,1]) {
      const {frame}=game.snapshot(seat)
      assert.deepEqual(frame.result,{winner:0,reason:"surrender"})
      assert.equal(frame.opening,false)
      assert.equal(frame.history.length,1)
      assert.equal((await game.submit(seat,ask({kind:"surrender"},2))).error,"illegal")
    }
    assert.equal(calls.length,1)
  }
})

test("clock runs only for outstanding decisions and cannot be extended by retries",async()=>{
  for(const active of [null,0,1]) {
    const {game,ask,calls}=fixture()
    let t=100
    game.now=()=>t
    game.idleMs=180000
    await game.open("deal")
    t+=120000
    if(active!==null) await game.submit(active,ask({kind:"keep"}))
    assert.equal(game.snapshot(0).frame.remaining,60000)
    game.connected=false
    t+=60000
    game.expire()
    assert.deepEqual(game.frame(1).result,{winner:active,reason:"timeout"})
    assert.equal(game.frame(1).remaining,null)
    assert.equal(calls.length,1)
  }
  const {game,ask,calls}=fixture()
  let t=0
  game.now=()=>t
  game.idleMs=300
  await game.open("ordered")
  t=290
  await game.submit(0,ask({kind:"pass"}))
  t=310
  await game.submit(0,ask({kind:"pass"}))
  await game.submit(1,ask({kind:"pass"},1,1))
  assert.equal(game.frame(0).remaining,280)
  t=590
  assert.equal((await game.submit(0,ask({kind:"pass"},2,1))).message,"stale")
  assert.deepEqual(game.frame(0).result,{winner:1,reason:"timeout"})
  assert.equal(calls.length,2)
  const practice=fixture().game
  await practice.open("deal")
  assert.equal(practice.frame(0).remaining,null)
})

test("a move submitted on time is not timed out during WASM evaluation",async()=>{
  const {game,ask}=fixture()
  let now=0
  game.now=()=>now
  game.idleMs=100
  await game.open("ordered")
  game.runtime.call=async()=>{
    now=110
    game.expire()
    return {views:[frame(1),frame(1)]}
  }
  now=99
  assert.equal((await game.submit(0,ask({kind:"pass"}))).ok,true)
  assert.equal(game.frame(0).result,null)
  assert.equal(game.frame(0).remaining,100)
})

test("malformed actions cannot reach the engine", () => {
  for (const action of [{kind:"auto"}, {kind:"open"}, {kind:"attack",source:"serial7"},
      {kind:"support",index:0,windowStart:-1}, {kind:"set",slot:5},{kind:"support",cost:[-1]}, {kind:"main",targets:["xS1"]}]) {
    assert.equal(normalize(action),null)
  }
})

test("display revisions handle loss, duplicate frames and seat-private acknowledgements", async ()=>{
  const {game,ask}=fixture()
  await game.open("deal")
  const initial=game.frame(0), other=game.frame(1)
  await game.submit(0,ask({kind:"keep"}))
  const ready=game.frame(0)
  assert.equal(ready.seq,initial.seq)
  assert.equal(delivery(initial,ready),"apply")
  assert.deepEqual(other,game.frame(1))
  assert.equal(delivery(ready,ready),"ignore")
  assert.equal(delivery(ready,initial),"ignore")
  await game.submit(1,ask({kind:"keep"}))
  const current=game.snapshot(0)
  assert.equal(delivery(initial,current.frame),"sync")
  assert.equal(delivery(initial,current.frame,true),"apply")
  assert.equal(delivery(ready,{...ready,matchId:"foreign"},true),"invalid")
  assert.equal(delivery(ready,{...ready,seq:99}),"invalid")
  assert.deepEqual(current.receipt,{ok:true})
})

test("old receipts remain idempotent even after repeated rejected actions",async()=>{
  const {game,ask,calls}=fixture()
  await game.open("ordered")
  const first=ask({kind:"end"})
  await game.submit(0,first)
  for(let i=2;i<140;i++) await game.submit(0,ask({kind:"end"},i))
  assert.deepEqual(await game.submit(0,first),{ok:true})
  assert.equal(calls.length,2)
})

test("automatic halts retain the last frame, history and reason without exposing internal errors", async()=>{
  for(const error of ["unresolved","unsupported","illegal"]) {
    const {game,ask,calls}=fixture()
    await game.open("ordered")
    game.runtime.call=async cmd=>{
      calls.push(cmd)
      if(cmd==="auto") return {error,message:"private detail"}
      const v={...frame(1),winner:null,player:null}
      return {views:[v,v]}
    }
    assert.deepEqual(await game.submit(0,ask({kind:"end"})),{ok:true})
    for (const seat of [0,1]) {
      const f=game.snapshot(seat).frame
      assert.equal(f.stopped.kind,error)
      assert.equal(JSON.stringify(f).includes("private detail"),false)
      assert.equal(f.seq,1)
      assert.equal(f.history.length,1)
      assert.equal(f.view.winner,null)
    }
    assert.equal((await game.submit(0,ask({kind:"pass"},2,1))).error,"illegal")
    await game.automatic()
    assert.equal(calls.filter(x=>x==="auto").length,1)
  }
})
