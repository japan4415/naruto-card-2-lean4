import test from "node:test"
import assert from "node:assert/strict"
import { Match, normalize } from "../public/host.js"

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

test("malformed actions cannot reach the engine", () => {
  for (const action of [{kind:"auto"}, {kind:"open"}, {kind:"attack",source:"serial7"},
      {kind:"set",slot:5},{kind:"support",cost:[-1]}, {kind:"main",targets:["xS1"]}]) {
    assert.equal(normalize(action),null)
  }
})
