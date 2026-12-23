import assert from "node:assert/strict"
import {readFile} from "node:fs/promises"
import test from "node:test"
import {table,turnMs} from "../src/table.js"
import {existsSync} from "node:fs"

const prepared=existsSync(new URL("../.cloudflare/table/program.json",import.meta.url))
const check=prepared ? test : test.skip

const artifact=name=>readFile(new URL("../.cloudflare/table/"+name,import.meta.url))
let wasm,program
async function start(now,saved) {
  const {runtime}=await import("../src/runtime.js")
  wasm ??= await WebAssembly.compile(await artifact("runtime.wasm"))
  program ??= JSON.parse(await artifact("program.json"))
  return table(await runtime(wasm,program),program.id,1,saved,now)
}
const intent=(match,seat,kind,requestId)=>({
  matchId:match.journal.id,baseSeq:match.snapshot(seat).frame.seq,requestId,action:{kind}
})

check("Lean replay restores both private views, choices, receipts and the original deadline",async()=>{
  let now=100
  const first=await start(()=>now)
  const initial=first.snapshot(0)
  assert.equal(first.steps.length,1)
  assert.equal(first.journal.deadline,now+turnMs)
  const redraw=intent(first,0,"redraw",1)
  now+=25000
  assert.ok((await first.play(0,redraw)).ok)
  assert.deepEqual(first.snapshot(0).frame.view,initial.frame.view)
  assert.equal(first.snapshot(1).frame.ready,false)
  assert.equal(first.steps.length,1)
  const copy=async source=>{
    const saved=structuredClone(source.journal)
    const next=await start(()=>now,saved)
    for(const i of [0,1]) assert.deepEqual(next.snapshot(i),source.snapshot(i))
    assert.equal(next.steps.length,0)
    assert.equal(next.frames.length,0)
    assert.deepEqual(next.journal,source.journal)
    source.close()
    return next
  }
  const restored=await copy(first)
  assert.ok((await restored.play(0,redraw)).ok)
  assert.equal(restored.journal.moves.length,1)
  assert.ok((await restored.play(1,intent(restored,1,"keep",1))).ok)
  const next=await copy(restored)
  assert.equal(next.snapshot(1).frame.view.self.count,6)
  now+=3000
  assert.ok((await next.play(0,intent(next,0,"end",2))).error)
  assert.equal(next.journal.moves.length,2)
  assert.ok((await next.play(1,intent(next,1,"end",2))).ok)
  const again=await copy(next)
  assert.equal(again.snapshot(0).frame.view.self.count,7)
  now=again.journal.deadline
  const late=await again.play(0,intent(again,0,"surrender",3))
  assert.equal(late.error,"illegal")
  assert.deepEqual(again.snapshot(0).frame.result,{winner:1,reason:"timeout"})
  assert.equal(again.steps.length,1)
  const final=await copy(again)
  final.expire()
  assert.equal(final.steps.length,0)
  final.close()
})

check("replaying a recorded match cannot substitute new cards or another program",async()=>{
  const match=await start(()=>50)
  const saved=structuredClone(match.journal)
  match.close()
  await assert.rejects(start(()=>60,{...saved,program:"old"}),/program changed/)
  await assert.rejects(start(()=>60,{...saved,orders:[]}),/Missing shuffle/)
})
