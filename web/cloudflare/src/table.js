import {Match,normalize} from "../../public/host.js"
import {publicStep} from "../../public/snapshot.js"

export const turnMs=180000

// Only the room's Durable Object stores this journal. It includes deck orders
// and accepted choices, so it must never be sent to browsers or the public log.
export async function table(engine,program,starter,saved,clock=Date.now) {
  const frames=[],steps=[]
  const game=new Match(engine,(seat,frame)=>frames.push({seat,frame}),turnMs,clock)
  const journal=saved ?? {program,id:game.id,starter,orders:[],moves:[],rejected:[null,null],next:0}
  const shuffle=game.shuffle
  let cursor=0
  game.shuffle=()=>{
    if(cursor===journal.orders.length) {
      if(restoring) throw Error("Missing shuffle")
      journal.orders.push(shuffle())
    }
    return journal.orders[cursor++]
  }
  let restoring=!!saved
  game.id=journal.id
  game.record=data=>{
    if(!restoring) steps.push({n:journal.next++,step:publicStep(data)})
  }
  try {
    if(program!==journal.program) throw Error("Match program changed")
    if(restoring) game.idleMs=0
    await game.open("deal",journal.starter)
    if(restoring) {
      for(const {seat,requestId,baseSeq,action} of journal.moves) {
        const reply=await game.submit(seat,{matchId:game.id,requestId,baseSeq,action})
        if(!reply.ok) throw Error("Match replay diverged")
        frames.length=0
      }
      if(cursor!==journal.orders.length) throw Error("Unused shuffle")
      for(const [seat,entry] of journal.rejected.entries()) {
        if(!entry) continue
        game.lastId ??= [-1,-1]
        game.lastId[seat]=entry.id
        game.receipts[seat].set(entry.id,entry.receipt)
      }
      if(journal.timeout) game.finish(journal.timeout.winner,"timeout")
      game.idleMs=turnMs
      game.deadline=journal.deadline
      restoring=false
    }
    frames.length=0
    journal.deadline=game.deadline
  } catch(error) {
    engine.close()
    throw error
  }
  function expire() {
    game.expire()
    if(game.result?.reason==="timeout") journal.timeout=game.result
    journal.deadline=game.deadline
  }
  async function play(seat,input) {
    expire()
    const before=game.lastId?.[seat] ?? -1
    const reply=await game.submit(seat,input)
    if(game.lastId?.[seat]>before) {
      const id=game.lastId[seat]
      journal.rejected[seat]=reply.ok?null:{id,receipt:game.receipts[seat].get(id)}
    }
    if(reply.ok && input.requestId>before) {
      const {requestId,baseSeq,action}=input
      journal.moves.push({seat,requestId,baseSeq,action:normalize(action)})
    }
    if(game.result?.reason==="timeout") journal.timeout=game.result
    journal.deadline=game.deadline
    return reply
  }
  return {journal,play,expire,frames,steps,snapshot:seat=>game.snapshot(seat),close:()=>engine.close()}
}
