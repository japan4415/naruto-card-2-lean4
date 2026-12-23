import wasm from "../generated/runtime.wasm"
import program from "../generated/program.json"
import {runtime} from "./runtime.js"
import {table} from "./table.js"
import {appendSteps} from "./records.ts"
import type {Room,Seat} from "./protocol.ts"

type Game=Awaited<ReturnType<typeof table>>
type Step={n:number,step:unknown}
type Command={requestId:number,type:"intent"|"sync",matchId?:string,baseSeq?:number,action?:unknown}
type Delivery={ws:WebSocket,seat:Seat,input:Command}

function send(ws:WebSocket,message:unknown) {
  if(ws.readyState!==WebSocket.OPEN) return
  try {ws.send(JSON.stringify(message))} catch {ws.close(1011,"Reconnect")}
}

export class Authority {
  private game?:Game
  constructor(private state:DurableObjectState,private db:D1Database) {}

  // The caller serializes all game input, reconnects and alarms. Commit the
  // private state and the public log outbox before acknowledging any move.
  async advance(room:Room,request?:Delivery) {
    if(!room.managed || !room.guest) return
    const store=this.state.storage
    const {id,starter}=room.managed
    const hostSeat=room.hostSeat ?? 0
    const seat=request?.seat==="host"?hostSeat:1-hostSeat
    const clients=this.state.getWebSockets().filter(ws=>ws.readyState===WebSocket.OPEN)
    // A logged-out socket must not keep receiving a seat's private updates.
    const digests=clients.map(ws=>ws.deserializeAttachment().session)
    if(digests.length) {
      const {results}=await this.db.prepare("SELECT digest FROM sessions WHERE digest IN (?,?) AND expires>?")
        .bind(digests[0],digests[1] ?? digests[0],Date.now()).all<{digest:string}>()
      for(const [i,ws] of clients.entries()) {
        if(!results.some(row=>row.digest===digests[i])) ws.close(4000,"Expired")
      }
    }
    if(request && (!clients.includes(request.ws) || request.ws.readyState!==WebSocket.OPEN)) return
    let result
    try {
      const saved=this.game?undefined:await store.get("journal")
      const first=!this.game && !saved
      const game=this.game ??= await table(await runtime(wasm,program),program.id,starter,saved)
      game.expire()
      if(request?.input.type==="intent") result=await game.play(seat,request.input)
      const {journal,steps,frames}=game
      const pending=await store.get<Step[]>("pending") ?? []
      pending.push(...steps)
      const alarm=Math.min(room.expires,journal.deadline ?? room.expires)
      if(first || request?.input.type==="intent" || steps.length) {
        await store.transaction(async tx=>{
          await tx.put("journal",journal)
          if(pending.length) await tx.put("pending",pending)
          await tx.setAlarm(pending.length?Math.min(alarm,Date.now()+5000):alarm)
        })
      }
      if(pending.length) {
        try {
          await appendSteps(this.db,id,room,pending)
          await store.transaction(async tx=>{
            await tx.delete("pending")
            await tx.setAlarm(alarm)
          })
        } catch {
          // Replaying the outbox is idempotent, even if D1 committed first.
          await store.setAlarm(Math.min(alarm,Date.now()+5000))
        }
      } else if(!request) await store.setAlarm(alarm)
      steps.length=0
      const sync=request?.input.type==="sync"
      for(const role of ["host","guest"] as const) {
        const index=role==="host"?hostSeat:1-hostSeat
        for(const ws of this.state.getWebSockets(role)) {
          if(first || (sync && request?.ws===ws)) send(ws,game.snapshot(index))
          else for(const frame of frames) if(frame.seat===index) send(ws,frame.frame)
        }
      }
      frames.length=0
      if(request && result) send(request.ws,{type:"result",id:request.input.requestId,result})
    } catch(error) {
      // Never keep using an engine that may have advanced past durable state.
      this.game?.close()
      this.game=undefined
      throw error
    }
  }
}
