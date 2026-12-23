import { Authority } from "./authority.ts"
import { DurableObject } from "cloudflare:workers"
import { admit, reclaim, isToken, parseSignal, seatFor, settings, token, type Room, type Seat } from "./protocol.ts"
import { account, auth, json, production } from "./auth.ts"
import { active, append, history, watch } from "./records.ts"
import { friends } from "./friends.ts"
import { available, listings, presence, reserve, unlist } from "./lobbies.ts"

type SignalBody={
  op?:string,room?:string,secret?:string,listing?:unknown,action?:unknown,code?:unknown,
  n?:number,step?:unknown,watch?:boolean,managed?:boolean,game?:unknown
}
type RoomCommand={
  op:string,secret:string,player:string,listed:boolean,friendsOnly:boolean,allowed:boolean,
  n:number,step:unknown,hostSeat:0|1,consent:boolean,managed:boolean,starter:0|1
}

const reject=(status:number)=>json(null,status)
const lifetime=4*60*60*1000
type IceServer={urls:string|string[],username?:string,credential?:string}
const stun=[{urls:"stun:stun.cloudflare.com:3478"}]

async function ice(env:Env):Promise<IceServer[]> {
  if (!env.TURN_API_TOKEN || !env.TURN_KEY_ID) return stun
  try {
    const key=encodeURIComponent(env.TURN_KEY_ID)
    const res=await fetch("https://rtc.live.cloudflare.com/v1/turn/keys/"+key+"/credentials/generate-ice-servers",{
      method:"POST",headers:{Authorization:"Bearer "+env.TURN_API_TOKEN,"Content-Type":"application/json"},
      body:JSON.stringify({ttl:3600}),signal:AbortSignal.timeout(4000)
    })
    if(res.ok) {
      const {iceServers}=await res.json<{iceServers:IceServer[]|IceServer}>()
      const list=Array.isArray(iceServers)?iceServers:[iceServers]
      if(list.length && list.every(s=>s?.urls)) return list
    }
  } catch { /* Keep direct connections available if TURN is temporarily unavailable. */ }
  return stun
}

export default {
  async fetch(request:Request,env:Env) {
    const url=new URL(request.url)
    const authenticating=url.pathname.startsWith("/auth/")
    if (!authenticating && !url.pathname.startsWith("/signal")) {
      if(url.hostname.endsWith(".workers.dev") && ["/","/index.html"].includes(url.pathname))
        return Response.redirect(production+"/",302)
      return env.ASSETS.fetch(request)
    }
    if (url.origin!==production && url.origin!=="http://localhost:8788") return reject(403)
    if (request.headers.get("Origin")!==url.origin) return reject(403)
    const ip=request.headers.get("CF-Connecting-IP") ?? "local"
    if(authenticating) {
      if(!(await env.AUTH_LIMIT.limit({key:ip})).success) return reject(429)
      return auth(request,env.DB,url)
    }
    if (request.method==="GET" && request.headers.get("Upgrade")?.toLowerCase()==="websocket") {
      if(!(await env.ROOM_LIMIT.limit({key:ip})).success) return reject(429)
      const user=await account(env.DB,request)
      if(!user) return reject(401)
      const room=url.pathname.split("/")[2]
      if(!isToken(room) || url.pathname!=="/signal/"+room) return reject(400)
      const headers=new Headers(request.headers)
      headers.delete("Cookie")
      headers.set("X-Table-Player",user.id)
      headers.set("X-Table-Session",user.digest)
      return env.ROOMS.getByName(room).fetch(request.url,{headers})
    }
    const recording=url.pathname==="/signal/record"
    if ((!recording && url.pathname!=="/signal") || request.method!=="POST") return reject(405)
    if (request.headers.get("Content-Type")!=="application/json") return reject(415)
    const size=Number(request.headers.get("Content-Length"))
    if(!Number.isInteger(size) || size<1 || size>(recording?49152:1024)) return reject(413)
    const body=await request.json<SignalBody>().catch(()=>null)
    // Browsers polling the list must not consume the join/reconnect allowance.
    const reading=body?.op==="active" || body?.op==="history" || body?.op==="watch"
    const bucket=reading || body?.op==="list"?body.op+":"+ip:ip
    const limiter=recording || reading?env.RECORD_LIMIT:env.ROOM_LIMIT
    if(!(await limiter.limit({key:bucket})).success) return reject(429)
    const user=await account(env.DB,request)
    if(!user) return reject(401)
    if(recording) {
      if(!isToken(body?.room) || !isToken(body?.secret) || body?.op!=="record") return reject(400)
      return env.ROOMS.getByName(body.room).fetch("https://room.internal/"+body.room,{
        method:"POST",body:JSON.stringify({op:"record",player:user.id,secret:body.secret,n:body.n,step:body.step})
      })
    }
    if(body?.op==="history" || body?.op==="watch") {
      if(body.room!==undefined && !isToken(body.room)) return reject(400)
      if(body.op==="watch") return watch(env.DB,user.id,body.room)
      return history(env.DB,user.id,body.room,body.n)
    }
    if(body?.op==="active") return json(await active(env.DB,user.id))
    if(body?.op==="friends") return friends(env.DB,user.id,body)
    if(body?.op==="list") return json(await listings(env.DB,user.id))
    if(!body?.op || !["create","join","resume","recover","enter","cancel"].includes(body.op)) return reject(400)
    const id=body.op==="create"?token():body.room
    if(!isToken(id)) return reject(403)
    const listed=body.op==="create" && body.listing!==undefined
    const managed=body.managed===true
    // Keep in-flight browser-hosted games compatible, but never start a new one.
    if(body.op==="create" && !managed) return reject(426)
    let friendsOnly=false,hostSeat:0|1=0,starter:0|1=0
    if(body.op==="create") {
      const game=settings(listed?body.listing:body.game)
      if(!game) return reject(400)
      hostSeat=game.hostSeat
      starter=game.starter
      friendsOnly=game.visibility==="friends"
      if(listed && !await reserve(env.DB,id,user,game)) return reject(409)
    }
    const allowed=(body.op==="enter" || body.op==="join") && !!await available(env.DB,id,user.id)
    if(body.op==="enter" && !allowed) return reject(409)
    return env.ROOMS.getByName(id).fetch("https://room.internal/"+id,{
      method:"POST",body:JSON.stringify({op:body.op,secret:body.secret,player:user.id,listed,friendsOnly,allowed,hostSeat,starter,managed,consent:body.watch===true})
    })
  }
} satisfies ExportedHandler<Env>

export class SignalingRoom extends DurableObject<Env> {
  private authority:Authority

  constructor(ctx:DurableObjectState,env:Env) {
    super(ctx,env)
    this.authority=new Authority(ctx,env.DB)
    ctx.setWebSocketAutoResponse(new WebSocketRequestResponsePair("ping","pong"))
  }

  async fetch(request:Request) {
    if(request.method==="POST") {
      const command=await request.json<RoomCommand>()
      const id=new URL(request.url).pathname.slice(1)
      return this.ctx.blockConcurrencyWhile(()=>this.command(id,command))
    }
    return this.upgrade(request)
  }

  private async command(room:string,command:RoomCommand) {
    const {op,secret,player,listed,friendsOnly,allowed,n,step,hostSeat,consent,managed,starter}=command
    const current=await this.ctx.storage.get<Room>("room")
    if(op==="create" && !current) {
      const r:Room={host:token(),hostPlayer:player,invite:token(),expires:Date.now()+lifetime}
      if(managed) {r.managed={id:room,starter};r.hostSeat=hostSeat}
      if(listed) r.listing=room
      if(friendsOnly) r.friendsOnly=true
      if(listed && consent) {
        r.audience=friendsOnly?"friends":"public"
        r.hostSeat=hostSeat
      }
      await this.ctx.storage.put("room",r)
      await this.ctx.storage.setAlarm(r.expires)
      return json({room,secret:r.host,invite:r.invite,socket:true,listed,managed})
    }
    if(!current) return reject(403)
    if(op==="recover" || (op==="resume" && current.managed)) {
      const role=op==="recover"?reclaim(current,player):seatFor(current,secret,player)
      if(!role || !current.guest || !current.managed) return reject(403)
      if(op==="recover") {
        await this.ctx.storage.put("room",current)
        for(const ws of this.ctx.getWebSockets(role)) ws.close(4001,"Replaced")
      }
      return json({room,secret:current[role],socket:true,managed:true,host:role==="host"})
    }
    if(op==="record") {
      if(current.managed || seatFor(current,secret,player)!=="host") return reject(403)
      return append(this.env.DB,room,current,n,step)
    }
    if(op==="cancel") {
      if(seatFor(current,secret,player)!=="host") return reject(403)
      if(current.guest) return reject(409)
      await this.ctx.storage.delete("room")
      await this.ctx.storage.deleteAlarm()
      for(const ws of this.ctx.getWebSockets()) ws.close(4000,"Cancelled")
      if(current.listing) await unlist(this.env.DB,room)
      return json({ok:true})
    }
    if(current.friendsOnly && (op==="join" || op==="enter") && !allowed) return reject(403)
    if(op==="enter" && !this.peer("guest")) return reject(409)
    if(current.managed && (!managed || player===current.hostPlayer)) return reject(403)
    const listing=current.listing
    const key=admit(current,op,secret,player)
    if(!key) return reject(op==="enter"?409:403)
    if(op!=="resume") {
      if(!consent) delete current.audience
      // Public and invitation joins consume the same seat before external I/O.
      await this.ctx.storage.transaction(async tx=>{
        await tx.put("room",current)
        if(current.managed) await tx.setAlarm(Date.now()+1000)
      })
      if(listing) this.ctx.waitUntil(unlist(this.env.DB,listing))
    }
    return json({room,secret:key,socket:true,managed:!!current.managed})
  }

  private async upgrade(request:Request) {
    const current=await this.ctx.storage.get<Room>("room")
    if(!current || current.expires<=Date.now()) return reject(403)
    // Authenticate before upgrading. Never put the seat secret into a URL.
    const protocol=request.headers.get("Sec-WebSocket-Protocol")?.split(",").map(x=>x.trim())
    const key=protocol?.[1]
    if(protocol?.[0]!=="table" || !isToken(key)) return reject(403)
    const seat=seatFor(current,key,request.headers.get("X-Table-Player"))
    const session=request.headers.get("X-Table-Session")
    if(!seat || !session) return reject(403)
    for(const old of this.ctx.getWebSockets(seat)) old.close(4001,"Replaced")
    const pair=new WebSocketPair()
    this.ctx.acceptWebSocket(pair[1],[seat])
    const listing=seat==="host"?current.listing:undefined
    pair[1].serializeAttachment({seat,session,listing,expires:current.expires,managed:!!current.managed})
    if(listing) this.ctx.waitUntil(this.publish(pair[1],listing,current.expires))
    if(seat==="host") this.peer("host")?.send(JSON.stringify({type:"host-online"}))
    return new Response(null,{status:101,webSocket:pair[0],headers:{"Sec-WebSocket-Protocol":"table"}})
  }

  private peer(seat:Seat) {
    return this.ctx.getWebSockets(seat==="host"?"guest":"host").find(ws=>ws.readyState===WebSocket.OPEN)
  }

  private async publish(ws:WebSocket,room:string,expires:number) {
    const active=await presence(this.env.DB,room,expires).catch(()=>false)
    if(ws.readyState===WebSocket.OPEN)
      ws.send(JSON.stringify({type:active?"listed":"unlisted"}))
  }

  async webSocketClose(ws:WebSocket) {
    const listing=ws.deserializeAttachment()?.listing
    if(listing && !this.peer("guest")) await presence(this.env.DB,listing,Date.now())
  }

  async webSocketMessage(ws:WebSocket,raw:string|ArrayBuffer) {
    const meta=ws.deserializeAttachment() as {seat:Seat,session:string,expires:number,managed?:boolean,listing?:string,pulse?:number,window?:number,count?:number,inputWindow?:number,inputs?:number}
    if (ws.readyState!==WebSocket.OPEN) return
    if (Date.now()>=meta.expires) return ws.close(4000,"Expired")
    if(raw==="waiting" && meta.seat==="host") {
      ws.send("pong")
      if(!meta.listing || (meta.pulse && Date.now()-meta.pulse<15000)) return
      meta.pulse=Date.now()
      ws.serializeAttachment(meta)
      await this.publish(ws,meta.listing,meta.expires)
      return
    }
    if(meta.managed && typeof raw==="string" && raw.length<=4096) {
      let input
      try {input=JSON.parse(raw)} catch {return ws.close(1008,"Invalid message")}
      if(input?.type==="sync" || input?.type==="intent") {
        if(!meta.inputWindow || Date.now()-meta.inputWindow>=60000) {
          meta.inputWindow=Date.now()
          meta.inputs=0
        }
        meta.inputs=(meta.inputs ?? 0)+1
        if(meta.inputs>120) return ws.close(1008,"Too many inputs")
        ws.serializeAttachment(meta)
        return this.ctx.blockConcurrencyWhile(async()=>{
          const current=await this.ctx.storage.get<Room>("room")
          if(!current?.managed || !current.guest || ws.readyState!==WebSocket.OPEN) return
          await this.authority.advance(current,{ws,seat:meta.seat,input})
        })
      }
    }
    const message=parseSignal(meta.seat,raw)
    if (!message) return ws.close(1008,"Invalid signal")
    const peer=this.peer(meta.seat)
    if (!peer) return
    if (!meta.window || Date.now()-meta.window>=60000) {
      meta.window=Date.now()
      meta.count=0
    }
    meta.count=(meta.count ?? 0)+1
    if(meta.count>10) return ws.close(1008,"Too many attempts")
    ws.serializeAttachment(meta)
    // A session can be revoked while the socket is idle. Recheck both seats
    // before forwarding a new handshake or issuing TURN credentials.
    const other=peer.deserializeAttachment()?.session
    if(!meta.session || !other) return ws.close(4000,"Expired")
    const active=await this.env.DB.prepare("SELECT digest FROM sessions WHERE digest IN (?,?) AND expires>?")
      .bind(meta.session,other,Date.now()).all<{digest:string}>()
    if(!active.results.some(s=>s.digest===meta.session)) return ws.close(4000,"Expired")
    if(!active.results.some(s=>s.digest===other)) return peer.close(4000,"Expired")
    if(message.type==="answer") {
      if(peer.readyState===WebSocket.OPEN) peer.send(JSON.stringify(message))
      return
    }
    // Issue short-lived credentials only when both seats are present.
    const iceServers=await ice(this.env)
    if (ws.readyState===WebSocket.OPEN && peer.readyState===WebSocket.OPEN) {
      peer.send(JSON.stringify({...message,iceServers}))
    }
  }

  async alarm() {
    await this.ctx.blockConcurrencyWhile(async()=>{
      const room=await this.ctx.storage.get<Room>("room")
      if(room?.managed && room.guest && Date.now()<room.expires) {
        await this.authority.advance(room)
        return
      }
      for(const ws of this.ctx.getWebSockets()) ws.close(4000,"Expired")
      if(room?.listing) await unlist(this.env.DB,room.listing)
      await this.ctx.storage.deleteAll()
    })
  }
}
