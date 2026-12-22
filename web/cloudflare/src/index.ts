import { DurableObject } from "cloudflare:workers"
import { admit, isToken, parseSignal, token, type Room, type Seat } from "./protocol.ts"

const json=(body:unknown,status=200)=>Response.json(body,{status,headers:{"Cache-Control":"no-store"}})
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
    if (!url.pathname.startsWith("/signal")) return env.ASSETS.fetch(request)
    if (request.headers.get("Origin")!==url.origin) return reject(403)
    const ip=request.headers.get("CF-Connecting-IP") ?? "local"
    if (!(await env.ROOM_LIMIT.limit({key:ip})).success) return reject(429)
    if (request.method==="GET" && request.headers.get("Upgrade")?.toLowerCase()==="websocket") {
      const room=url.pathname.split("/")[2]
      if(!isToken(room) || url.pathname!=="/signal/"+room) return reject(400)
      return env.ROOMS.getByName(room).fetch(request)
    }
    if (url.pathname!=="/signal" || request.method!=="POST") return reject(405)
    if (request.headers.get("Content-Type")!=="application/json") return reject(415)
    const size=Number(request.headers.get("Content-Length"))
    if(!Number.isInteger(size) || size<1 || size>1024) return reject(413)
    const body=await request.json<{op?:string,room?:string,secret?:string}>().catch(()=>null)
    if(!body?.op || !["create","join","resume"].includes(body.op)) return reject(400)
    const id=body.op==="create"?token():body.room
    if(!isToken(id)) return reject(403)
    return env.ROOMS.getByName(id).fetch("https://room.internal/"+id,{
      method:"POST",body:JSON.stringify({op:body.op,secret:body.secret})
    })
  }
} satisfies ExportedHandler<Env>

export class SignalingRoom extends DurableObject<Env> {
  constructor(ctx:DurableObjectState,env:Env) {
    super(ctx,env)
    ctx.setWebSocketAutoResponse(new WebSocketRequestResponsePair("ping","pong"))
  }

  async fetch(request:Request) {
    if(request.method==="POST") {
      const {op,secret}=await request.json<{op:string,secret:string}>()
      // Parse the complete request before opening the storage read/write sequence.
      const current=await this.ctx.storage.get<Room>("room")
      const room=new URL(request.url).pathname.slice(1)
      if(op==="create" && !current) {
        const r:Room={host:token(),invite:token(),expires:Date.now()+lifetime}
        await this.ctx.storage.put("room",r)
        await this.ctx.storage.setAlarm(r.expires)
        return json({room,secret:r.host,invite:r.invite,socket:true})
      }
      if(!current) return reject(403)
      const key=admit(current,op,secret)
      if(!key) return reject(403)
      if(op==="join") await this.ctx.storage.put("room",current)
      return json({room,secret:key,socket:true})
    }
    const current=await this.ctx.storage.get<Room>("room")
    if(!current || current.expires<=Date.now()) return reject(403)
    // Authenticate before upgrading. Never put the seat secret into a URL.
    const protocol=request.headers.get("Sec-WebSocket-Protocol")?.split(",").map(x=>x.trim())
    const key=protocol?.[1]
    if(protocol?.[0]!=="table" || !isToken(key)) return reject(403)
    const seat=key===current.host?"host":key===current.guest?"guest":null
    if(!seat) return reject(403)
    for(const old of this.ctx.getWebSockets(seat)) old.close(4001,"Replaced")
    const pair=new WebSocketPair()
    this.ctx.acceptWebSocket(pair[1],[seat])
    pair[1].serializeAttachment({seat,expires:current.expires})
    if(seat==="host") this.peer("host")?.send(JSON.stringify({type:"host-online"}))
    return new Response(null,{status:101,webSocket:pair[0],headers:{"Sec-WebSocket-Protocol":"table"}})
  }

  private peer(seat:Seat) {
    return this.ctx.getWebSockets(seat==="host"?"guest":"host").find(ws=>ws.readyState===WebSocket.OPEN)
  }

  async webSocketMessage(ws:WebSocket,raw:string|ArrayBuffer) {
    const meta=ws.deserializeAttachment() as {seat:Seat,expires:number,window?:number,count?:number}
    if (ws.readyState!==WebSocket.OPEN) return
    if (Date.now()>=meta.expires) return ws.close(4000,"Expired")
    const message=parseSignal(meta.seat,raw)
    if (!message) return ws.close(1008,"Invalid signal")
    const peer=this.peer(meta.seat)
    if (!peer) return
    if (message.type==="answer") return peer.send(JSON.stringify(message))
    if (!meta.window || Date.now()-meta.window>=60000) {
      meta.window=Date.now()
      meta.count=0
    }
    meta.count=(meta.count ?? 0)+1
    if(meta.count>10) return ws.close(1008,"Too many attempts")
    ws.serializeAttachment(meta)
    // Issue short-lived credentials only when both seats are present.
    const iceServers=await ice(this.env)
    if (ws.readyState===WebSocket.OPEN && peer.readyState===WebSocket.OPEN) {
      peer.send(JSON.stringify({...message,iceServers}))
    }
  }

  async alarm() {
    for(const ws of this.ctx.getWebSockets()) ws.close(4000,"Expired")
    await this.ctx.storage.deleteAll()
  }
}
