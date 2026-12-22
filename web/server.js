import {imageSources} from "./public/card-images.js"
import {createServer} from "node:http"
import {randomBytes} from "node:crypto"
import {readFile} from "node:fs/promises"
import {resolve,relative,isAbsolute,sep,extname} from "node:path"
import {fileURLToPath} from "node:url"

const root = fileURLToPath(new URL("./public/",import.meta.url))
const token = () => randomBytes(24).toString("base64url")
const imagePolicy = "img-src " + imageSources()
const mime = {".svg":"image/svg+xml",".wasm":"application/wasm",".js":"text/javascript",".css":"text/css",
  ".html":"text/html; charset=utf-8",".json":"application/json"}

// Check only the requested path inside public, even in a hidden build directory.
export function assetPath(base, path) {
  const file=resolve(base,path==="/" ? "index.html" : "."+path)
  const name=relative(base,file)
  if(!name || isAbsolute(name) || name.split(sep).some(part=>part.startsWith("."))) return null
  return file
}

// In-memory rendezvous only. Match data travels on the ordered RTCDataChannel.
export function server(iceServers=[],iceTransportPolicy="all") {
  const rooms = new Map()
  function signal(body,reply) {
    const {op,room,secret,message} = body
    const now=Date.now()
    for (const [id,r] of rooms) if(now-r.last > 30*60_000) rooms.delete(id)
    if (op==="list") {
      const open=[]
      for(const [room,r] of rooms) if(r.listing && r.invite && now-r.last<30000)
        open.push({room,name:"この端末のプレイヤー",...r.listing})
      return reply(200,open)
    }
    if (op==="create") {
      if (rooms.size>=128) return reply(503)
      const id=token(), host=token(), invite=token()
      let listing
      if(body.listing!==undefined) {
        const {mode,hostSeat,starter}=body.listing ?? {}
        if(!["deal","scene"].includes(mode) || ![0,1].includes(hostSeat) || ![0,1].includes(starter)) return reply(400)
        listing={mode,hostSeat,starter:mode==="scene"?0:starter}
      }
      rooms.set(id,{host,invite,listing,last:now,queue:[[],[]],wait:[]})
      return reply(200,{room:id,secret:host,invite,listed:!!listing,iceServers,iceTransportPolicy})
    }
    const r=rooms.get(room)
    if (!r) return reply(op==="enter"?409:403)
    if(op==="cancel" && secret===r.host) {
      if(r.guest) return reply(409)
      rooms.delete(room)
      r.wait[0]?.(null)
      return reply(200,{ok:true})
    }
    if (op==="join" || op==="enter") {
      if(op==="enter" && (!r.listing || !r.invite || now-r.last>=30000)) return reply(409)
      if(op==="join" && (!r.invite || r.invite!==secret)) return reply(403)
      r.invite=null
      r.guest=token()
      r.last=now
      return reply(200,{room,secret:r.guest,iceServers,iceTransportPolicy})
    }
    if(typeof secret!=="string") return reply(403)
    const side=r.host===secret?0:r.guest===secret?1:-1
    if(side<0) return reply(403)
    r.last=now
    if(op==="resume") return reply(200,{room,secret,iceServers,iceTransportPolicy})
    if(op==="listen") {
      if(r.queue[side].length) return reply(200,r.queue[side].shift())
      r.wait[side]?.(null)
      const done = value=>{
        clearTimeout(timer)
        r.wait[side]=null
        reply(200,value)
      }
      const timer=setTimeout(()=>done(null),10000)
      r.wait[side]=done
      return
    }
    if(op!=="send" || !(side ? ["ready","answer"] : ["offer"]).includes(message?.type) ||
       typeof message.id!=="string" || message.id.length>64 ||
       (message.type!=="ready" && typeof message.sdp!=="string")) return reply(400)
    const next=1-side
    const item={type:message.type,id:message.id,sdp:message.sdp}
    if(r.wait[next]) r.wait[next](item)
    else {
      if (r.queue[next].length>=4) r.queue[next].shift()
      r.queue[next].push(item)
    }
    reply(200,{ok:true})
  }

  return createServer(async(req,res)=>{
    res.setHeader("X-Content-Type-Options","nosniff")
    res.setHeader("Referrer-Policy","no-referrer")
    res.setHeader("Cache-Control","no-store")
    res.setHeader("Content-Security-Policy",imagePolicy)
    const reply = (code,value=null)=>{
      res.writeHead(code,{"Content-Type":"application/json"})
      res.end(JSON.stringify(value))
    }
    try {
      // The standalone Node harness has no D1. Only two tabs on this machine
      // may exercise its test signaling path, even if HOST is a LAN address.
      if(req.url==="/signal" || req.url==="/auth/session") {
        if(!["127.0.0.1","::1","::ffff:127.0.0.1"].includes(req.socket.remoteAddress) ||
           !/^(localhost|127\.0\.0\.1|\[::1\])(:\d+)?$/.test(req.headers.host) ||
           (req.headers.origin && req.headers.origin!=="http://"+req.headers.host)) return reply(403)
        if(req.url==="/auth/session" && req.method==="POST") return reply(200,{local:true})
      }
      if(req.url==="/signal" && req.method==="POST") {
        if(req.headers["content-type"]!=="application/json" ||
           ![undefined,"same-origin"].includes(req.headers["sec-fetch-site"])) return reply(403)
        const chunks=[]
        let bytes=0
        for await(const chunk of req) {
          bytes+=chunk.length
          if(bytes>32768) return reply(413)
          chunks.push(chunk)
        }
        return signal(JSON.parse(Buffer.concat(chunks).toString()),reply)
      }
      if(req.method!=="GET" && req.method!=="HEAD") return reply(405)
      const path=decodeURIComponent(req.url.split("?")[0])
      const file=assetPath(root,path)
      if(!file) return reply(404)
      const data=await readFile(file)
      res.writeHead(200,{"Content-Type":mime[extname(file)]||"application/octet-stream"})
      res.end(data)
    } catch(error) { reply(error.code==="ENOENT"?404:400) }
  })
}

if (process.argv[1]===fileURLToPath(import.meta.url)) {
  const host=process.env.HOST||"127.0.0.1"
  const port=Number(process.env.PORT||4173)
  server(JSON.parse(process.env.ICE_SERVERS||"[]"),process.env.ICE_POLICY||"all")
    .listen(port,host,()=>console.log("対戦卓 http://"+host+":"+port))
}
