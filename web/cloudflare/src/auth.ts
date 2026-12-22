import {
  generateRegistrationOptions, generateAuthenticationOptions,
  verifyRegistrationResponse, verifyAuthenticationResponse,
  type RegistrationResponseJSON, type AuthenticationResponseJSON
} from "@simplewebauthn/server"
import { isoBase64URL as b64 } from "@simplewebauthn/server/helpers"

export const production="https://kagefusha.discord.jp"
const sessionCookie="__Host-kagefusha"
const challengeCookie="__Host-ceremony"
const challengeSeconds=300, sessionSeconds=30*86400
const algorithms=[-7,-257] // ES256 and RS256
type Action="login"|"register"|"add"
type Challenge={action:Action,challenge:string,player:string,name:string,session_digest:string|null}
type Account={id:string,name:string,created:number,digest:string}
type Key={id:string,player:string,public_key:string,counter:number}

export function json(body:unknown,status=200) {
  return Response.json(body,{status,headers:{"Cache-Control":"no-store"}})
}
const reject=(status=400)=>json(null,status)
const random=()=>b64.fromBuffer(crypto.getRandomValues(new Uint8Array(32)))
const hash=async(value:string)=>b64.fromBuffer(new Uint8Array(
  await crypto.subtle.digest("SHA-256",new TextEncoder().encode(value))))
function cookie(res:Response,name:string,value:string,seconds:number) {
  res.headers.append("Set-Cookie",name+"="+value+"; Path=/; HttpOnly; Secure; SameSite=Lax; Max-Age="+seconds)
  return res
}
async function digest(request:Request,name:string) {
  const part=request.headers.get("Cookie")?.split(";").map(x=>x.trim()).find(x=>x.startsWith(name+"="))
  const value=part?.slice(name.length+1)
  return value && /^[A-Za-z0-9_-]{43}$/.test(value) ? hash(value) : null
}

export async function account(db:D1Database,request:Request) {
  const id=await digest(request,sessionCookie)
  if(!id) return null
  return db.prepare(`SELECT p.id, p.name, s.created, s.digest FROM sessions s
    JOIN players p ON p.id=s.player WHERE s.digest=? AND s.expires>?`).bind(id,Date.now()).first<Account>()
}

async function begin(db:D1Database,request:Request,rpID:string,action:Action,input:unknown) {
  const now=Date.now()
  let player=null, name=null, session=null, options
  if(action==="login") {
    options=await generateAuthenticationOptions({rpID,userVerification:"required",timeout:120000})
  } else if(action==="register" || action==="add") {
    let excludeCredentials:{id:string}[]=[]
    if(action==="add") {
      const user=await account(db,request)
      if(!user) return reject(401)
      if(now-user.created>challengeSeconds*1000) return reject(403)
      player=user.id
      name=user.name
      session=user.digest
      excludeCredentials=(await db.prepare("SELECT id FROM passkeys WHERE player=?").bind(player).all<{id:string}>()).results
    } else {
      if(typeof input!=="string") return reject()
      name=input.trim().normalize("NFC")
      if(!name || name.length>24 || /[\p{Cc}\p{Bidi_Control}]/u.test(name)) return reject()
      player=random()
    }
    options=await generateRegistrationOptions({
      rpID,rpName:"Kagefusha 対戦卓",userName:name,userDisplayName:name,userID:b64.toBuffer(player),
      supportedAlgorithmIDs:algorithms,timeout:120000,excludeCredentials,
      authenticatorSelection:{residentKey:"required",userVerification:"required"}
    })
  } else return reject()

  const nonce=random()
  await db.batch([
    db.prepare("DELETE FROM challenges WHERE expires<=?").bind(now),
    db.prepare("DELETE FROM sessions WHERE expires<=?").bind(now),
    db.prepare(`INSERT INTO challenges(digest,action,challenge,player,name,session_digest,expires)
      VALUES(?,?,?,?,?,?,?)`).bind(await hash(nonce),action,options.challenge,player,name,session,now+challengeSeconds*1000)
  ])
  return cookie(json(options),challengeCookie,nonce,challengeSeconds)
}

async function finish(db:D1Database,request:Request,origin:string,credential:RegistrationResponseJSON|AuthenticationResponseJSON) {
  const nonce=await digest(request,challengeCookie)
  if(!nonce || typeof credential?.id!=="string" || credential.id.length>2048) return reject()
  // One atomic consume, including on verification failure or concurrent submissions.
  const intent=await db.prepare("DELETE FROM challenges WHERE digest=? AND expires>? RETURNING *")
    .bind(nonce,Date.now()).first<Challenge>()
  if(!intent) return reject()
  const expected={expectedOrigin:origin,expectedRPID:new URL(origin).hostname,
    expectedChallenge:intent.challenge,requireUserVerification:true}
  if(intent.action==="login") {
    const response=credential as AuthenticationResponseJSON
    const key=await db.prepare("SELECT * FROM passkeys WHERE id=?").bind(response.id).first<Key>()
    if(!key || response.response?.userHandle!==key.player) return reject(401)
    const result=await verifyAuthenticationResponse({...expected,response,
      credential:{id:key.id,publicKey:b64.toBuffer(key.public_key),counter:key.counter}
    }).catch(()=>null)
    if(!result?.verified) return reject(401)
    const update=await db.prepare("UPDATE passkeys SET counter=? WHERE id=? AND counter=?")
      .bind(result.authenticationInfo.newCounter,key.id,key.counter).run()
    if(!update.meta.changes) return reject(401)
    const now=Date.now(), token=random()
    const previous=await digest(request,sessionCookie)
    await db.batch([
      db.prepare("DELETE FROM sessions WHERE digest=?").bind(previous),
      db.prepare("INSERT INTO sessions(digest,player,created,expires) VALUES(?,?,?,?)")
        .bind(await hash(token),key.player,now,now+sessionSeconds*1000)
    ])
    return cookie(json({ok:true}),sessionCookie,token,sessionSeconds)
  }

  const result=await verifyRegistrationResponse({...expected,response:credential as RegistrationResponseJSON,
    supportedAlgorithmIDs:algorithms}).catch(()=>null)
  if(!result?.verified || result.registrationInfo.credential.id!==credential.id) return reject()
  const {id,publicKey,counter}=result.registrationInfo.credential
  const key=b64.fromBuffer(publicKey)
  try {
    if(intent.action==="add") {
      const current=await digest(request,sessionCookie)
      if(!current || current!==intent.session_digest) return reject(401)
      const added=await db.prepare(`INSERT INTO passkeys(id,player,public_key,counter)
        SELECT ?,player,?,? FROM sessions WHERE digest=? AND player=? AND expires>? AND created>=?`)
        .bind(id,key,counter,current,intent.player,Date.now(),Date.now()-challengeSeconds*1000).run()
      if(!added.meta.changes) return reject(401)
    } else {
      await db.batch([
        db.prepare("INSERT INTO players(id,name,created) VALUES(?,?,?)").bind(intent.player,intent.name,Date.now()),
        db.prepare("INSERT INTO passkeys(id,player,public_key,counter) VALUES(?,?,?,?)").bind(id,intent.player,key,counter)
      ])
    }
  } catch(error) {
    if(String(error).includes("UNIQUE constraint failed")) return reject(409)
    throw error
  }
  // Registration alone is not a login. Require a signed assertion for every session.
  return json({ok:true})
}

export async function auth(request:Request,db:D1Database,url:URL) {
  if(request.method!=="POST") return reject(405)
  if(request.headers.get("Content-Type")!=="application/json") return reject(415)
  const length=Number(request.headers.get("Content-Length"))
  if(!Number.isInteger(length) || length<2 || length>32768) return reject(413)
  const input=await request.json<{action:Action,name?:string,credential:RegistrationResponseJSON|AuthenticationResponseJSON}>().catch(()=>null)
  if(!input || typeof input!=="object") return reject()
  switch(url.pathname) {
    case "/auth/session": {
      const user=await account(db,request)
      if(!user) return json(null)
      const count=await db.prepare("SELECT count(*) AS n FROM passkeys WHERE player=?").bind(user.id).first<number>("n")
      return json({name:user.name,count})
    }
    case "/auth/logout": {
      const id=await digest(request,sessionCookie)
      if(id) await db.prepare("DELETE FROM sessions WHERE digest=?").bind(id).run()
      return cookie(cookie(json({ok:true}),sessionCookie,"",0),challengeCookie,"",0)
    }
    case "/auth/start": return begin(db,request,url.hostname,input.action,input.name)
    case "/auth/finish": return cookie(await finish(db,request,url.origin,input.credential),challengeCookie,"",0)
    default: return reject(404)
  }
}
