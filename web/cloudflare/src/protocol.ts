export type Seat="host"|"guest"

export const token=()=>crypto.randomUUID().replaceAll("-","")
export const isToken=(s:unknown):s is string=>typeof s==="string" && /^[a-f0-9]{32}$/.test(s)

export function parseSignal(seat:Seat, raw:unknown) {
  if(typeof raw!=="string" || raw.length>32768) return null
  let m
  try { m=JSON.parse(raw) } catch { return null }
  if (!m || typeof m.id!=="string" || !/^[a-f0-9-]{36}$/.test(m.id)) return null
  if (seat==="guest" && m.type==="ready") return {type:"ready",id:m.id}
  if (m.type!==(seat==="host"?"offer":"answer") || typeof m.sdp!=="string") return null
  return {type:m.type as "offer"|"answer",id:m.id,sdp:m.sdp as string}
}

export type Settings={mode:"deal"|"scene",hostSeat:0|1,starter:0|1}

export function settings(value:unknown):Settings|null {
  if(!value || typeof value!=="object") return null
  const {mode,hostSeat,starter}=value as Partial<Settings>
  if(mode!=="deal" && mode!=="scene" || hostSeat!==0 && hostSeat!==1 || starter!==0 && starter!==1) return null
  return {mode,hostSeat,starter:mode==="scene"?0:starter}
}

export interface Room {
  host:string
  hostPlayer:string
  listing?:string
  invite?:string
  guest?:string
  guestPlayer?:string
  expires:number
}

export function seatFor(room:Room,key:string,player:string|null):Seat|null {
  if(!player || !room.hostPlayer || room.expires<=Date.now()) return null
  if(key===room.host && player===room.hostPlayer) return "host"
  if(key===room.guest && player===room.guestPlayer) return "guest"
  return null
}

export function admit(room:Room, op:string, secret:unknown, player:string) {
  if (!player || !room.hostPlayer || room.expires<=Date.now()) return null
  const invited=op==="join" && isToken(secret) && room.invite===secret
  const matched=op==="enter" && room.listing && player!==room.hostPlayer
  if(room.invite && !room.guest && (invited || matched)) {
    delete room.invite
    delete room.listing
    room.guest=token()
    room.guestPlayer=player
    return room.guest
  }
  return op==="resume" && isToken(secret) && seatFor(room,secret,player)==="guest" ? secret : null
}
