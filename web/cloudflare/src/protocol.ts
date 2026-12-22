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

export interface Room {
  host:string
  invite?:string
  guest?:string
  expires:number
}

export function admit(room:Room, op:string, secret:unknown) {
  if (!isToken(secret) || room.expires<=Date.now()) return null
  if(op==="join" && room.invite===secret) {
    delete room.invite
    room.guest=token()
    return room.guest
  }
  return op==="resume" && room.guest===secret ? room.guest : null
}
