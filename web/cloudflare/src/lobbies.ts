import type { Settings } from "./protocol.ts"

// The room stays private until the host's WebSocket is ready. Each account can
// have one live listing. Hold a new reservation briefly while its socket opens.
export async function reserve(db:D1Database,room:string,user:{id:string,digest:string},game:Settings) {
  const now=Date.now()
  const result=await db.prepare(`INSERT INTO lobbies(room,player,session_digest,mode,host_seat,starter,visibility,created,live_until)
    VALUES(?,?,?,?,?,?,?,?,0) ON CONFLICT(player) DO UPDATE SET
    room=excluded.room, session_digest=excluded.session_digest, mode=excluded.mode, visibility=excluded.visibility,
    host_seat=excluded.host_seat, starter=excluded.starter, created=excluded.created, live_until=0
    WHERE lobbies.live_until<=? AND (lobbies.live_until>0 OR lobbies.created<=?)`)
    .bind(room,user.id,user.digest,game.mode,game.hostSeat,game.starter,game.visibility ?? "public",now,now,now-15000).run()
  return result.meta.changes===1
}

export const friendAccess=(host:string)=>`EXISTS(SELECT 1 FROM friendships f WHERE f.accepted=1
    AND ((f.sender=${host} AND f.recipient=?) OR (f.recipient=${host} AND f.sender=?)))`

const live=`FROM lobbies l JOIN sessions s ON s.digest=l.session_digest JOIN players p ON p.id=l.player
  WHERE l.live_until>? AND s.expires>? AND l.player<>?
  AND (l.visibility='public' OR ${friendAccess("l.player")})`

export async function listings(db:D1Database,player:string) {
  const now=Date.now()
  const rows=await db.prepare(`SELECT l.room, l.visibility, p.name, l.mode, l.host_seat AS hostSeat, l.starter
    ${live} ORDER BY l.created LIMIT 60`).bind(now,now,player,player,player).all()
  return rows.results
}

export async function available(db:D1Database,room:string,player:string) {
  const now=Date.now()
  return db.prepare(`SELECT 1 ${live} AND l.room=?`).bind(now,now,player,player,player,room).first()
}

export async function presence(db:D1Database,room:string,expires:number) {
  const liveUntil=Math.min(Date.now()+95000,expires)
  const result=await db.prepare("UPDATE lobbies SET live_until=? WHERE room=?").bind(liveUntil,room).run()
  return result.meta.changes===1
}

export function unlist(db:D1Database,room:string) {
  return db.prepare("DELETE FROM lobbies WHERE room=?").bind(room).run()
}
