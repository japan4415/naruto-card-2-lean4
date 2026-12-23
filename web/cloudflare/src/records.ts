import {friendAccess} from "./lobbies.ts"
import {json} from "./auth.ts"
import {publicStep,resultText} from "../../public/snapshot.js"
import type {Room} from "./protocol.ts"

const cutoff=()=>Date.now()-30*86400000

export async function append(db:D1Database,id:string,room:Room,n:number,raw:unknown) {
  if(!room.guestPlayer || !Number.isSafeInteger(n) || n<0 || n>=4096) return json(null,400)
  let step
  try {step=publicStep(raw as Parameters<typeof publicStep>[0])} catch {return json(null,400)}
  await appendSteps(db,id,room,[{n,step}])
  return json({ok:true})
}

export async function appendSteps(db:D1Database,id:string,room:Room,steps:{n:number,step:unknown}[]) {
  const latest=steps.at(-1)!
  const result=resultText(latest.step)
  await db.batch([
    db.prepare(`INSERT INTO matches(room,host,guest,updated,latest,result,audience,host_seat,expires,started) VALUES(?,?,?,?,?,?,?,?,?,?)
      ON CONFLICT(room) DO UPDATE SET updated=excluded.updated,latest=excluded.latest,result=excluded.result
      WHERE matches.latest<excluded.latest AND matches.result=''`)
      .bind(id,room.hostPlayer,room.guestPlayer,Date.now(),latest.n,result,room.audience ?? "none",
        room.hostSeat ?? 0,room.managed?room.expires:0,room.managed?.started ?? null),
    ...steps.map(({n,step})=>db.prepare(`INSERT OR IGNORE INTO steps(room,n,body) SELECT room,?,? FROM matches WHERE room=? AND latest>=?`)
      .bind(n,JSON.stringify(step),id,n))
  ])
}

export async function active(db:D1Database,me:string) {
  // No seat keys, private views, or internal player identifiers in the lobby.
  const now=Date.now()
  const rows=await db.prepare(`SELECT m.room,p.name,m.updated,m.expires,
    MAX(0,?-m.started) AS elapsedMs,
    CASE WHEN m.host=? THEN m.host_seat ELSE 1-m.host_seat END AS seat
    FROM matches m JOIN players p ON p.id=CASE WHEN m.host=? THEN m.guest ELSE m.host END
    WHERE (m.host=? OR m.guest=?) AND m.expires>? AND m.result=''
    ORDER BY m.updated DESC LIMIT 30`).bind(now,me,me,me,me,now).all()
  return rows.results
}

export async function history(db:D1Database,me:string,room?:string,after=-1) {
  if(room===undefined) {
    const before=cutoff()
    const [,rows]=await db.batch([
      db.prepare("DELETE FROM matches WHERE room IN (SELECT room FROM matches WHERE updated<? LIMIT 5)").bind(before),
      db.prepare(`SELECT m.room,m.updated,m.latest,m.result,p.name FROM matches m
        JOIN players p ON p.id=CASE WHEN m.host=? THEN m.guest ELSE m.host END
        WHERE (m.host=? OR m.guest=?) AND m.updated>=? ORDER BY m.updated DESC LIMIT 30`).bind(me,me,me,before)
    ])
    return json(rows.results)
  }
  if(!Number.isSafeInteger(after)) return json(null,400)
  const rows=await db.prepare(`SELECT s.n,s.body FROM matches m JOIN steps s ON s.room=m.room
    WHERE m.room=? AND (m.host=? OR m.guest=?) AND m.updated>=? AND s.n>? ORDER BY s.n LIMIT 40`)
    .bind(room,me,me,cutoff(),after).all<{n:number,body:string}>()
  return json(rows.results.map(r=>({n:r.n,...JSON.parse(r.body)})))
}

export async function watch(db:D1Database,me:string,room?:string) {
  const now=Date.now()
  const scope=`FROM matches m JOIN players h ON h.id=m.host JOIN players g ON g.id=m.guest
    JOIN steps s ON s.room=m.room AND s.n=m.latest
    WHERE m.host<>? AND m.guest<>? AND m.updated>?
    AND (m.audience='public' OR (m.audience='friends' AND ${friendAccess("m.host")}))`
  const fields="m.room,h.name AS host,g.name AS guest,m.audience,m.host_seat AS seat"
  const params=[me,me,now-200000,me,me]
  if(room===undefined) {
    const rows=await db.prepare(`SELECT ${fields} ${scope} AND m.result='' ORDER BY m.updated DESC LIMIT 40`)
      .bind(...params).all()
    return json(rows.results)
  }
  // Re-evaluate friendship and participant exclusions on every poll.
  const row=await db.prepare(`SELECT ${fields},s.body,s.n ${scope} AND m.room=? AND (m.result='' OR m.updated>?)`)
    .bind(...params,room,now-20000).first<{body:string,n:number}>()
  if(!row) return json(null)
  const {body,...info}=row
  return json({...info,step:JSON.parse(body)})
}
