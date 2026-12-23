import {json} from "./auth.ts"
import {publicStep,resultText} from "../../public/snapshot.js"
import type {Room} from "./protocol.ts"

const cutoff=()=>Date.now()-30*86400000

export async function append(db:D1Database,id:string,room:Room,n:number,raw:unknown) {
  if(!room.guestPlayer || !Number.isSafeInteger(n) || n<0 || n>=4096) return json(null,400)
  let step
  try {step=publicStep(raw as Parameters<typeof publicStep>[0])} catch {return json(null,400)}
  const result=resultText(step)
  await db.batch([
    db.prepare(`INSERT INTO matches(room,host,guest,updated,latest,result) VALUES(?,?,?,?,?,?)
      ON CONFLICT(room) DO UPDATE SET updated=excluded.updated,latest=excluded.latest,result=excluded.result
      WHERE matches.latest<excluded.latest AND matches.result=''`)
      .bind(id,room.hostPlayer,room.guestPlayer,Date.now(),n,result),
    db.prepare(`INSERT OR IGNORE INTO steps(room,n,body) SELECT room,?,? FROM matches WHERE room=? AND latest>=?`)
      .bind(n,JSON.stringify(step),id,n)
  ])
  return json({ok:true})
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
