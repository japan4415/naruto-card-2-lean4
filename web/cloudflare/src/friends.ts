import {json} from "./auth.ts"
import {token} from "./protocol.ts"

export async function friends(db:D1Database,me:string,body:{action?:unknown,code?:unknown}) {
  const {action,code}=body
  if(action==="list") {
    const [,own,others]=await db.batch<Record<string,unknown>>([
      db.prepare("INSERT INTO friend_codes VALUES(?,?) ON CONFLICT(player) DO NOTHING").bind(me,token().slice(0,12)),
      db.prepare("SELECT code FROM friend_codes WHERE player=?").bind(me),
      db.prepare(`SELECT p.name,c.code,CASE WHEN f.accepted THEN 'friend'
        WHEN f.recipient=? THEN 'incoming' ELSE 'outgoing' END AS state
        FROM friendships f JOIN players p ON p.id=CASE WHEN f.sender=? THEN f.recipient ELSE f.sender END
        JOIN friend_codes c ON c.player=p.id
        WHERE f.sender=? OR f.recipient=? ORDER BY f.accepted, p.name`).bind(me,me,me,me)
    ])
    return json({code:own.results[0].code,people:others.results})
  }
  if(typeof code!=="string" || !/^[a-f0-9]{12}$/.test(code)) return json(null,400)
  let query
  if(action==="request") {
    query=db.prepare(`INSERT INTO friendships(sender,recipient)
      SELECT ?,player FROM friend_codes WHERE code=? AND player<>?
      AND EXISTS(SELECT 1 FROM friend_codes WHERE player=?) ON CONFLICT DO NOTHING`).bind(me,code,me,me)
  } else if(action==="accept") {
    query=db.prepare(`UPDATE friendships SET accepted=1 WHERE recipient=? AND accepted=0
      AND sender=(SELECT player FROM friend_codes WHERE code=?)`).bind(me,code)
  } else if(action==="remove" || action==="cancel" || action==="decline") {
    // A stale cancel must not remove a friendship accepted in another tab.
    query=db.prepare(`DELETE FROM friendships WHERE accepted=? AND
      ((? AND sender=? AND recipient=(SELECT player FROM friend_codes WHERE code=?))
      OR (? AND recipient=? AND sender=(SELECT player FROM friend_codes WHERE code=?)))`)
      .bind(action==="remove",action!=="decline",me,code,action!=="cancel",me,code)
  } else return json(null,400)
  return json({changed:(await query.run()).meta.changes===1})
}
