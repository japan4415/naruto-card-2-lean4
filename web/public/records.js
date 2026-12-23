import {signal} from "./rtc.js"
import {caption,replay} from "./viewer.js"
import {publicStep,resultText} from "./snapshot.js"

const $=s=>document.querySelector(s)
let database, tail=Promise.resolve()

function localDB() {
  return database ??= new Promise((resolve,reject)=>{
    const req=indexedDB.open("table-practice",1)
    req.onupgradeneeded=()=>{
      const matches=req.result.createObjectStore("games",{keyPath:"room"})
      matches.createIndex("updated","updated")
      req.result.createObjectStore("steps",{keyPath:["room","n"]})
    }
    req.onsuccess=()=>resolve(req.result)
    req.onerror=()=>reject(req.error)
  })
}
const range=id=>IDBKeyRange.bound([id,0],[id,Number.MAX_SAFE_INTEGER])
async function localSave(room,n,step) {
  const db=await localDB()
  return new Promise((resolve,reject)=>{
    const tx=db.transaction(["games","steps"],"readwrite")
    const games=tx.objectStore("games"),steps=tx.objectStore("steps")
    games.put({room,latest:n,updated:Date.now(),result:resultText(step),local:true})
    steps.put({room,n,...step})
    if(n===0) {
      const all=games.index("updated").getAllKeys()
      all.onsuccess=()=>{
        for(const id of all.result.slice(0,-20)) {
          games.delete(id)
          steps.delete(range(id))
        }
      }
    }
    tx.oncomplete=resolve
    tx.onabort=()=>reject(tx.error)
  })
}

function localRead(db,room) {
  return new Promise((resolve,reject)=>{
    const name=room?"steps":"games"
    const req=db.transaction(name).objectStore(name).getAll(room?range(room):undefined)
    req.onsuccess=()=>resolve(req.result)
    req.onerror=()=>reject(req.error)
  })
}

export function record(room,session) {
  let next=0
  $("#saveStatus").textContent=""
  const failed=()=>{$("#saveStatus").textContent="ログの一部を保存できませんでした。"}
  return data=>{
    let step
    try {step=publicStep(data)} catch {failed();return}
    const n=next++
    tail=tail.then(async()=>{
      if(!session) return localSave(room,n,step)
      const body={op:"record",room,secret:session.secret,n,step}
      try {await signal(body,AbortSignal.timeout(8000))}
      catch {
        await new Promise(resolve=>setTimeout(resolve,800))
        await signal(body,AbortSignal.timeout(8000))
      }
    }).catch(failed)
  }
}

async function read(game,abort) {
  if(game.local) return localRead(await localDB(),game.room)
  const steps=[]
  let after=-1
  while(after<game.latest) {
    const page=await signal({op:"history",room:game.room,n:after},abort)
    if(!page.length || page.at(-1).n<=after) throw Error("missing")
    steps.push(...page)
    after=page.at(-1).n
  }
  return steps
}

export function archives() {
  const panel=$("#archives"),list=$("#records"),notice=$("#archiveStatus")
  let current
  function clear() {
    current?.abort()
    current=null
    panel.open=false
    list.replaceChildren()
    notice.textContent=""
  }
  function item(game,abort) {
    const details=document.createElement("details"),title=document.createElement("summary")
    const date=new Date(game.updated).toLocaleString("ja-JP",{month:"numeric",day:"numeric",hour:"2-digit",minute:"2-digit"})
    title.textContent=date+"　"+(game.local?"練習":"対 "+game.name)+"　"+(game.result || "途中まで")
    details.append(title)
    let loading=false
    details.ontoggle=async()=>{
      if(!details.open || loading || abort.aborted) return
      loading=true
      const log=document.createElement("ol")
      log.textContent="読み込み中…"
      details.replaceChildren(title,log)
      try {
        const steps=await read(game,abort)
        if(abort.aborted) return
        const play=document.createElement("button")
        play.className="primary"
        play.textContent="リプレイを見る"
        play.onclick=()=>replay(title.textContent,steps)
        details.insertBefore(play,log)
        log.replaceChildren(...steps.map((s,i)=>{
          const li=document.createElement("li")
          li.textContent=(s.n!==(steps[i-1]?.n ?? -1)+1?"一部未保存　":"")+caption(s)
          return li
        }))
      } catch {
        loading=false
        log.textContent="ログを取得できません。開き直してください。"
      }
    }
    return details
  }
  panel.ontoggle=async()=>{
    if(!panel.open) return clear()
    current?.abort()
    current=new AbortController()
    const abort=current.signal
    notice.textContent="対戦ログを読み込み中…"
    await tail
    if(abort.aborted) return
    const online=!$("#signedIn").hidden
    const parts=await Promise.allSettled([localDB().then(db=>localRead(db)),online?signal({op:"history"},abort):[]])
    if(abort.aborted) return
    const games=parts.flatMap(p=>p.value || []).sort((a,b)=>b.updated-a.updated)
    list.replaceChildren(...games.map(g=>item(g,abort)))
    notice.textContent=parts.some(p=>p.status==="rejected")?"一部のログを取得できませんでした。":
      games.length?"練習はこの端末の直近20件。通信対戦はログイン後に過去30日間の直近30件を表示します。":"保存した対戦はありません。"
  }
  $("#lobby").addEventListener("close",clear)
  return visible=>{clear();panel.hidden=!visible}
}
