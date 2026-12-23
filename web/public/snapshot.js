// Shared by the browser and Worker. Rebuild a public board from an allowlist.
// Never serialize a private frame, input, hand, hint, choice or setup.
const number=n=>Number.isSafeInteger(n) && n>=0 && n<100000 ? n : null
const seat=n=>n===0 || n===1?n:null
const key=k=>typeof k==="string" && /^x?(L|F[0-9]{1,2}|S[0-4])$/.test(k)?k:null
function face(c) {
  if(!key(c.key) || typeof c.number!=="string" || !/^[A-Z]{1,4}-[0-9]{1,4}$/.test(c.number)) throw Error("card")
  return {key:c.key,number:c.number,kind:c.kind==="ex"?"ex":c.kind==="leader"?"leader":"normal",
    color:c.color==="red"?"red":"blue",rest:c.rest===true,position:number(c.position),
    pow:number(c.pow),hp:number(c.hp),dmg:number(c.dmg),mainCost:number(c.mainCost),
    support:c.support?{cost:number(c.support.cost)}:null}
}
function side(s,expected) {
  if(s.seat!==expected || s.chakra.length!==5 || s.support.length!==5 || s.field.length>30) throw Error("side")
  return {seat:s.seat,life:number(s.life),leader:face(s.leader),deck:number(s.deck),
    count:number(s.count),trash:number(s.trash),exile:number(s.exile),summonRest:s.summonRest===true,
    chakra:s.chakra.map(c=>c===true),field:s.field.map(face),
    support:s.support.map(c=>!c?null:c.up===true?{up:true,face:face(c.face)}:{up:false})}
}

export const actions={deal:"初手の確認",start:"対戦開始",summon:"登場",set:"セット",main:"起動",
  attack:"攻撃",support:"発動",pass:"パス",recharge:"チャクラ回復",end:"手番終了",
  ex:"EX登場",choice:"効果の選択",auto:"自動処理",timeout:"時間切れ",surrender:"サレンダー",stop:"裁定待ち"}

export function publicStep({view:v,action,by,winner}) {
  if(!Object.hasOwn(actions,action) || typeof action!=="string" || !Number.isSafeInteger(v.seq) ||
     !["main","refresh","draw","end","choice","window","declare","combat","resolve","won"].includes(v.phase))
    throw Error("step")
  return {action,by:seat(by),winner:seat(winner),view:{
    seq:number(v.seq),turn:number(v.turn),actor:seat(v.actor),player:seat(v.player),phase:v.phase,
    self:side(v.self,0),other:side(v.other,1),
    attack:Array.isArray(v.attack) && v.attack.length===2 && v.attack.every(key)?v.attack.map(key):null}}
}

export function resultText(step) {
  const reason=["timeout","surrender"].includes(step.action)?actions[step.action]+"　":""
  if(step.winner!=null) return reason+(step.winner===0?"紅":"青")+"の勝利"
  if(step.action==="timeout") return reason+"引き分け"
  if(step.action==="stop") return actions.stop
  return ""
}
