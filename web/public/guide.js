// Aids for choosing visible positions. Only the Worker can accept an action.
export function targets(v, c, kind) {
  if (v.player!==v.self.seat) return []
  const own=v.self.field, other=v.other.field
  const keys=xs=>xs.map(card=>card.key)
  if (v.choice?.kind==="block") return ["L","xL",...keys(own),...keys(other)]
  if (["top","exile"].includes(v.choice?.kind)) return keys(v.self.hand)
  if (!c || v.choice) return []
  if (kind==="support") return v.hints.support?.[c.key]?.targets || []
  if (kind==="attack" && v.hints.attack?.[c.key]==="") return ["xL",...keys(other.filter(x=>x.rest))]
  if (kind==="main" && c.mainCost) return keys(own)
  if (kind==="ex") return keys(own.filter(x=>!c.minimum || x.pow==null || x.pow>=c.minimum))
  return []
}

export function placement(v,c) {
  const canPlace=v.phase==="main" && v.player===v.self.seat && c?.key.startsWith("H")
  return {
    field:!!canPlace && (c.kind==="ex" || !v.self.summonRest),
    slots:!!canPlace && !!c.support && v.self.support.includes(null)
  }
}

// Show possible starting points, never authority to commit an action.
export function actionHints(v) {
  const hints=new Map()
  if(v.player!==v.self.seat || v.choice || !["main","window"].includes(v.phase)) return hints
  const {hand,field,leader,support}=v.self
  const activation=c=>v.hints.support?.[c.key]?.issue===""
  for(const c of hand) {
    const actions=[], place=placement(v,c)
    if(place.field && c.kind==="normal") actions.push("登場")
    if(place.field && c.kind==="ex") {
      const eligible=field.filter(x=>!c.minimum || (x.pow!=null && x.pow>=c.minimum))
      if(eligible.length>=(c.single?1:2)) actions.push("EX登場")
    }
    if(place.slots) actions.push("セット")
    if(activation(c) && support.includes(null)) actions.push("発動")
    if(actions.length) hints.set(c.key,actions.join("・"))
  }
  for(const s of support) {
    if(s && !s.up && activation(s.face)) hints.set(s.face.key,"発動")
  }
  if(v.phase==="main") {
    for(const c of [leader,...field]) {
      if(v.hints.attack?.[c.key]==="") hints.set(c.key,"攻撃")
    }
  }
  return hints
}

// Preserve manual picks and fill only the missing positions, from the left.
export function fillPayment(chakra,picks,cost) {
  const result=[...picks]
  for(let i=0;i<chakra.length && result.length<cost;i++) {
    if(chakra[i] && !result.includes(i)) result.push(i)
  }
  return result
}
