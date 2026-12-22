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
