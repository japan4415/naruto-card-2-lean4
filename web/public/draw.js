const $ = s => document.querySelector(s)
function el(tag, cls, ...children) {
  const node = document.createElement(tag)
  node.className = cls
  node.append(...children)
  return node
}
const div = (cls,...xs) => el("div",cls,...xs)
export const button = (text, fn, cls="") => {
  const b = el("button",cls,text)
  b.type = "button"
  b.onclick = fn
  return b
}
const art = [
  ["#efa15e","#ffebb6","#e96b36"], ["#aea2ce","#e8dbff","#c1b2ff"],
  ["#57475a","#fc5058","#201b28"], ["#8073d2","#535091","#c2faff"],
  ["#94cbde","#e4fcff","#edffff"], ["#84b7a8","#daf9e6","#90ffd7"],
]
const symbol = (cls,text) => el("span",cls,text)
const keyOf = c => c?.key
export function cards(v) {
  return [v.self.leader,v.other.leader,...v.self.field,...v.other.field,...v.self.hand,
    ...v.self.support.map(s=>s?.face),...v.other.support.map(s=>s?.face)].filter(Boolean)
}

function face(c,life) {
  const hand = c.key.startsWith("H")
  const b = el("button","card "+c.color+(!hand && c.rest ? " rest":""))
  const no = symbol("no",c.number)
  if (hand) {
    const n = Number(c.number.slice(2))
    const [sky,sun,light] = art[({19:0,17:1,13:2,14:3,15:4,16:5})[n] ?? n%6]
    const pic = div("art",el("i","",c.dmg),el("b","",c.pow),el("em","",c.hp))
    pic.style.setProperty("--sun",sun)
    pic.style.setProperty("--sky",sky)
    pic.style.setProperty("--light",light)
    b.append(pic,no)
  } else if (life != null) {
    b.append(symbol("role","リーダー"),symbol("stat",life),no)
  } else {
    b.append(no,symbol("power","POW "+(c.pow ?? "?")+" / "+c.hp))
  }
  b.title = c.number+"　DMG "+c.dmg+"　POW "+(c.pow ?? "?")+
    (life != null ? "　ライフ "+life : "　HP "+c.hp)+(c.rest ? "　レスト":"")
  b.setAttribute("aria-label",b.title)
  b.dataset.key = c.key
  return b
}

function sheet(side, enemy, state) {
  const grid = div("sheet")
  const place = (col,row,item,width=1) => {
    const x = enemy ? 8-col-width : col
    item.style.gridColumn = (x+1)+" / span "+width
    item.style.gridRow = enemy ? 4-row : row
    item.classList.add("row"+row,"col"+col)
    grid.append(item)
    return item
  }
  const field = place(0,1,div("field",...side.field.map(c=>face(c))),6)
  field.setAttribute("role","group")
  field.setAttribute("aria-label",(enemy?"相手":"自分")+"のキャラクターエリア")
  if (!enemy) field.dataset.zone = "field"
  const zone = (col,row,item) => place(col,row,div("space",item))
  const label = (name,n) => div("zone",name,...(n == null ? [] : [el("small","",n)]))
  zone(6,1,label("メイン"))
  zone(5,2,face(side.leader,side.life))
  zone(6,2,div("card back deck",el("span","",el("small","","山札"),side.deck)))
  zone(7,2,label("除外",side.exile))
  const summon = div("card summon","登場")
  if (side.summonRest) {
    summon.classList.add("rest")
    summon.append(el("small","","レスト"))
  }
  zone(5,3,summon)
  zone(6,3,label("トラッシュ",side.trash))
  side.support.forEach((slot,i)=>{
    let item
    if (!slot) {
      item = div("zone outline")
      if (!enemy && state.canSet) {
        item = button("セット",null,"zone outline drop")
        item.dataset.zone = "slot"+i
        item.setAttribute("aria-label","枠"+(i+1)+"にセット")
      }
    } else if (slot.up) item = face(slot.face)
    else {
      item = el(enemy ? "div":"button","card back",symbol("mark",""))
      if (!enemy) item.dataset.key = slot.face.key
      item.setAttribute("aria-label","伏せ札 "+(i+1)+(enemy ? "" : " "+slot.face.number))
    }
    if (!slot && !enemy) {
      item.dataset.empty=i
      if (!state.canSet) {
        item.setAttribute("role","group")
        item.setAttribute("aria-label","サポートの空き枠 "+(i+1))
      }
    }
    zone(i,2,item)
    const up = side.chakra[i]
    const c = el(!enemy && up ? "button":"div",up ? "card energy" : "card back")
    if (!up) c.append(symbol("","済"))
    c.setAttribute("aria-label","チャクラ "+(i+1)+(up ? " 表":" 支払い済み"))
    if (!enemy && up) c.dataset.pay = i
    zone(i,3,c)
  })
  return grid
}

function seat(v,s,name) {
  const starter = (v.actor + v.turn - 1) % 2
  return div("seat "+s.leader.color,el("b","",name+"　"+(s.seat===starter?"先攻":"後攻")),
    symbol("","手札　"+s.count+" 枚"),symbol("","チャクラ　"+s.chakra.filter(Boolean).length+" / 5"))
}

function hand(list) {
  const row = div("hand")
  list.forEach((c,i)=>{
    const node = face(c)
    const delta = i-(list.length-1)/2
    node.style.setProperty("--tilt",Math.max(-8,Math.min(8,delta*3))+"deg")
    node.style.setProperty("--shift",Math.min(1,delta*delta*.15)+"cqw")
    node.style.setProperty("--gap",Math.max(-6,Math.min(-.55,92/list.length-12))+"cqw")
    row.append(node)
  })
  return row
}

export function draw(v,state) {
  const table = $("#table")
  const player = v.player === v.self.seat
  const info = v.actor===v.self.seat ? "あなたの手番" : "相手の手番"
  const focus = document.activeElement?.dataset
  const scroll = $(".hand")?.scrollLeft || 0
  table.replaceChildren(seat(v,v.other,"相手"),sheet(v.other,true,state),
    div("divider",info+(v.phase==="window"?"　／　"+(player?"あなた":"相手")+"の応答":"")),
    sheet(v.self,false,state),seat(v,v.self,"自分"),hand(state.hand))
  $(".hand").scrollLeft = scroll
  for (const b of table.querySelectorAll("button")) {
    const {key,pay} = b.dataset
    if (key && (state.source===key || state.targets.includes(key)) || pay!=null && state.cost.includes(+pay)) {
      b.classList.add("picked")
      b.append(symbol("check","✓"))
      b.setAttribute("aria-pressed","true")
    }
    if (state.options.includes(key) || (pay!=null && state.payment)) {
      b.classList.add("candidate")
      b.setAttribute("aria-label", b.getAttribute("aria-label")+(pay!=null?" 支払い候補":" 対象候補"))
    }
    if (v.attack?.[1] === key && key) b.classList.add("target")
    if ((key && key===focus?.key) || (pay!=null && pay===focus?.pay)) b.focus({preventScroll:true})
  }
  if (state.canSummon) $(".field[data-zone]").classList.add("drop")
  const line = $("#curve")
  const ends = v.attack?.map(key=>Array.from(table.querySelectorAll("[data-key]")).find(n=>n.dataset.key===key))
  const arrow = () => {
    if (!ends?.[0] || !ends[1]) return line.removeAttribute("d")
    const [src,dst] = ends.map(n=>n.getBoundingClientRect())
    const box = $("#line").getBoundingClientRect()
    const x = src.left+src.width/2-box.left, a = dst.left+dst.width/2-box.left
    const y = (src.top < dst.top ? src.bottom+3 : src.top-3)-box.top
    const b = (src.top < dst.top ? dst.top-7 : dst.bottom+7)-box.top
    const mid = (y+b)/2
    line.setAttribute("d",`M${x} ${y} C${x} ${mid} ${a} ${mid} ${a} ${b}`)
  }
  arrow()
  window.onresize = arrow
  for (const node of table.querySelectorAll(".field")) node.onscroll = arrow
}

export function panel(v,state,buttons) {
  const {selected:c,heading,description,hint,payment,ready} = state
  const list = cards(v)
  const children = [div("eyebrow","ターン "+String(v.turn).padStart(2,"0")+"　／　"+
    (v.actor === v.self.seat?"自分":"相手")+"の手番"),el("h2","",heading),div("",description)]
  if (v.attack) {
    const [from,to] = v.attack.map(id=>list.find(card=>keyOf(card)===id))
    if (from && to) {
      const leader = to.kind==="leader"
      const life = (to.key==="L"?v.self:v.other).life
      children.push(div("block attack",div("hint","攻撃中"),
        div("tags "+from.color,from.number+"　→　"+(leader?"リーダー":to.number)),
        div("accent","追加の効果がなければ"),
        div("hint",leader ? "DMG "+from.dmg+"　／　ライフ "+life+" → "+Math.max(0,life-from.dmg) :
          "POW "+(from.pow ?? "未確定")+"　／　残りHP "+to.hp)))
    }
  }
  if (v.pending.length) children.push(div("hint",...v.pending.toReversed().map(a=>
    div("",(a.index+1)+"　"+a.number+(a.negated?"　無効":"　解決待ち")+
      (a.targets?.length?" → "+a.targets.join("、"):"")+(a.against!=null?" → 発動 "+(a.against+1):"")))))
  if (c) {
    const detail = div("block detail",div("hint",c.key.startsWith("S") && !v.self.support[+c.key.slice(1)].up?"自分だけに見える伏せ札":"選択中"),
      div("tags "+c.color,c.number),div("hint","DMG "+c.dmg+"　 POW "+(c.pow ?? "?")+
      (c.hp!=null?"　 HP "+c.hp:"")+(c.rest?"　レスト":"")+(c.blocked?"　攻撃不可":"")))
    if (c.text) detail.append(div("",c.text))
    if (c.support) detail.append(div("",c.support.timing+"　"+c.support.effect+"（"+c.support.cost+"枚）"))
    if (payment != null) detail.append(div("accent","チャクラ　"+state.cost.length+" / "+payment+" 枚を選択中"))
    children.push(detail)
  }
  if (hint) children.push(div("hint",hint))
  if (v.choice?.top) children.push(div("accent","山札の上　"+v.choice.top))
  const group = div("buttons")
  for (const [label,fn,style,disabled] of buttons) {
    const b = button(label,fn,style)
    b.disabled = !!disabled || !ready
    group.append(b)
  }
  $("#panel").replaceChildren(...children,group)
}
