import {imageURL} from "./card-images.js"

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
// Retain only image nodes for the next render, including separate copies of a card.
function collectImages(root) {
  const images = new Map()
  for (const img of root.querySelectorAll("img.cardImage")) {
    const url = img.getAttribute("src")
    if (!images.has(url)) images.set(url,[])
    images.get(url).push(img)
  }
  return images
}

const retryAfter = new Map()
function illustrate(parent,number,images) {
  const url = imageURL(number)
  if (!url) return
  let img = images?.get(url)?.pop()
  if (!img) {
    if (retryAfter.get(url) > performance.now()) return
    img = el("img","cardImage")
    img.alt = ""
    img.draggable = false
    img.referrerPolicy = "no-referrer"
    img.decoding = "async"
    img.hidden = true
    img.onload = () => {
      retryAfter.delete(url)
      img.hidden = false
    }
    img.onerror = () => {
      retryAfter.set(url,performance.now()+15000)
      img.remove()
    }
    img.src = url
  }
  img.dataset.number = number
  parent.prepend(img)
  return img
}

const symbol = (cls,text) => el("span",cls,text)
const keyOf = c => c?.key
export function cards(v) {
  return [v.self.leader,v.other.leader,...v.self.field,...v.other.field,...v.self.hand,
    ...v.self.support.map(s=>s?.face),...v.other.support.map(s=>s?.face)].filter(Boolean)
}

function face(c,images,life) {
  const rest = !c.key.startsWith("H") && c.rest
  const b = el("button","card face "+c.color+(rest ? " rest":""))
  const ex = c.kind==="ex"
  const cost = c.support?.cost ?? c.mainCost
  const power = c.pow ?? "?"
  const health = life ?? c.hp ?? "?"
  b.dataset.key = c.key
  b.dataset.number = c.number
  illustrate(b,c.number,images)
  b.append(symbol("no",c.number),symbol("damage",c.dmg ?? "?"),
    el("span","power",power,symbol("slash","/"),symbol(life!=null?"life":"hp",health)))
  if (ex) b.append(symbol("ex","EX"))
  else if (cost>0) b.append(symbol("cost",cost))
  b.setAttribute("aria-label",c.number+"　DMG "+c.dmg+"　POW "+power+
    (life!=null ? "　ライフ " : "　HP ")+health+
    (ex ? "　EX" : cost>0 ? "　チャクラ "+cost+"枚":"")+(rest?"　レスト":""))
  return b
}

function sheet(side, enemy, state, images) {
  const grid = div("sheet")
  const place = (col,row,item,width=1) => {
    const x = enemy ? 8-col-width : col
    item.style.gridColumn = (x+1)+" / span "+width
    item.style.gridRow = enemy ? 4-row : row
    item.classList.add("row"+row,"col"+col)
    grid.append(item)
    return item
  }
  const field = place(0,1,div("field"),6)
  field.dir=enemy?"rtl":"ltr"
  // Keep the first positions near the middle, add further slots at the edge.
  for(const [i,card] of side.field.entries()) {
    // A public slot can never exceed the number of cards in the practice deck.
    const slot=Number.isInteger(card.position) && card.position>=0 && card.position<30 ? card.position : i
    const position=[2,3,1,4,0,5][slot] ?? slot
    while(field.children.length<=position) field.append(div("fieldSlot"))
    field.children[position].append(face(card,images))
  }
  field.setAttribute("role","group")
  field.setAttribute("aria-label",(state.readOnly?(enemy?"青":"紅"):(enemy?"相手":"自分"))+"のキャラクターエリア")
  if (!enemy && !state.readOnly) field.dataset.zone = "field"
  const zone = (col,row,item) => place(col,row,div("space",item))
  const label = (name,n) => div("zone",name,...(n == null ? [] : [el("small","",n)]))
  zone(6,1,label("メイン"))
  zone(5,2,face(side.leader,images,side.life))
  zone(6,2,div("card back deck",el("span","",el("small","","山札"),side.deck)))
  zone(7,2,label("除外",side.exile))
  const summon = div("card summon",div("no","登場",el("small","","SP-001")))
  summon.setAttribute("role","img")
  summon.setAttribute("aria-label","登場 SP-001"+(side.summonRest?" レスト":""))
  illustrate(summon,"SP-001",images)
  if (side.summonRest) {
    summon.classList.add("rest")
    summon.append(el("small","restLabel","レスト"))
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
    } else if (slot.up) item = face(slot.face,images)
    else {
      const hidden=enemy || state.readOnly
      item = el(hidden ? "div":"button","card back",symbol("mark",""))
      if (!hidden) item.dataset.key = slot.face.key
      item.setAttribute("aria-label","伏せ札 "+(i+1)+(hidden ? "" : " "+slot.face.number))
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
    const payable=!enemy && up && !state.readOnly
    const c = el(payable ? "button":"div",up ? "card energy" : "card back")
    if (!up) c.append(symbol("","済"))
    c.setAttribute("aria-label","チャクラ "+(i+1)+(up ? " 表":" 支払い済み"))
    if (payable) c.dataset.pay = i
    zone(i,3,c)
  })
  return grid
}

function seat(v,s,name) {
  const starter = (v.actor + v.turn - 1) % 2
  return div("seat "+s.leader.color,el("b","",name+"　"+(s.seat===starter?"先攻":"後攻")),
    symbol("","手札　"+s.count+" 枚"),symbol("","チャクラ　"+s.chakra.filter(Boolean).length+" / 5"))
}

function hand(list,images) {
  const row = div("hand")
  list.forEach((c,i)=>{
    const node = face(c,images)
    // Keep corners aligned when a large hand wraps onto another row.
    const delta = list.length>7 ? 0 : i-(list.length-1)/2
    node.style.setProperty("--tilt",Math.max(-8,Math.min(8,delta*3))+"deg")
    node.style.setProperty("--shift",Math.min(1,delta*delta*.15))
    row.append(node)
  })
  return row
}

export function publicBoard(board,v) {
  const images=collectImages(board),state={readOnly:true}
  const who=v.actor===0?"紅":"青"
  const info=who+"の手番"+(v.phase==="window" && v.player!=null?"　／　"+(v.player?"青":"紅")+"の応答":"")
  board.replaceChildren(seat(v,v.other,"青"),sheet(v.other,true,state,images),
    div("divider",info),sheet(v.self,false,state,images),seat(v,v.self,"紅"))
  if(v.attack) {
    const faces=new Map([...board.querySelectorAll("[data-key]")].map(b=>[b.dataset.key,b]))
    faces.get(v.attack[0])?.classList.add("attacking")
    faces.get(v.attack[1])?.classList.add("target")
  }
}

export function draw(v,state) {
  const table = $("#table")
  const images = collectImages(table)
  const player = v.player === v.self.seat
  const info = v.actor===v.self.seat ? "あなたの手番" : "相手の手番"
  const focus = document.activeElement?.dataset
  const offsets = Array.from(table.querySelectorAll(".field"),row=>row.scrollLeft)
  table.classList.toggle("opening",state.opening)
  table.replaceChildren(seat(v,v.other,"相手"),sheet(v.other,true,state,images),
    div("divider",info+(v.phase==="window"?"　／　"+(player?"あなた":"相手")+"の応答":"")),
    sheet(v.self,false,state,images),seat(v,v.self,"自分"),hand(state.hand,images))
  Array.from(table.querySelectorAll(".field")).forEach((row,i)=>{row.scrollLeft=offsets[i] || 0})
  for (const b of table.querySelectorAll("button")) {
    const {key,pay} = b.dataset
    if (state.hints.has(key)) {
      b.classList.add("available")
      b.setAttribute("aria-label",b.getAttribute("aria-label")+"　"+state.hints.get(key)+"の候補")
    }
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
  const byKey=new Map(Array.from(table.querySelectorAll("[data-key]"),b=>[b.dataset.key,b]))
  const ends = v.attack?.map(key=>byKey.get(key))
  const preview=$("#aim")
  const source=byKey.get(state.source)
  const selected=state.targets.map(key=>byKey.get(key)).filter(Boolean)
  const path = (from,to,box) => {
    const src=from.getBoundingClientRect(), dst=to.getBoundingClientRect()
    const x1=src.left+src.width/2-box.left, x2=dst.left+dst.width/2-box.left
    const y1=(src.top<dst.top?src.bottom+3:src.top-3)-box.top
    const y2=(src.top<dst.top?dst.top-7:dst.bottom+7)-box.top
    const mid=(y1+y2)/2
    return `M${x1} ${y1} C${x1} ${mid} ${x2} ${mid} ${x2} ${y2}`
  }
  const arrow = () => {
    const box = $("#line").getBoundingClientRect()
    if(ends?.[0] && ends[1]) line.setAttribute("d",path(ends[0],ends[1],box))
    else line.removeAttribute("d")
    if(source && selected.length) preview.setAttribute("d",selected.map(b=>path(source,b,box)).join(" "))
    else preview.removeAttribute("d")
  }
  for (const n of ends||[]) {
    if (n?.closest(".field")) {
      const row=n.closest(".field"), box=row.getBoundingClientRect(), rect=n.getBoundingClientRect()
      if (rect.left<box.left || rect.right>box.right) row.scrollLeft+=rect.left+rect.width/2-box.left-box.width/2
    }
  }
  arrow()
  window.onresize = arrow
  for (const node of table.querySelectorAll(".field")) node.onscroll = arrow
}

// Build the large controls solely from this seat's currently visible, actionable elements.
export function enlarge(activate) {
  const list=$("#positions")
  const images = collectImages(list)
  list.replaceChildren()
  const shown=new Set()
  function row(title,selector) {
    const choices=Array.from(document.querySelectorAll(selector)).filter(item=>!shown.has(item))
    if(!choices.length) return
    const group=div("wideRow")
    for (const item of choices) {
      shown.add(item)
      const side=item.classList.contains("candidate") && item.dataset.key ?
        (item.dataset.key.startsWith("x")?"相手　":"自分　"):""
      const name=item.dataset.zone==="field"?"前列に登場":side+item.getAttribute("aria-label")
      const b=button(name,()=>{
        $("#wide").close()
        if (item.isConnected) activate(item)
      },item.classList.contains("candidate")?"candidate":"")
      if(item.classList.contains("picked")) {
        b.setAttribute("aria-pressed","true")
        b.prepend("✓ ")
      }
      if (item.classList.contains("red") || item.classList.contains("blue")) {
        b.classList.add(item.classList.contains("red")?"red":"blue")
      }
      if (item.dataset.number) illustrate(b,item.dataset.number,images)
      group.append(b)
    }
    list.append(el("h3","",title),group)
  }
  row("対象・支払いの候補","#table .candidate")
  row("置き場","#table .drop[data-zone]")
  row("手札",".hand button")
  row("自分の場",'.sheet [data-key]:not([data-key^="x"])')
  row("自分のチャクラ",".sheet [data-pay]")
  row("相手の公開札",'.sheet [data-key^="x"]')
  $("#wide").showModal()
  $("#wide").scrollTop=0
}

// Only cards in this seat's current view can contribute printed information.
function cardIdentity(c) {
  const title = div("tags "+c.color,c.name || c.number)
  if (c.name) title.append(el("small","",c.number))
  const identity = div("identity",title)
  const labels = div("cardLabels")
  for (const [label,cls,values] of [["属性","attributes",c.attributes],["特徴","traits",c.traits]]) {
    if (!Array.isArray(values) || !values.length) continue
    labels.append(div(cls,el("small","",label),symbol("",values.join(" / "))))
  }
  if (labels.childElementCount) identity.append(labels)
  return identity
}

function cardText(v,c) {
  const parts=[cardIdentity(c),div("hint","DMG "+c.dmg+"　 POW "+(c.pow ?? "?")+
    (c.kind==="leader"?"　 ライフ "+(c.key==="L"?v.self:v.other).life:c.hp!=null?"　 HP "+c.hp:"")+
    (c.rest?"　レスト":"")+(c.blocked?"　攻撃不可":""))]
  if (c.text) parts.push(div("",c.text))
  if (c.support) parts.push(div("",c.support.timing+"　"+c.support.effect+"（"+c.support.cost+"枚）"))
  return parts
}

const privateLabel="自分だけに見える伏せ札"
// Look up a back only in this seat's own support row. Never put art on the back itself.
export function previewCard(v,b) {
  if (!b.matches("#table .card[data-key]")) return
  const key=b.dataset.key, back=b.classList.contains("back")
  const c=back ? v.self.support.find(s=>s && !s.up && s.face?.key===key)?.face :
    cards(v).find(x=>x.key===key)
  if(!c) return
  const peek=$("#peek"), img=b.querySelector("img:not([hidden])")
  peek.replaceChildren(...cardText(v,c))
  if(back) {
    peek.querySelector(".identity").prepend(div("hint",privateLabel))
    const art=illustrate(peek,c.number)
    art?.addEventListener("load",()=>{
      if(art.isConnected && b.isConnected) placePreview(peek,b)
    },{once:true})
  } else if(img?.naturalWidth) {
    const art=img.cloneNode()
    art.width=img.naturalWidth
    art.height=img.naturalHeight
    art.onerror=()=>art.remove()
    peek.prepend(art)
  }
  peek.hidden=false
  placePreview(peek,b)
}

function placePreview(peek,b) {
  const r=b.getBoundingClientRect(), gap=12
  const w=peek.offsetWidth, h=peek.offsetHeight
  const right=innerWidth-r.right, left=r.left
  const above=b.closest(".hand") && r.top>=h+2*gap
  const beside=!above && Math.max(left,right)>=w+2*gap
  const x=beside ? (left>right ? r.left-w-gap : r.right+gap) : r.left+(r.width-w)/2
  const y=beside ? r.top+(r.height-h)/2 :
    (above || r.top>innerHeight-r.bottom ? r.top-h-gap : r.bottom+gap)
  peek.style.left=Math.max(gap,Math.min(innerWidth-w-gap,x))+"px"
  peek.style.top=Math.max(gap,Math.min(innerHeight-h-gap,y))+"px"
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
        div("tags "+from.color,from.number+"　→　"+to.number+(leader?" リーダー":to.rest?" レスト":"")),
        div("accent","追加の効果がなければ"),
        div("hint",leader ? "DMG "+from.dmg+"　／　ライフ "+life+" → "+Math.max(0,life-from.dmg) :
          "POW "+(from.pow ?? "未確定")+"　／　残りHP "+to.hp)))
    }
  }
  if (v.pending.length) children.push(div("hint",...v.pending.toReversed().map(a=>
    div("",(a.index+1)+"　"+a.number+(a.negated?"　無効":"　解決待ち")+
      (a.targets?.length?" → "+a.targets.join("、"):"")+(a.against!=null?" → 発動 "+(a.against+1):"")))))
  if (c) {
    const detail = div("block detail",div("hint",c.key.startsWith("S") && !v.self.support[+c.key.slice(1)].up?privateLabel:"選択中"),
      ...cardText(v,c))
    for (const key of state.targets) {
      const target = list.find(card=>card.key===key)
      if (target) detail.append(div("targetInfo",div("hint","対象"),cardIdentity(target)))
    }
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
  $("#panel").classList.toggle("choosing",!!state.kind)
  $("#panel").replaceChildren(...children,group)
}
