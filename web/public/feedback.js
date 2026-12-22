const $ = selector=>document.querySelector(selector)
const reduced = ()=>matchMedia("(prefers-reduced-motion: reduce)").matches
let audio, sound=false

$("#audio").onclick=async()=>{
  try {
    if (!sound) {
      audio ??= new AudioContext()
      await audio.resume()
    }
    sound=!sound
    $("#audio").setAttribute("aria-pressed",String(sound))
    $("#audio").textContent=sound?"音 オン":"音 オフ"
  } catch {
    $("#audio").disabled=true
    $("#audio").textContent="音声非対応"
  }
}

function tap() {
  if (!sound || audio?.state!=="running") return
  const pulse=audio.createOscillator(), gain=audio.createGain(), start=audio.currentTime
  pulse.frequency.setValueAtTime(310,start)
  pulse.frequency.exponentialRampToValueAtTime(105,start+.04)
  gain.gain.setValueAtTime(.0001,start)
  gain.gain.exponentialRampToValueAtTime(.032,start+.003)
  gain.gain.exponentialRampToValueAtTime(.0001,start+.055)
  pulse.connect(gain).connect(audio.destination)
  pulse.start(start)
  pulse.stop(start+.06)
}

export function returnCard(key,rect) {
  if (!rect || reduced()) return
  const node=$('#table [data-key="'+key+'"]')
  if (!node) return
  const home=node.getBoundingClientRect()
  node.animate([{transform:"translate("+(rect.left-home.left)+"px,"+(rect.top-home.top)+"px)"},
    {transform:"none"}],{duration:165,easing:"ease-out"})
}

function center(node) {
  const r=node.getBoundingClientRect()
  return [r.left+r.width/2,r.top+r.height/2]
}

// Move an anonymous back so the overlay never contains a hand reference.
function move(from,to,delay=0) {
  if (!from || !to) return
  if (reduced()) { tap();return }
  const overlay=$("#motion")
  const [x,y]=center(from), [u,v]=center(to), box=overlay.getBoundingClientRect()
  const token=document.createElement("div")
  token.className="card back"
  overlay.append(token)
  token.style.left=x-box.left-token.offsetWidth/2+"px"
  token.style.top=y-box.top-token.offsetHeight/2+"px"
  const end="translate("+(u-x)+"px,"+(v-y)+"px)"
  const motion=token.animate([
    {transform:"scale(.9)",opacity:.35},
    {transform:end+" scale(1.07)",opacity:.94,offset:.8},
    {transform:end+" scale(.97)",opacity:.15}
  ],{duration:215,delay,fill:"both",easing:"ease-out"})
  motion.onfinish=()=>{if(token.isConnected)tap();token.remove()}
}

export function clearMotion() {
  $("#motion").replaceChildren()
  $("#delta").replaceChildren()
}

export function feedback(before,now) {
  const grids=document.querySelectorAll(".sheet")
  let dealTime=0
  for (const [i,side] of ["other","self"].entries()) {
    const a=before[side], b=now[side], grid=grids[i]
    const inHand=i?$(".hand"):$(".seat")
    if (before.phase==="draw") {
      const count=Math.min(2,b.count-a.count)
      for(let n=0;n<count;n++) move(grid.querySelector(".deck"),inHand,n*105)
      if(i && count>0 && !reduced()) dealTime=215+(count-1)*105
    }
    const slot=n=>grid.querySelector(".row2.col"+n+" .card")
    b.support.forEach((s,n)=>{
      if(s && !a.support[n]) move(inHand,slot(n))
      if(s?.up && a.support[n] && !a.support[n].up) flip(slot(n))
    })
    for (const c of b.field) {
      if (a.field.some(prev=>prev.position===c.position && prev.number===c.number)) continue
      const deployed=a.support.findIndex((s,n)=>s?.up && !b.support[n] && s.face.number===c.number)
      const from=deployed>=0 ? grid.querySelector(".row2.col"+deployed) :
        a.count>b.count ? inHand : a.deck>b.deck ? grid.querySelector(".deck") :
        a.trash>b.trash ? grid.querySelector(".row3.col6") : null
      move(from,grid.querySelector('[data-key="'+c.key+'"]'))
    }
    b.chakra.forEach((up,n)=>{
      if(up!==a.chakra[n]) flip(grid.querySelector(".col"+n+".row3 .card"))
    })
    if (b.life!==a.life) {
      const delta=document.createElement("span")
      const change=b.life-a.life
      delta.textContent=(i?"自分":"相手")+(change>0?" 回復 +":before.phase==="combat"?" 被弾 −":" ライフ −")+Math.abs(change)+" → "+b.life
      $("#delta").append(delta)
      setTimeout(()=>delta.remove(),4000)
    }
  }
  return dealTime
}

function flip(node) {
  if (!reduced()) node?.animate([{transform:"rotateY(90deg)"},{transform:"rotateY(0deg)"}],{duration:175})
}
