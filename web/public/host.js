// One host owns the two private views. Only frame(seat) crosses a channel.
export const version = "table/8:demo-2026-12:fixture/1:defender-first"
const failure = (message, error = "illegal") => ({ error, message })
const index = n => Number.isSafeInteger(n) && n >= 0
const ref = key => typeof key === "string" && /^(?:x?L|(?:x?F|H)(?:0|[1-9]\d?)|S[0-4])$/.test(key)

// A private mulligan acknowledgement or an automatic halt changes the
// seat's display without advancing the Lean input counter.
export function delivery(previous, next, snapshot=false) {
  if (!next || next.type!=="frame" || !index(next.seq) || !index(next.revision) ||
      next.seq!==next.view?.seq || typeof next.matchId!=="string") return "invalid"
  if (!previous) return snapshot ? "apply" : "sync"
  if (previous.matchId!==next.matchId || previous.view.self.seat!==next.view.self.seat) return "invalid"
  if (next.revision<previous.revision || next.seq<previous.seq) return "ignore"
  if (snapshot) return "apply"
  if (next.revision===previous.revision) return "ignore"
  if (next.revision!==previous.revision+1 || next.seq>previous.seq+1) return "sync"
  return "apply"
}
const kinds = ["keep","redraw","summon","set","main","attack","support","pass","recharge",
  "end","ex","skip","card","top","bottom","search","surrender"]

export function normalize(a) {
  if (!a || !kinds.includes(a.kind)) return null
  const { kind, source = "", cost = [], targets = [], slot = null, index: serial = null, windowStart = null } = a
  if ((source !== "" && !ref(source)) ||
      !Array.isArray(cost) || cost.length > 5 || !cost.every(i => index(i) && i < 5) ||
      !Array.isArray(targets) || targets.length > 2 || !targets.every(ref) ||
      !(slot === null || (index(slot) && slot < 5)) ||
      !(windowStart === null || index(windowStart)) ||
      !(serial === null || (index(serial) && serial < 60))) return null
  return { kind, source, cost, targets, slot, index: serial, windowStart }
}

function order() {
  const cards = Array.from({length:30}, (_,i) => i)
  const word = new Uint32Array(1)
  for (let n = cards.length; n > 1; n--) {
    do { crypto.getRandomValues(word) } while (word[0] >= 2**32 - 2**32 % n)
    const j = word[0] % n
    ;[cards[n-1],cards[j]] = [cards[j],cards[n-1]]
  }
  return cards
}

export function engine() {
  const worker = new Worker(new URL("./worker.js", import.meta.url), {type:"module"})
  return {
    // Match serializes calls, including automatic steps.
    call(command) {
      return new Promise((resolve, reject) => {
        const timer = setTimeout(() => reject(Error("判定が応答しません")), 30000)
        worker.onerror = event => { clearTimeout(timer); reject(Error(event.message)) }
        worker.onmessage = ({data}) => {
          clearTimeout(timer)
          try {
            if (data.error) throw Error(data.error)
            resolve(JSON.parse(data.result))
          } catch (error) { reject(error) }
        }
        worker.postMessage(command)
      })
    },
    close() { worker.terminate() },
  }
}

function changes(before, v) {
  const log = [...v.events]
  if (!before) return log
  for (const key of ["self","other"]) {
    const side = v[key], last = before[key]
    const who = key === "self" ? "自分" : "相手"
    if (side.revealCount > last.revealCount) log.push(who + " 公開 " + side.revealed)
    const life = side.life - last.life
    if (life) log.push(who + (life > 0 ? " 回復 +" + life : (before.phase==="combat"?" 被弾 −":" ライフ −") + -life))
    const paid = last.chakra.filter(Boolean).length - side.chakra.filter(Boolean).length
    if (paid) log.push(who + (paid > 0 ? " 支払い " + paid : " チャクラ回復"))
    if (side.field.length > last.field.length) log.push(who + " 登場")
    if (side.deck < last.deck && before.phase === "draw") log.push(who + " ドロー " + (last.deck-side.deck))
  }
  if (v.pending.length > before.pending.length) log.push(v.pending[0].number + " 発動")
  if (v.turn !== before.turn) log.push("ターン " + v.turn)
  return log
}

export class Match {
  id = crypto.randomUUID()
  revision = [0,0]
  history = [[], []]
  decisions = [null, null]
  receipts = [new Map(), new Map()]
  tail = Promise.resolve()
  connected = true

  constructor(runtime, send, idleMs=0, now=()=>Date.now()) {
    this.idleMs=idleMs
    this.now=now
    this.shuffle=order
    this.runtime = runtime
    this.send = send
  }

  async open(mode, starter = 0) {
    this.opening = mode === "deal"
    this.setup = {starter, first:{initial:this.shuffle()}, second:{initial:this.shuffle()}}
    const cmd = this.opening ? JSON.stringify(this.setup) : mode === "scene" ? "scene" : "open"
    const initial = await this.runtime.call(cmd)
    if (initial.error) throw Error(initial.message)
    this.publish(initial,"deal")
    await this.automatic()
  }

  frame(seat) {
    const view = this.views[seat]
    return { type:"frame", matchId:this.id, seq:view.seq, view, revision:this.revision[seat], history:this.history[seat],
      remaining:this.deadline==null?null:Math.max(0,this.deadline-this.now()),
      result:this.result ?? null, opening:this.opening, ready:this.decisions[seat] !== null, stopped:this.stopped ?? null }
  }

  notify(seat) {
    this.revision[seat]++
    this.send(seat, this.frame(seat))
  }

  snapshot(seat) {
    const last = this.lastId?.[seat] ?? 0
    return {type:"sync",last,receipt:this.receipts[seat].get(last)?.result,frame:this.frame(seat)}
  }

  publish({views},action="auto",by=null) {
    for (const seat of [0,1]) {
      const v = views[seat]
      const logs = changes(this.views?.[seat], v).map(text => ({seq:v.seq,text}))
      this.history[seat] = this.history[seat].concat(logs).slice(-20)
    }
    this.views = views
    this.record?.({view:views[0],action,by,winner:views[0].winner})
    this.deadline=this.idleMs && views[0].winner==null && (this.opening || views[0].player!=null) ? this.now()+this.idleMs : null
    for (const seat of [0,1]) this.notify(seat)
  }

  async automatic() {
    while (!this.stopped && !this.opening && this.views[0].player === null && this.views[0].winner === null) {
      const next = await this.runtime.call("auto")
      if (next.error) {
        const message = ({
          "deck exhaustion during draw":"ドローに必要な枚数が足りません。",
          "empty deck on inspection":"確認する札が山札にありません。",
          "empty deck on reveal":"公開する札が山札にありません。",
          "spent support destination":"使用済みのサポートを置く場所が未確定です。",
          "refund negated payment":"無効になった発動の支払いを戻すか未確定です。",
          "power modifier order":"パワーの修正順が未確定です。",
          "selected character departed":"対象が場を離れた場合の処理が未確定です。",
        })[next.message] ?? "この局面の自動処理を確定できません。"
        this.stopped={kind:next.error,message}
        this.record?.({view:this.views[0],action:"stop"})
        for (const seat of [0,1]) this.notify(seat)
        break
      }
      this.publish(next)
    }
  }

  submit(seat, request) {
    const task = this.tail.then(() => this.accept(seat, request))
    this.tail = task.catch(() => { this.connected = false })
    return task
  }

  async accept(seat, request) {
    if (!this.connected || !this.views || request?.matchId !== this.id ||
        !index(request.requestId) || !index(request.baseSeq)) return failure("session")
    const action = normalize(request.action)
    if (!action) return failure("input")
    const key = JSON.stringify([request.baseSeq, action])
    const receipts = this.receipts[seat]
    const seen = receipts.get(request.requestId)
    if (seen) return seen.key === key ? seen.result : failure("duplicate")
    if (request.requestId <= (this.lastId?.[seat] ?? -1)) return failure("stale")
    this.expire()
    // A timely input can still be inside the WASM worker at the deadline.
    this.processing=true
    let result
    try {result=await this.play(seat,request.baseSeq,action)}
    finally {this.processing=false}
    receipts.set(request.requestId, {key,result})
    this.lastId ??= [-1,-1]
    this.lastId[seat] = request.requestId
    // A retry can arrive long after its original turn. Keep receipts until this match ends.
    return result
  }

  // The match owner measures time at the same boundary that validates actions.
  // Pings, UI selections, reconnects and rejected requests do not buy time.
  expire() {
    if(this.processing || this.deadline==null || this.now()<this.deadline) return
    const winner=this.opening ? this.decisions.findIndex(d=>d!==null) : 1-this.views[0].player
    this.finish(winner<0?null:winner,"timeout")
  }

  // A concession ends a session without inventing a Lean rules transition.
  finish(winner,reason) {
    if(this.result || this.views[0].winner!=null || this.stopped) return
    this.opening=false
    this.deadline=null
    this.result={winner,reason}
    this.record?.({view:this.views[0],action:reason,winner})
    for(const seat of [0,1]) {
      const text=winner==null?"両者が時間切れ":(winner===seat?"相手":"自分")+"が"+(reason==="timeout"?"時間切れ":"サレンダー")
      this.history[seat]=[...this.history[seat].slice(-19),{seq:this.views[seat].seq,text}]
      this.notify(seat)
    }
  }

  async play(seat, baseSeq, action) {
    if (this.stopped || this.result || this.views[seat].winner!=null || this.views[seat].seq !== baseSeq) return failure("stale")
    if(action.kind==="surrender") {
      this.finish(1-seat,"surrender")
      return {ok:true}
    }
    if (this.opening) {
      if (!["keep","redraw"].includes(action.kind) || this.decisions[seat] !== null) return failure("input")
      this.decisions[seat] = action.kind
      if (action.kind === "redraw") this.setup[seat ? "second" : "first"].redraw = this.shuffle()
      if (this.decisions.includes(null)) {
        this.notify(seat)
        return {ok:true}
      }
      const initial = await this.runtime.call(JSON.stringify(this.setup))
      if (initial.error) throw Error(initial.message)
      this.opening = false
      this.publish(initial,"start")
    } else {
      if (this.views[seat].player !== seat) return failure("input")
      const reply = await this.runtime.call(JSON.stringify({seat, action}))
      if (reply.error) return reply
      const kind=["card","top","bottom","search","skip"].includes(action.kind)?"choice":action.kind
      this.publish(reply,kind,seat)
    }
    await this.automatic()
    return {ok:true}
  }
}
