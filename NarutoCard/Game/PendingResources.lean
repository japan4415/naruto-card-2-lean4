import NarutoCard.Game.ResponsePayment
import NarutoCard.Game.Resume

namespace NarutoCard
variable {cfg : Config} {t : Turn} {b b' : Board} {q : Queue} {a : Activation}

/-- The current activation may leave its slot or refund its own costs.
    Neither change can release resources needed by the rest of the queue. -/
structure Queue.Intact (cfg : Config) (t : Turn) (b : Board) (a : Activation) (q : Queue) : Prop where
  ready : q.Ready cfg t b
  separate : a.reply.card ∉ q.pending.map (fun x => x.reply.card)
  costs : ∀ c ∈ a.reply.cost, c ∉ q.pending.flatMap (fun x => x.reply.cost)
  deck : (b a.reply.card.owner).zones .deck ≠ []

theorem Queue.intact (valid : (Control.resolving a q).valid cfg t b = true) (live : b.live) :
    q.Intact cfg t b a := by
  simp only [Control.valid_spec, Control.aligned, Control.ids, Control.activations,
    Bool.and_eq_true, decide_eq_true_eq, List.map_cons, List.nodup_cons, List.flatMap_cons,
    List.nodup_append, List.all_cons, List.all_append] at valid
  obtain ⟨⟨align, _, serial⟩, ⟨_, ids⟩, ⟨_, recorded⟩, ⟨sep, cards⟩,
    ⟨_, costs, distinct⟩, _, committed⟩ := valid
  exact ⟨⟨align, serial, ids, recorded, cards, costs, committed⟩, sep,
    fun c mem used => distinct c mem c used rfl, (live _).2⟩

theorem Queue.Intact.reboard (h : q.Intact cfg t b a)
    (deck : (b' a.reply.card.owner).zones .deck = (b a.reply.card.owner).zones .deck)
    (slot : ∀ c, c ≠ a.reply.card → c ∈ (b c.owner).zones .support →
      c ∈ (b' c.owner).zones .support)
    (paid : ∀ p c, c ∉ a.reply.cost → (b p).chakra.face c = some .down →
      (b' p).chakra.face c = some .down) : q.Intact cfg t b' a := by
  refine ⟨h.ready.reboard ?_, h.separate, h.costs, deck ▸ h.deck⟩
  intro x mem before
  rw [Activation.committed_iff] at before ⊢
  refine ⟨slot _ (fun eq => h.separate (List.mem_map.mpr ⟨x, mem, eq⟩)) before.1, ?_⟩
  intro c cost
  exact paid _ c (fun used => h.costs c used (List.mem_flatMap.mpr ⟨x, mem, cost⟩))
    (before.2 c cost)

theorem Queue.Intact.stop {attack : Attack} (h : q.Intact cfg t b a)
    (active : q.attack = some attack) :
    (Queue.mk (some { attack with stopped := true }) q.pending).Intact cfg t b a := by
  obtain ⟨⟨att, serial, ids, rest⟩, sep, costs, deck⟩ := h
  rw [active] at att
  simp only [Queue.ids, active] at ids
  exact ⟨⟨att, serial, ids, rest⟩, sep, costs, deck⟩

theorem Queue.Intact.negate (h : q.Intact cfg t b a) (id : Nat) :
    (Queue.mk q.attack (q.pending.map fun x =>
      if x.serial = id then { x with negated := true } else x)).Intact cfg t b a := by
  let mark := fun x : Activation => if x.serial = id then { x with negated := true } else x
  have unchanged (x : Activation) :
      (mark x).serial = x.serial ∧ (mark x).reply = x.reply ∧
      (mark x).ids = x.ids ∧ (mark x).recorded cfg = x.recorded cfg ∧
      (mark x).committed b = x.committed b := by
    unfold mark; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  change (Queue.mk q.attack (q.pending.map mark)).Intact cfg t b a
  obtain ⟨ready, sep, costs, deck⟩ := h
  constructor
  · simpa only [Ready, Queue.ids, List.map_map, List.flatMap_map, List.all_map,
      Function.comp_def, unchanged] using ready
  · simpa only [List.map_map, Function.comp_def, unchanged] using sep
  · simpa only [List.flatMap_map, Function.comp_def, unchanged] using costs
  · exact deck

end NarutoCard
