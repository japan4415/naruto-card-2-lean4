import NarutoCard.Game.ResponsePayment
import NarutoCard.Game.Resume

namespace NarutoCard
variable {cfg : Config} {b : Board} {e f : Edit cfg b} {w v : Window}
    {t : Turn} {r : Reply}

/-- The length is the serial chosen by respond. A hand-built window
    may already use it even if the existing serials are pairwise distinct. -/
def Window.Fresh (w : Window) := w.pending.length ∉ w.pending.map Activation.serial

theorem Edit.Response.valid (h : e.Response t w r f v) (hb : Board.OK cfg b)
    (ready : Queue.Ready cfg t e.board ⟨w.attack, w.pending⟩) (fresh : w.Fresh) :
    (Control.window v).valid cfg t f.board = true := by
  obtain ⟨s, text, owner, unused, legal, rfl, pay, _, _, _, reserved, keep⟩ := h.payment
  let a := e.activation w r s
  have side := e.keep hb w.priority
  have picks (c : CardId) (mem : c ∈ r.cost) : c ∈ (cfg.roster w.priority).chakra := by
    rw [← side.2.2.1]
    exact (Chakra.up_iff.mp (pay.2.2 c mem)).1
  have own (c : CardId) (mem : c ∈ r.cost) : c.owner = w.priority :=
    side.1.2.1 c (by simp [Roster.all, picks c mem])
  obtain ⟨shape, distinct, known⟩ := legal.valid hb
  have recorded : a.recorded cfg := by
    simp [Activation.recorded, a, activation, text, owner, pay.1, shape, pay.2.1,
      ref, Function.comp_def, distinct]
    exact picks
  have ids : a.ids.all (fun id => (cfg.roster id.owner).all.contains id) = true := by
    have src : r.card ∈ (cfg.roster r.card.owner).all :=
      (f.keep hb r.card.owner).registered (Activation.committed_iff.mp reserved).1
    have costs (c : CardId) (mem : c ∈ r.cost) : c ∈ (cfg.roster c.owner).all := by
      rw [own c mem]
      simp [Roster.all, picks c mem]
    simp [Activation.ids, a, activation, ref, Function.comp_def]
    exact ⟨src, costs, known⟩
  have disjoint : ∀ c ∈ r.cost, ∀ j ∈ w.pending.flatMap (fun x => x.reply.cost), c ≠ j := by
    intro c mem j pending eq
    subst j
    obtain ⟨x, present, member⟩ := List.mem_flatMap.mp pending
    have paid := List.all_eq_true.mp ready.2.2.2.2.2.2 x present
    have down := (Activation.committed_iff.mp paid).2 c member
    have registered := of_decide_eq_true (List.all_eq_true.mp ready.2.2.2.1 x present)
    have slot := registered.2.2.1 c member
    have eq := (e.keep hb x.reply.card.owner).1.2.1 c (by simp [Roster.all, slot])
    rw [← eq, own c mem, pay.2.2 c mem] at down
    contradiction
  have different : r.card ∉ w.pending.map (fun x => x.reply.card) := by
    intro mem
    obtain ⟨x, present, eq⟩ := List.mem_map.mp mem
    have ne := List.all_eq_true.mp unused x present
    simp [eq] at ne
  have re := ready.reboard (b' := f.board) (fun x _ old => keep x old)
  obtain ⟨alignment, serials, references, records, cards, costs, committed⟩ := re
  change (Control.window (w.after a)).valid cfg t f.board = true
  simp only [Control.valid_spec, Control.aligned, Control.ids, Control.activations, Window.after,
    List.isEmpty_cons, Bool.not_false, Bool.or_true, Bool.and_eq_true, and_true,
    decide_eq_true_eq, List.map_cons, List.nodup_cons, List.flatMap_cons, List.all_cons]
  simp only [Queue.ids, List.flatMap_cons, List.all_append, Bool.and_eq_true] at references ⊢
  exact ⟨⟨alignment, fresh, serials⟩, ⟨references.1, ids, references.2⟩,
    ⟨recorded, records⟩, ⟨different, cards⟩,
    List.nodup_append.mpr ⟨pay.2.1, costs, disjoint⟩, reserved, committed⟩

end NarutoCard
