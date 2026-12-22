import NarutoCard.Rules.Attack

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board}

def CanDeclare (e : Edit cfg b) (t : Turn) (src dst : CardId) : Prop :=
  e.present t.actor src = true ∧ e.present t.actor.other dst = true ∧
  (e.read src).orientation = .active ∧ (e.read src).blockedTurn ≠ some t.number ∧
  (dst = (cfg.roster t.actor.other).leader ∨ (e.read dst).orientation = .rested) ∧
  (if (e.read src).entered = t.number then
    (e.haste src).Allows true ∧ (t.personal = 1 → cfg.rulings.firstHaste = some true)
  else t.personal > 1)

theorem declare_spec (e : Edit cfg b) (t : Turn) (src dst : CardId) (result : Edit cfg b × Attack) :
    (e.declare t src dst).eval = .ok result ↔
      e.CanDeclare t src dst ∧
      (e.rest src, ⟨e.ref src, e.ref dst, (e.read src).entered == t.number, false⟩) = result := by
  simp only [declare, CanDeclare, ← Plan.eval_ok, Plan.need, Bind.bind, Pure.pure,
    Plan.bind, Plan.eval, beq_iff_eq]
  iterate 4 split <;> simp_all
  split
  · rw [Plan.eval_bind]
    cases (e.haste src).eval with
    | ok rush =>
      cases rush <;> simp [Plan.eval]
      split
      · unfold Plan.known
        cases cfg.rulings.firstHaste with
        | some rule => cases rule <;> simp_all [Plan.bind, Plan.eval]
        | none => simp_all [Plan.bind, Plan.eval]
      · simp_all [Plan.eval]
    | _ => simp
  · simp only [Plan.eval]
    split <;> simp_all
    omega

theorem present_owner {e : Edit cfg b} {p : Seat} {c : CardId}
    (hb : Board.OK cfg b) (here : e.present p c = true) : c.owner = p := by
  simp [present] at here
  rcases here with rfl | mem
  · exact (e.keep hb p).1.2.1 _ (by simp [Roster.all])
  · exact ((e.keep hb p).mobile mem).1

theorem declared_sides {e f : Edit cfg b} {t : Turn} {src dst : CardId} {a : Attack}
    (hb : Board.OK cfg b) (ok : (e.declare t src dst).eval = .ok (f, a)) :
    a.source.id.owner = t.actor ∧ a.target.id.owner = t.actor.other ∧
      (f.read src).orientation = .rested := by
  obtain ⟨legal, eq⟩ := (declare_spec ..).mp ok
  cases eq
  exact ⟨present_owner hb legal.1, present_owner hb legal.2.1, by simp [rest]⟩

end NarutoCard.Edit
