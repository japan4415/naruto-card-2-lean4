import NarutoCard.Game.Premises
import NarutoCard.Effects.Resolve

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board}

private theorem from_support (hb : Board.OK cfg b) (e : Edit cfg b)
    (t : Turn) (c : CardId) (mem : c ∈ (e.board c.owner).zones .support) :
    (e.enter t c.owner .support c).Premises := by
  refine ⟨rfl, fun _ => ?_⟩
  apply (e.move_premises hb c.owner (dst := .field) (by decide) mem (by decide)).bind
  intro; trivial

theorem runOp_premises (hb : Board.OK cfg b) (t : Turn) (a : Activation)
    (pair : Edit cfg b × Queue) (op : Op) : (runOp t a pair op).Premises := by
  rcases pair with ⟨e, q⟩
  cases op <;> simp only [runOp]
  case deploy =>
    split
    · trivial
    · next h =>
      simp at h
      apply (e.from_support hb t _ h).bind
      intro; trivial
  case koRested =>
    apply Plan.Premises.bind
    · apply Plan.Premises.fold
      intro f target
      split
      · trivial
      · next valid =>
        simp [rested] at valid
        exact f.move_premises hb _ (by decide) valid.2.1 (by decide)
    · intro; trivial
  case koOne | bounce | doublePower =>
    split
    · split
      · trivial
      · next valid =>
        simp at valid
        simp
        first
        | apply Plan.Premises.bind
          · apply move_premises hb _ _ (by decide) valid.2 (by decide)
          · intro; trivial
        | split <;> trivial
    · trivial
  all_goals repeat' first | trivial | split

theorem resolveSupport_premises (hb : Board.OK cfg b) (e : Edit cfg b)
    (t : Turn) (a : Activation) (tail : Queue) :
    (e.resolveSupport t a tail).Premises := by
  simp only [resolveSupport]
  apply Plan.Premises.bind
  · unfold resolveOps
    split
    · apply (Plan.known_premises _ _).bind
      intro; trivial
    · exact Plan.Premises.fold _ _ _ (runOp_premises hb _ _)
  · rintro ⟨f, q⟩
    split
    · next mem =>
      apply (Plan.known_premises _ _).bind
      intro dst
      split
      · trivial
      · next valid =>
        have ne : dst ≠ .support := by intro eq; subst dst; contradiction
        apply (f.move_premises hb _ (Ne.symm ne) mem ne).bind
        intro; trivial
    · trivial

end NarutoCard.Edit
