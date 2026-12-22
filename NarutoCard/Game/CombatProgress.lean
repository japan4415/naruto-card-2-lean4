import NarutoCard.Game.Premises
import NarutoCard.Rules.Attack

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board}

theorem offense_premises (e : Edit cfg b) (c : CardId) : (e.offense c).Premises := by
  apply (Plan.printed_premises _ _).bind
  intro a
  dsimp only
  split
  · trivial
  split
  · trivial
  apply (Plan.known_premises _ _).bind
  intro; trivial

theorem haste_premises (e : Edit cfg b) (c : CardId) : (e.haste c).Premises := by
  unfold haste
  split
  · trivial
  apply (Plan.printed_premises _ _).bind
  intro d
  split
  · trivial
  · trivial
  · apply (e.offense_premises c).bind
    intro; trivial

theorem hit_premises (hb : Board.OK cfg b) (e : Edit cfg b) (c : CardId) (d : Nat)
    (mem : c ∈ (e.board c.owner).zones .field) : (e.hit c d).Premises := by
  apply (Plan.printed_premises _ _).bind
  intro hp
  dsimp only
  split
  · unfold knockOut
    apply move_premises hb _ _ (by decide) _ (by decide)
    simpa [note, status, info, Board.set] using mem
  · trivial

private theorem damage_premises (hb : Board.OK cfg b) (e : Edit cfg b) (src dst : CardId)
    (present : e.present dst.owner dst = true) :
    (e.applyDamage src dst).Premises := by
  unfold applyDamage
  split
  · apply (Plan.printed_premises _ _).bind
    intro; trivial
  · next ne =>
    apply (e.offense_premises src).bind
    intro a
    apply hit_premises hb
    simpa [Edit.present, ne] using present

theorem resolve_premises (hb : Board.OK cfg b) (e : Edit cfg b) (a : Attack) :
    (e.resolve a).Premises := by
  simp only [resolve]
  split
  · trivial
  split
  · trivial
  · next valid =>
    simp at valid
    have h := damage_premises hb e a.source.id a.target.id valid.1.1.2
    split
    · apply (e.haste_premises _).bind
      intro rush
      split
      · trivial
      · exact h
    · exact h

end NarutoCard.Edit
