import NarutoCard.Game.SearchCoverage

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board}

/-- A failed identity test never reaches the shuffle decision. Number
    identity does not require either card to have a printed name. -/
def TwinKnown (cfg : Config) (src c : CardId) (z : Zone) : Prop :=
  let order := z = .deck → cfg.rulings.shuffleSearch.isSome = true
  match cfg.rulings.sameCard with
  | none => False
  | some .number => (cfg.key src).number = (cfg.key c).number → order
  | some .name => ∃ x y, (cfg.card src).bind CardDef.printedName = some x ∧
      (cfg.card c).bind CardDef.printedName = some y ∧ (x = y → order)

theorem twin_covered_iff (hb : Board.OK cfg b) (e : Edit cfg b)
    (t : Turn) (p : Seat) (src : CardId) (z : Zone) (c : CardId) (order : Option (List CardId)) :
    (e.answer t p (.twin src) (.search z c order)).Covered ↔
    (((z = .deck ∨ z = .trash) ∧ c ∈ (e.board p).zones z) → TwinKnown cfg src c z) := by
  simp only [answer, Plan.need, Bind.bind, Plan.bind, Plan.Covered]
  apply forall_congr'
  intro valid
  cases mode : cfg.rulings.sameCard with
  | none => simp [TwinKnown, mode, matchesCard, Plan.known, Bind.bind, Plan.bind, Plan.Covered]
  | some rule =>
    cases rule with
    | number =>
      simp [TwinKnown, mode, matchesCard, Plan.known, Bind.bind, Plan.bind, Pure.pure,
        Plan.Covered, search_finish_iff hb e t true order valid]
    | name =>
      cases left : (cfg.card src).bind CardDef.printedName <;>
        cases right : (cfg.card c).bind CardDef.printedName <;>
        simp [TwinKnown, mode, matchesCard, Plan.known, Plan.printed, Bind.bind, Plan.bind,
          Pure.pure, Plan.Covered, left, right, search_finish_iff hb e t true order valid]

end NarutoCard.Edit
