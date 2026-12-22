import NarutoCard.Game.EntryShuffle
import NarutoCard.Game.DeclarationCoverage

namespace NarutoCard.Edit
variable {cfg : Config} {b : Board} {e : Edit cfg b}
    {p : Seat} {t : Turn} {z : Zone} {c : CardId}

private theorem afterSearch_iff (f : Edit cfg b) (p : Seat) (z : Zone)
    (order : Option (List CardId)) :
    (afterSearch f p z order).Covered ↔
      (z = .deck → cfg.rulings.shuffleSearch.isSome = true) := by
  by_cases deck : z = .deck
  · cases opt : cfg.rulings.shuffleSearch with
    | none => simp [afterSearch, deck, opt, Plan.known, Bind.bind, Plan.bind, Plan.Covered]
    | some yes =>
      cases yes <;> cases order <;> simp [afterSearch, deck, opt, Plan.known, Bind.bind,
        Plan.bind, Plan.Covered, Plan.deny, Pure.pure, shuffle, Plan.need]
  · cases order <;> simp [afterSearch, deck, Bind.bind, Plan.bind, Plan.Covered,
      Plan.deny, Pure.pure]

theorem search_finish_iff (hb : Board.OK cfg b) (e : Edit cfg b)
    (t : Turn) (muted : Bool) (order : Option (List CardId))
    (valid : (z = .deck ∨ z = .trash) ∧ c ∈ (e.board p).zones z) :
    ((e.enter t p z c muted).bind fun g => afterSearch g p z order).Covered ↔
      (z = .deck → cfg.rulings.shuffleSearch.isSome = true) := by
  have ne : z ≠ .field := by rcases valid.1 with h | h <;> simp [h]
  obtain ⟨f, ok⟩ := (enter_iff hb e t p z c muted).mpr ⟨ne, valid.2⟩
  constructor
  · intro known
    exact (afterSearch_iff ..).mp (known.right (Plan.eval_ok.mp ok))
  · intro known
    exact (Plan.eval_ok.mp ok).covered.bind fun _ _ => (afterSearch_iff ..).mpr known

theorem named_covered_iff (hb : Board.OK cfg b) (e : Edit cfg b)
    (t : Turn) (p : Seat) (name : String) (z : Zone) (c : CardId) (order : Option (List CardId)) :
    (e.answer t p (.named name) (.search z c order)).Covered ↔
    (((z = .deck ∨ z = .trash) ∧ c ∈ (e.board p).zones z) →
      ∃ printed, (cfg.card c).bind CardDef.printedName = some printed ∧
        (printed = name → z = .deck → cfg.rulings.shuffleSearch.isSome = true)) := by
  simp only [answer, Plan.need, Bind.bind, Plan.bind, Plan.Covered]
  apply forall_congr'
  intro valid
  cases text : (cfg.card c).bind CardDef.printedName with
  | none => simp [Plan.printed, Plan.bind, Plan.Covered]
  | some n =>
    simp only [Plan.printed, Plan.bind, Plan.Covered, Pure.pure, Option.some.injEq, exists_eq_left']
    exact imp_congr_right (fun _ => search_finish_iff hb e t false order valid)

end NarutoCard.Edit
