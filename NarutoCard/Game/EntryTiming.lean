import NarutoCard.Game.PairCoverage

namespace NarutoCard

theorem Plan.covered_after_ok {α β : Type} {p : Plan α} {k : α → Plan β} {x : α}
    (ok : p.eval = .ok x) : (p.bind k).Covered ↔ (k x).Covered := by
  rw [covered_bind_iff]
  simp [ok, (eval_ok.mp ok).covered]

namespace Edit
variable {cfg : Config} {b : Board}

/-- A timing ruling is used only when the final card is actually
    deployed and its entry would require a further choice. -/
def EntryKnown (cfg : Config) (deck : List CardId) : SingleEntry → Prop
  | .named _ => True
  | .reveal => match deck with
    | [] => False
    | c :: xs => cfg.isKind c .ex = false → xs = [] →
        ((cfg.card c).bind CardDef.lockIfRevealed).isSome = true →
        cfg.rulings.loseDuringEffect.isSome = true

theorem singleEntry_covered_iff (hb : Board.OK cfg b) (e : Edit cfg b)
    (t : Turn) (effect : SingleEntry) :
    (e.singleEntry t effect).Covered ↔ EntryKnown cfg ((e.board t.actor).zones .deck) effect := by
  cases effect with
  | named => exact iff_of_true trivial trivial
  | reveal =>
    cases deck : (e.board t.actor).zones .deck with
    | nil => simp [EntryKnown, singleEntry, revealTop, deck, Bind.bind, Plan.bind, Plan.Covered]
    | cons c xs =>
      let h := e.info t.actor (fun i => { i with reveals := c :: i.reveals })
      have draw : (e.revealTop t.actor).eval = .ok (h, c) := by
        simp [revealTop, deck, h, Pure.pure, Plan.eval]
      simp only [singleEntry, Bind.bind, Plan.covered_after_ok draw, EntryKnown]
      cases kind : cfg.isKind c .ex with
      | true => simp [Pure.pure, Plan.Covered]
      | false =>
        have top : (h.board t.actor).zones .deck = c :: xs := by simp [h, info, Board.set, deck]
        obtain ⟨u, played⟩ := (enter_iff hb h t t.actor .deck c false).mpr
          ⟨by decide, by simp [top]⟩
        have left : (u.board t.actor).zones .deck = xs := by
          simp [(enter_effect played).2.2.1, top, Zones.transfer]
        simp only [Bool.false_eq_true, ↓reduceIte, Plan.covered_after_ok played, left]
        cases printed : (cfg.card c).bind CardDef.lockIfRevealed <;>
          cases xs <;> simp [onEntry, printed, Pure.pure, Plan.Covered]
        cases cfg.rulings.loseDuringEffect with
        | none => simp [Plan.known, Plan.bind, Plan.Covered]
        | some v => cases v <;> simp [Plan.known, Plan.bind, Plan.Covered]

end Edit
end NarutoCard
