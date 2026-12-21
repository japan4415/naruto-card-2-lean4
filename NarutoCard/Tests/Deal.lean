import NarutoCard.Rules.Deal

open NarutoCard
private def a : CardId := ⟨.first, 7⟩
private def b : CardId := ⟨.first, 8⟩
private def r : Schedule := ⟨1, 2, true, 1, 2⟩
private def d : Deal := ⟨[b, a], some [a, b]⟩

example : d.Valid r [a, b] := by decide
example : d.zones 1 .hand = [a] ∧ d.zones 1 .deck = [b] := by decide
example : ¬d.Valid { r with redraw := false } [a, b] := by decide
example : ¬d.Valid { r with hand := 3 } [a, b] := by decide
example : ¬(Deal.mk [b, b] (some [a, b])).Valid r [a, b] := by decide
example : ¬(Deal.mk [a, b] (some [b])).Valid r [a, b] := by decide
