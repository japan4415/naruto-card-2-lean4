import NarutoCard.Model.Zones

open NarutoCard NarutoCard.Zones

private def a : CardId := ⟨.first, 0⟩
private def b : CardId := ⟨.first, 1⟩
private def other : CardId := ⟨.second, 0⟩
private def z := put (put (fun _ => []) .deck [a, b]) .hand [other]

example : (move z .deck .hand b).map ids = some [a, b, other] := by decide
example : (move z .deck .hand other).isNone := by decide
example : (move z .hand .hand other).isNone := by decide
example : (shuffle z [b, a]).map ids = some [b, a, other] := by decide
example : (shuffle z [a, a]).isNone := by decide
example : (shuffle z [a, other]).isNone := by decide
