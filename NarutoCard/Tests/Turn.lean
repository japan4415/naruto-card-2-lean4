import NarutoCard.Rules.Turn

open NarutoCard

private def turn (n : Nat) : Turn := ⟨.second, n⟩
example : ((List.range 4).map fun i => ((turn i).actor, (turn i).personal)) =
    [(.second, 1), (.first, 1), (.second, 2), (.first, 2)] := by decide
example : Edition.demo.schedule.map (fun r => (List.range 4).map (fun i => r.drawCount (turn i)))
    = some [1, 2, 2, 2] := by decide
example : Edition.retail.schedule = none := by decide
