import NarutoCard.Tests.ExampleRun

namespace NarutoCard.Fixture.Paths

/-- Move selected individuals to the front of each opening order.
    Init checks that the result still permutes the complete deck. -/
def order (starter : Seat) (front : List CardId := []) : Setup :=
  ⟨starter, fun p =>
    let selected := front.filter (fun c => c.owner == p)
    ⟨selected ++ (demo.roster p).deck.filter (fun c => !selected.contains c), none⟩⟩

def beginMain : List Input := [.auto, .auto]

def turnEnd (p : Seat) : List Input := [.play p .endMain, .auto, .auto, .auto]

def basic : List ExampleRun := [
  ⟨"N-007", ⟨Integrated.cfg, setup, beginMain⟩, .play .first (.summon (id1 7)), []⟩,
  ⟨"SP-001", ⟨Integrated.cfg, setup, beginMain⟩, .play .first (.summon (id1 7)), []⟩,
  ⟨"N-019", ⟨Integrated.cfg, order .second [id2 13], beginMain⟩,
    .play .second (.summon (id2 13)), []⟩,
  ⟨"N-013", ⟨Integrated.cfg, order .second, beginMain⟩,
    .play .second (.summon (id2 8)), [.play .second (.answer (.card (id1 0)))]⟩,
  ⟨"N-001", ⟨Integrated.cfg, setup, beginMain ++ [.play .first (.summon (id1 7))]⟩,
    .play .first (.main 0 [id1 2] (some (id1 7))), []⟩,
  ⟨"N-012", ⟨Integrated.cfg, order .second, beginMain⟩,
    .play .second (.main 0 [] none), [.play .second (.answer (.card (id2 7)))]⟩]

set_option maxHeartbeats 3000000 in
theorem basic_checked : basic.all ExampleRun.check = true := by decide +kernel

/-- Preview leaders use the synthetic color and deck, under the demo schedule. -/
private def preview (n : CardNo) (before : List Input) (a : Action) (after : List Input) :
    ExampleRun :=
  let cfg := install demo (id1 0) n (sample n)
  ⟨n, ⟨cfg, setup, beginMain ++ before⟩, .play .first a, after⟩

def starters : List ExampleRun := [
  preview "ST01-001" [.play .first (.summon (id1 7))]
    (.main 0 [id1 2] (some (id1 7))) [],
  preview "ST02-001" [] (.main 0 [id1 2] none) [.play .first (.answer (.card (id1 7)))],
  preview "ST03-001" [.play .first (.summon (id1 7))] (.main 0 [id1 2] none)
    [.play .first (.summon (id1 8))]]

set_option maxHeartbeats 3000000 in
theorem starters_checked : starters.all ExampleRun.check = true := by decide +kernel

end NarutoCard.Fixture.Paths
