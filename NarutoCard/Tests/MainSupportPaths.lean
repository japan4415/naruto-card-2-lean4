import NarutoCard.Tests.InitialPaths

namespace NarutoCard.Fixture.Paths

/-- Both players pass after a single activation. -/
def resolveOne (p : Seat) : List Input :=
  [.play p.other .pass, .play p .pass, .auto]

def activate (c : CardId) (picks targets : List CardId) : Input :=
  .play c.owner (.support { card := c, cost := picks, targets := targets })

private def red : Record := ⟨Integrated.cfg, setup, beginMain ++ [.play .first (.summon (id1 7))]⟩
private def blue : Record :=
  ⟨Integrated.cfg, order .second [id2 15], beginMain ++ [.play .second (.summon (id2 7))]⟩

/-- Moving a used support to trash is an explicit test hypothesis. -/
private def wipe (r : Record) : Record :=
  { r with config := { r.config with rulings := { spentDestination := some .trash } } }

def doubling : ExampleRun :=
  ⟨"N-002", red, activate (id1 8) [id1 3] [id1 7], resolveOne .first⟩

def inspection : ExampleRun :=
  ⟨"N-021", blue, activate (id2 15) [id2 2] [],
    resolveOne .second ++ [.play .second (.answer (.place true))]⟩

def mainSupports : List ExampleRun := [
  doubling,
  ⟨"N-004", wipe red, activate (id1 10) [id1 2, id1 3] [], resolveOne .first⟩,
  ⟨"N-015", wipe blue, activate (id2 10) [id2 2, id2 3] [], resolveOne .second⟩,
  inspection]

-- Both the normal deployment and the inspection choice are required in these runs.
#guard !({ doubling with prior := { red with inputs := beginMain } } : ExampleRun).check
#guard !({ inspection with rest := resolveOne .second } : ExampleRun).check

set_option maxHeartbeats 3000000 in
theorem mainSupports_checked : mainSupports.all ExampleRun.check = true := by decide +kernel

end NarutoCard.Fixture.Paths
