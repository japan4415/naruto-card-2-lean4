import NarutoCard.Tests.MainSupportPaths

namespace NarutoCard.Fixture.Paths

/-- Set the support on defense. The attacker first attacks with a
    character so it is rested when the leader declares the next attack. -/
def twoAttacks (c a : CardId) (extra : List CardId := [])
    (attackFirst : Bool := true) : Record :=
  let p := a.owner
  let q := c.owner
  let leader := (Integrated.cfg.roster p).leader
  let target := (Integrated.cfg.roster q).leader
  let cfg := { Integrated.cfg with
    rulings := { defenderFirst := some true, spentDestination := some .trash } }
  let first : List Input := if attackFirst then
    [.play p (.attack a target), .auto, .play q .pass, .play p .pass, .auto] else []
  ⟨cfg, order p (c :: a :: extra), beginMain ++ [.play p (.summon a)] ++ turnEnd p ++
    [.play q (.set c)] ++ turnEnd q ++
    first ++ [.play p (.attack leader target), .auto]⟩

private def guardWith (n : CardNo) (c a : CardId) (cost targets : List CardId) : ExampleRun :=
  ⟨n, twoAttacks c a, activate c cost targets, resolveOne c.owner ++ [.auto]⟩

def stop := guardWith "N-008" (id1 13) (id2 13) [id1 2] []
def heal := guardWith "N-018" (id2 7) (id1 7) [id2 2] []
private def redKO := guardWith "N-006" (id1 12) (id2 13) [id1 2, id1 3] [id2 13]
private def blueKO := guardWith "N-017" (id2 12) (id1 7) [id2 2, id2 3] [id1 7]
private def ordinaryKO := guardWith "N-010" (id1 15) (id2 13) [id1 2] [id2 13]
private def bounce := guardWith "N-020" (id2 14) (id1 7) [id2 2] [id1 7]

def defenses := [stop, heal, redKO, blueKO, ordinaryKO, bounce]

-- Skip the character's attack. The leader still attacks but the
-- active character no longer qualifies as a rested target.
#guard
  let start := twoAttacks (id1 12) (id2 13) (attackFirst := false)
  match ({ redKO with prior := start } : ExampleRun).result with
  | .illegal "rested character targets" => true
  | _ => false

#guard ok stop.result fun s =>
  (s.board .first).zones .field == [id1 13] && (s.board .first).info.life == 14
#guard ok heal.result fun s =>
  (s.board .second).zones .field == [id2 7] && (s.board .second).info.life == 16
#guard [redKO, ordinaryKO].all fun x =>
  ok x.result fun s => (s.board .second).zones .trash == [id2 13]
#guard ok blueKO.result fun s => (s.board .first).zones .trash == [id1 7]
#guard ok bounce.result fun s => ((s.board .first).zones .hand).head? == some (id1 7)

set_option maxHeartbeats 5000000 in
theorem defenses_checked : defenses.all ExampleRun.check = true := by decide +kernel

end NarutoCard.Fixture.Paths
