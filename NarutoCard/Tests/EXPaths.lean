import NarutoCard.Tests.MainSupportPaths

namespace NarutoCard.Fixture.Paths

/-- For these two searches, identify a copy by number and leave the
    remaining deck in order. These choices are not official rulings. -/
private def searchConfig : Config :=
  { Integrated.cfg with rulings := { sameCard := some .number, shuffleSearch := some false } }

private def boost (c : CardId) : Input := .play .first (.main 0 [id1 2] (some c))

-- Two different N-007 individuals enter on successive personal turns.
-- N-001 adds 3 to one, N-002 doubles the other. Only then can both pay for N-003.
private def pair : Record :=
  ⟨searchConfig, order .first [id1 16],
    beginMain ++ [.play .first (.summon (id1 7))] ++ turnEnd .first ++ turnEnd .second ++
    [.play .first (.summon (id1 16)), boost (id1 16), doubling.action] ++ doubling.rest⟩

private def twin : ExampleRun :=
  ⟨"N-003", pair, .play .first (.ex (id1 9) (id1 7) (id1 16)),
    [.play .first (.answer (.search .deck (id1 18) none))]⟩

private def named : ExampleRun :=
  ⟨"N-005", ⟨searchConfig, setup, beginMain ++ [.play .first (.summon (id1 7)), boost (id1 7)]⟩,
    .play .first (.singleEX (id1 11) (id1 7)), [.play .first (.answer (.search .deck (id1 21) none))]⟩

private def block : ExampleRun :=
  let prior := inspection.prior
  ⟨"N-014", { prior with inputs := prior.inputs ++ [inspection.action] ++ inspection.rest },
    .play .second (.ex (id2 9) (id2 7) (id2 15)), [.play .second (.answer (.card (id1 0)))]⟩

private def reveal : ExampleRun :=
  ⟨"N-022", ⟨Integrated.cfg, order .second [id2 16],
    beginMain ++ [.play .second (.summon (id2 7))]⟩, .play .second (.singleEX (id2 16) (id2 7)), []⟩

def exPaths := [twin, named, block, reveal]

#guard ok pair.run fun s =>
  let e := Edit.begin pair.config s.board
  (e.offense (id1 7)).eval == .ok ⟨2, 16⟩ && (e.offense (id1 16)).eval == .ok ⟨2, 11⟩

-- Dropping just the leader boost leaves one payment at power 8.
#guard
  let weak := { pair with inputs := pair.inputs.erase (boost (id1 16)) }
  match ({ twin with prior := weak } : ExampleRun).result with
  | .illegal "insufficient power" => true
  | _ => false

#guard ok twin.result fun s =>
  (s.board .first).zones .field == [id1 18, id1 9, id1 8] &&
  ((s.board .first).info.status (id1 18)).muted
#guard ok named.result fun s =>
  (s.board .first).zones .field == [id1 21, id1 11] &&
  !((s.board .first).info.status (id1 21)).muted
#guard ok block.result fun s =>
  ((s.board .first).info.status (id1 0)).blockedTurn == some s.turn.next.number
#guard ok reveal.result fun s =>
  (s.board .second).info.reveals == [id2 12] &&
  (s.board .second).zones .field == [id2 12, id2 16]

set_option maxHeartbeats 3000000 in
theorem exPaths_checked : exPaths.all ExampleRun.check = true := by decide +kernel

end NarutoCard.Fixture.Paths
