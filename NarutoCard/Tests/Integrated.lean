import NarutoCard.Tests.Replay
import NarutoCard.Cards.Registry

namespace NarutoCard.Fixture.Integrated

/-- Artificial multiplicities. The photos do not specify an actual distribution.
    Only the chakra slot is synthetic. SP-001 is the summon slot for both sides. -/
private def numbers : Seat → List CardNo
  | .first => ["N-007", "N-002", "N-003", "N-004", "N-005", "N-006", "N-008", "N-009", "N-010"]
  | .second => ["N-018", "N-013", "N-014", "N-015", "N-016", "N-017", "N-019", "N-020",
                "N-021", "N-022"]

private def number (c : CardId) : CardNo :=
  match c.serial with
  | 0 => if c.owner = .first then "N-001" else "N-012"
  | 1 => "SP-001"
  | n =>
    if n < 7 then "test-chakra"
    else
      let ns := numbers c.owner
      ns[(n - 7) % ns.length]?.getD "missing"

private def cfg : Config :=
  { demo with
    catalogVersion := "observed-2026-12/fixture"
    catalog := fun n => if n = "test-chakra" then
      some { revision := "test", kind := .chakra } else Cards.lookup n
    key := fun c => ⟨number c, if number c = "test-chakra" then "test" else "demo-2026-12"⟩
    rulings := { defenderFirst := some true } }

private def beforeResponse : List Input := [
  .auto, .auto, .play .first .endMain, .auto,
  .auto, .auto, .play .second (.set (id2 7)), .play .second .endMain, .auto,
  .auto, .auto, .play .first (.summon (id1 7)),
  .play .first (.main 0 [id1 2] (some (id1 7))),
  .play .first (.attack (id1 7) (id2 0)), .auto]

private def inputs := beforeResponse ++ [
  .play .second (.support ⟨id2 7, [id2 2], [], none⟩),
  .play .first .pass, .play .second .pass, .auto, .auto]

#guard ok (Record.mk cfg setup inputs).run fun s =>
  s.turn == third && s.control == .phase .main &&
  (s.board .first).zones .field == [id1 7] && (s.board .second).zones .field == [id2 7] &&
  (s.board .first).chakra.available == 4 && (s.board .second).chakra.available == 4 &&
  (s.board .second).info.life == 17

#guard ok (Record.mk cfg setup (beforeResponse ++ [.play .second .pass,
    .play .first .pass, .auto])).run fun s =>
  (s.board .second).info.life == 15 && (s.board .second).chakra.available == 5

#guard match (Record.mk { cfg with rulings := {} } setup inputs).run with
  | .unresolved "first response" => true
  | _ => false

-- The same leader boost grants haste to N-007 in either seat order.
private def firstRush (starts : Bool) (allow : Option Bool) (boost : Bool) : Record :=
  let start := if starts then Seat.first else Seat.second
  let wait : List Input := if starts then [] else [.auto, .auto, .play .second .endMain, .auto]
  let power : List Input :=
    if boost then [.play .first (.main 0 [id1 2] (some (id1 7)))] else []
  ⟨{ cfg with rulings := { firstHaste := allow } }, { setup with starter := start },
    wait ++ [.auto, .auto, .play .first (.summon (id1 7))] ++ power ++
      [.play .first (.attack (id1 7) (id2 0))]⟩

private def rushCases (starts : Bool) : Bool :=
  let accepted := ok (firstRush starts (some true) true).run fun s =>
    s.turn.personal == 1 && ((s.board .first).info.status (id1 7)).orientation == .rested &&
    s.control == .declared ⟨⟨id1 7, 1⟩, ⟨id2 0, 0⟩, true, false⟩
  match (firstRush starts none true).run, (firstRush starts (some false) true).run,
    (firstRush starts (some true) false).run with
  | .unresolved "first attack with haste", .illegal "first turn", .illegal "entered this turn" =>
    accepted
  | _, _, _ => false

#guard rushCases true
#guard rushCases false

end NarutoCard.Fixture.Integrated
