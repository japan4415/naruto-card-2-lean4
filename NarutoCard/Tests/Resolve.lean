import NarutoCard.Effects.Resolve
import NarutoCard.Tests.Support

namespace NarutoCard.Fixture
open Cards

def respondOnce (n : CardNo) (d : CardDef) := do
  let e ← (support n d).setSupport .second (id2 7)
  let (f, w) ← e.respond third window reply
  let q ← w.close {}
  let a :: xs := q.pending | Plan.deny "missing activation"
  f.resolveSupport third a { q with pending := xs }

#guard succeeds (respondOnce "N-008" n008) fun x =>
  (x.1.board .second).zones .field == [id2 7] &&
  x.1.events == [.stopped attack] && x.2.attack == some { attack with stopped := true } &&
  (x.1.board .second).info.life == 17
#guard succeeds (respondOnce "N-018" n018) fun x =>
  (x.1.board .second).zones .field == [id2 7] &&
  x.1.events.isEmpty && x.2.attack == some attack && (x.1.board .second).info.life == 19

private def counterCfg (rules : Rulings) : Config :=
  { install (install demo (id2 7) "N-006" n006) (id1 8) "N-016" n016 with rulings := rules }

private def counter (rules : Rulings) := do
  let e := Edit.begin (counterCfg rules) board
  let f ← e.enter third .first .hand (id1 7)
  let g ← (f.rest (id1 7)).setSupport .second (id2 7)
  let (h, w) ← g.respond third window { reply with cost := [id2 2, id2 3], targets := [id1 7] }
  let (i, v) ← h.respond third w { card := id1 8, cost := [id1 2], against := some 0 }
  let q ← v.close rules
  let a :: rest := q.pending | Plan.deny "missing first"
  let (j, u) ← i.resolveSupport third a { q with pending := rest }
  let b :: xs := u.pending | Plan.deny "missing second"
  j.resolveSupport third b { u with pending := xs }

private def hypothesis : Rulings := { newestFirst := some true, spentDestination := some .trash }
#guard match (counter {}).eval with
  | .unresolved "multiple support resolution order" => true
  | _ => false
#guard match (counter hypothesis).eval with
  | .unresolved "refund negated payment" => true
  | _ => false
#guard succeeds (counter { hypothesis with refundNegated := some false }) fun x =>
  (x.1.board .first).zones .field == [id1 7] && (x.1.board .first).info.life == 14 &&
  (x.1.board .second).chakra.available == 3 && x.2.pending.isEmpty &&
  x.1.events == [.negated 1 0] &&
  (x.1.board .second).zones .support == [] && (x.1.board .second).zones .trash == [id2 7]
#guard succeeds (counter { hypothesis with refundNegated := some true }) fun x =>
  (x.1.board .second).chakra.available == 5 &&
  x.1.events == [.negated 1 0] &&
  (x.1.board .second).zones .support == [] && (x.1.board .second).zones .trash == [id2 7]

#guard succeeds (counter { hypothesis with
    refundNegated := some true, spentDestination := some .exile }) fun x =>
  (x.1.board .second).zones .exile == [id2 7] && (x.1.board .first).zones .exile == [id1 8]

private def withoutCounter (targets : List CardId) (two := false) := do
  let e := Edit.begin (counterCfg hypothesis) board
  let base ← if two then e.enter third .second .hand (id2 8) else pure e
  let f ← base.enter third .first .hand (id1 7)
  let g ← (f.rest (id1 7)).setSupport .second (id2 7)
  let (h, w) ← (if two then g.rest (id2 8) else g).respond third window
    { reply with cost := [id2 2, id2 3], targets := targets }
  let [a] := w.pending | Plan.deny "one activation expected"
  h.resolveSupport third a ⟨w.attack, []⟩

#guard refused (withoutCounter [id1 7, id1 7])
#guard succeeds (withoutCounter []) fun x => x.1.events.isEmpty
#guard succeeds (withoutCounter [id1 7]) fun x =>
  x.1.events == [.ko [id1 7]] &&
  (x.1.board .first).zones .field == [] && (x.1.board .first).zones .trash == [id1 7]

#guard succeeds (withoutCounter [id1 7, id2 8] true) fun x =>
  x.1.events == [.ko [id1 7, id2 8]] &&
  (x.1.board .first).zones .field == [] && (x.1.board .second).zones .field == []

private def pendingDeployment : Activation := ⟨0, reply, [], [.deploy], false⟩

#guard succeeds (Edit.runOp third pendingDeployment
    (edit, ⟨some { attack with stopped := true }, []⟩) .stop) fun x =>
  x.1.events.isEmpty

-- Two pending activations. Only the one named by its serial is negated.
#guard
  let x := pendingDeployment
  let y := { x with serial := 1, reply := { reply with card := id2 8 } }
  let a := { x with serial := 2, reply := { reply with card := id1 8, against := some 1 } }
  succeeds (Edit.runOp third a (edit, ⟨some attack, [y, x]⟩) .negate) fun (e, q) =>
    e.events == [.negated 2 1] && q.attack == some attack &&
    q.pending == [{ y with negated := true }, x]

-- A support that departed before resolution must never be treated as
-- a new illegal player input, or as a fresh card with the same number.
#guard match (edit.resolveSupport third pendingDeployment ⟨some attack, []⟩).eval with
  | .unresolved "support departed" => true
  | _ => false

private def noDestination : Config :=
  { counterCfg {} with rulings := { refundNegated := some false } }
#guard succeeds ((Edit.begin noDestination board).setSupport .second (id2 7)) fun e =>
  let a := { pendingDeployment with negated := true }
  match (e.resolveSupport third a ⟨some attack, []⟩).eval with
  | .unresolved "spent support destination" => true
  | _ => false

end NarutoCard.Fixture
