import NarutoCard.Tests.Resolve
import NarutoCard.Cards.Registry

namespace NarutoCard.Fixture
open Cards

private def field (n : CardNo) (d : CardDef) (victim : CardDef) := do
  let cfg := install (install demo (id2 7) n d) (id1 7) "victim" victim
  let e := Edit.begin { cfg with rulings := { spentDestination := some .trash } } board
  let f ← e.enter third .first .hand (id1 7)
  let g ← f.enter third .second .hand (id2 8)
  g.setSupport .second (id2 7)

private def defend (n : CardNo) (d victim : CardDef) := do
  let e ← field n d victim
  let (f, w) ← e.respond third window { reply with targets := [id1 7] }
  let [a] := w.pending | Plan.deny "unexpected window"
  f.resolveSupport third a ⟨some attack, []⟩

#guard refused (defend "N-010" n010 n003)
#guard succeeds (defend "N-010" n010 n007) fun x =>
  x.1.events == [.ko [id1 7]] &&
  (x.1.board .first).zones .trash == [id1 7] && (x.1.board .second).zones .field == [id2 8]
#guard succeeds (defend "N-020" n020 n003) fun x =>
  x.1.events.isEmpty &&
  ((x.1.board .first).zones .hand).head? == some (id1 7) && (x.1.board .first).zones .trash == []

#guard succeeds (field "N-015" wipe n003) fun e =>
  let own : Window := ⟨none, .second, false, []⟩
  succeeds (e.respond third.next own { reply with cost := [id2 2, id2 3] }) fun x =>
    match x.2.pending with
    | [a] => succeeds (x.1.resolveSupport third.next a ⟨none, []⟩) fun y =>
      (y.1.board .first).zones .field == [] && (y.1.board .second).zones .field == [] &&
      (y.1.board .second).info.life == 17
    | _ => false

#guard succeeds (field "N-004" wipe n003) fun e =>
  succeeds (e.move .first .hand .trash (id1 8)) fun f =>
    succeeds (f.enter third .first .hand (id1 9)) fun g =>
      g.koAll.events == [.ko [id1 9, id1 7, id2 8]] &&
      (g.koAll.board .first).zones .trash == [id1 7, id1 9, id1 8] &&
      (g.koAll.board .second).zones .trash == [id2 8] &&
      (g.koAll.board .second).zones .support == [id2 7]

#guard edit.koAll.events.isEmpty

end NarutoCard.Fixture
