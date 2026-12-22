import NarutoCard.Tests.Reveal

namespace NarutoCard.Fixture

private def single (n top : CardNo) (extra : Nat) := do
  let cfg := install (install demo (id1 8) n (sample n)) (id1 12) top (sample top)
  let e := Edit.begin { cfg with rulings := { shuffleSearch := some false } } board
  let f ← e.summon third (id1 7)
  (f.addPower (id1 7) extra).playSingle third (id1 8) (id1 7)

#guard refused (single "N-005" "N-006" 6)
#guard refused (single "N-003" "N-006" 7)
#guard succeeds (single "N-005" "N-006" 7) fun x =>
  x.1.events == [.exCost [id1 7]] && x.2 == .choose .first (.named "自来也") &&
  succeeds (x.1.answer third .first (.named "自来也") (.search .deck (id1 12) none)) fun f =>
    (f.board .first).zones .field == [id1 12, id1 8] &&
    (f.board .first).zones .trash == [id1 7] && !(f.read (id1 12)).muted
#guard succeeds (single "N-005" "N-007" 7) fun x =>
  refused (x.1.answer third .first (.named "自来也") (.search .deck (id1 12) none))
#guard succeeds (single "N-022" "N-014" 0) fun x =>
  (x.1.board .first).info.reveals == [id1 12] && (x.1.board .first).zones .field == [id1 8] &&
  ((x.1.board .first).zones .deck).head? == some (id1 12)
#guard succeeds (single "N-022" "N-013" 0) fun x =>
  (x.1.board .first).zones .field == [id1 12, id1 8] &&
  x.2 == .choose .first (.conditionalBlock "うちは一族")

end NarutoCard.Fixture
