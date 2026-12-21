import NarutoCard.Tests.Support
import NarutoCard.Rules.Victory

namespace NarutoCard.Fixture

private def zero := (edit.info .second fun i => { i with life := 0 }).board
private def both := Edit.begin demo zero |>.info .first (fun i => { i with life := 0 })

#guard (adjudicate .demo zero (.phase .main)).eval == .ok (.won .first)
#guard (adjudicate .demo both.board (.phase .main)).eval == .unresolved "simultaneous defeat"
#guard succeeds (edit.draw .first 25) fun e =>
  (adjudicate .demo e.board (.phase .draw)).eval == .ok (.won .second) &&
  (adjudicate .retail e.board (.phase .draw)).eval == .unresolved "retail deck exhaustion"
#guard (window.pass {}).eval ==
  .ok (.window { window with priority := .first, passed := true })
#guard (({ window with priority := .first, passed := true } : Window).pass {}).eval ==
  .ok (.combat attack)

end NarutoCard.Fixture
