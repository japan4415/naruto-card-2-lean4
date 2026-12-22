import NarutoCard.Tests.Reveal
import NarutoCard.Tests.Replay

namespace NarutoCard.Fixture

/-- Local examples under the demo turn schedule. Card colors and the
    remaining deck are synthetic, not official starter deck compositions. -/
structure Scenario where
  number : CardNo
  cfg : Config
  state : GameState
  input : Input

def Scenario.enabled (x : Scenario) :=
  Covered x.cfg x.state x.input ∧ ∃ t, Step x.cfg x.state x.input t

theorem witness {x : Scenario} {t : GameState}
    (ok : step x.cfg x.state x.input = .ok t) : x.enabled :=
  ⟨(step_sound ok).covered, t, step_sound ok⟩

private def put (e : Edit demo board) (c : CardId) (dst : Zone) : Edit demo board :=
  match (e.move c.owner .hand dst c).eval with
  | .ok f => f
  | _ => e

private def units :=
  let a := put edit (id1 8) .field
  let b := put a (id1 9) .field
  (b.addPower (id1 8) 7).addPower (id1 9) 7

private def own (n : CardNo) (a : Action) (slot := 7) : Scenario :=
  ⟨n, install demo (id1 slot) n (sample n), { mainState with board := units.board },
    .play .first a⟩

private def putSupport (b : Board) (c : CardId) : Board :=
  let s := b c.owner
  b.set c.owner { s with zones := s.zones.transfer .hand .support c }

private def defendWith (n : CardNo) (cost targets : List CardId) : Scenario :=
  let e := units.rest (id1 8)
  let w := { window with attack := some { attack with source := ⟨id1 8, 0⟩ } }
  ⟨n, install demo (id2 7) n (sample n), ⟨putSupport e.board (id2 7), third, .window w⟩,
    .play .second (.support ⟨id2 7, cost, targets, none⟩)⟩

private def counterWith (n : CardNo) : Scenario :=
  let cfg := install (install demo (id2 7) "N-008" Cards.n008) (id1 7) n (sample n)
  let a : Activation := ⟨0, reply, [], [.deploy, .stop], false⟩
  let w := { window with priority := Seat.first, pending := [a] }
  let active := edit.rest (id1 0)
  let e := match (active.pay .second 1 [id2 2]).eval with
    | .ok f => f
    | _ => active
  ⟨n, cfg, ⟨putSupport e.board (id2 7), third, .window w⟩,
    .play .first (.support ⟨id1 7, [id1 2], [], some 0⟩)⟩

def examples : List Scenario := [
  own "N-001" (.main 0 [id1 2] (some (id1 8))) 0,
  own "N-002" (.support ⟨id1 7, [id1 2], [id1 8], none⟩),
  own "N-003" (.ex (id1 7) (id1 8) (id1 9)),
  own "N-004" (.support ⟨id1 7, [id1 2, id1 3], [], none⟩),
  own "N-005" (.singleEX (id1 7) (id1 8)),
  defendWith "N-006" [id2 2, id2 3] [id1 8],
  own "N-007" (.summon (id1 7)),
  defendWith "N-008" [id2 2] [],
  counterWith "N-009",
  defendWith "N-010" [id2 2] [id1 8],
  own "N-012" (.main 0 [] none) 0,
  own "N-013" (.summon (id1 7)),
  own "N-014" (.ex (id1 7) (id1 8) (id1 9)),
  own "N-015" (.support ⟨id1 7, [id1 2, id1 3], [], none⟩),
  counterWith "N-016",
  defendWith "N-017" [id2 2, id2 3] [id1 8],
  defendWith "N-018" [id2 2] [],
  own "N-019" (.summon (id1 7)),
  defendWith "N-020" [id2 2] [id1 8],
  defendWith "N-021" [id2 2] [],
  own "N-022" (.singleEX (id1 7) (id1 8)),
  own "ST01-001" (.main 0 [id1 2] (some (id1 8))) 0,
  own "ST02-001" (.main 0 [id1 2] none) 0,
  { (own "ST03-001" (.main 0 [id1 2] none) 0) with
    state := { mainState with board := (edit.rest (id1 1)).board } },
  own "SP-001" (.summon (id1 7)) 1]

local instance (cfg : Config) (s : PlayerState) (p : Seat) : Decidable (s.OK cfg p) := by
  unfold PlayerState.OK Chakra.Valid
  infer_instance

private def verify (x : Scenario) :=
  decide ((x.state.board .first).OK x.cfg .first) &&
    decide ((x.state.board .second).OK x.cfg .second) &&
    x.state.control.valid x.cfg x.state.turn x.state.board

theorem verify_spec (x : Scenario) : verify x = true ↔ WellFormed x.cfg x.state := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, WellFormed, Board.OK]
  exact ⟨fun ⟨⟨a, b⟩, tag⟩ => ⟨fun | .first => a | .second => b, tag⟩,
    fun ⟨both, tag⟩ => ⟨⟨both .first, both .second⟩, tag⟩⟩

set_option maxHeartbeats 2400000 in
private theorem verified : examples.all verify = true := by decide +kernel

theorem examples_wf {x : Scenario} (h : x ∈ examples) : WellFormed x.cfg x.state :=
  (verify_spec x).mp (List.all_eq_true.mp verified x h)

theorem examples_match : examples.map Scenario.number = Cards.observed.map Cards.Entry.number :=
  rfl

set_option maxHeartbeats 2000000 in
theorem examples_enabled : ∀ x ∈ examples, Scenario.enabled x := by
  simp only [examples, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  repeat' first | exact witness rfl | constructor

/-- The individual used by the input, including the deployment slot for
    a normal summon. A label or an unrelated card in the deck is insufficient. -/
def Scenario.sources (x : Scenario) : List CardId :=
  match x.input with
  | .play p (.main ..) => [(x.cfg.roster p).leader]
  | .play p (.summon c) => [c, (x.cfg.roster p).summon]
  | .play _ (.ex c ..) | .play _ (.singleEX c _) => [c]
  | .play _ (.support a) => [a.card]
  | _ => []

/-- Only color is normalized by the test deck builder. -/
def Scenario.usesRegistered (x : Scenario) : Prop :=
  ∃ d, Cards.lookup x.number = some d ∧
    ∃ c ∈ x.sources, x.cfg.key c = ⟨x.number, d.revision⟩ ∧
      x.cfg.card c = some { d with colors := ["a"] }

set_option maxHeartbeats 2000000 in
theorem examples_use_registered : ∀ x ∈ examples, Scenario.usesRegistered x := by
  simp only [examples, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  repeat' first
    | exact ⟨_, rfl, _, .head _, rfl, rfl⟩
    | exact ⟨_, rfl, _, .tail _ (.head _), rfl, rfl⟩
    | apply And.intro

theorem registered_enabled {n : CardNo} (h : n ∈ Cards.observed.map Cards.Entry.number) :
    ∃ x ∈ examples, x.number = n ∧ x.usesRegistered ∧ x.enabled := by
  rw [← examples_match] at h
  obtain ⟨x, hx, eq⟩ := List.mem_map.mp h
  exact ⟨x, hx, eq, examples_use_registered x hx, examples_enabled x hx⟩

/-- A concrete, well-formed instance for every registered number.
    No reachability or universal coverage claim about these local fixtures. -/
theorem registered_step {n : CardNo} (h : n ∈ Cards.observed.map Cards.Entry.number) :
    ∃ x ∈ examples, x.number = n ∧ x.usesRegistered ∧ WellFormed x.cfg x.state ∧
      Covered x.cfg x.state x.input ∧ ∃ t, Step x.cfg x.state x.input t ∧ WellFormed x.cfg t := by
  obtain ⟨x, hx, name, used, covered, t, st⟩ := registered_enabled h
  have wf := examples_wf hx
  exact ⟨x, hx, name, used, wf, covered, t, st, step_preserves wf st⟩

end NarutoCard.Fixture
