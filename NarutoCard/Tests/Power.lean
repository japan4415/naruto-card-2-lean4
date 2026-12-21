import NarutoCard.Tests.Attack
import NarutoCard.Cards.Power
import NarutoCard.Effects.Power

namespace NarutoCard.Fixture
open Cards

/-- Supply a test color separately from the data transcribed in Cards. -/
def install (cfg : Config) (c : CardId) (n : CardNo) (d : CardDef) : Config :=
  { cfg with
    key := fun j => if j = c then ⟨n, d.revision⟩ else cfg.key j
    catalog := fun k => if k = n then some { d with colors := ["a"] } else cfg.catalog k }

def powerCfg (n : CardNo) (leader : CardDef) :=
  install (install demo (id1 0) n leader) (id1 7) "N-007" n007

def boost {cfg : Config} {b : Board} (e : Edit cfg b) (t : Turn) := do
  let (f, effect) ← e.activate t 0 [id1 2]
  match effect with
  | .boost n => f.strengthen t (id1 7) n
  | _ => Plan.missing "not a power effect"

def powered (n : CardNo) (leader : CardDef) (t : Turn) := do
  let a ← (Edit.begin (powerCfg n leader) board).summon t (id1 7)
  boost a t

#guard succeeds (powered "ST01-001" st01001 third) fun e =>
  (e.board .first).chakra.available == 4 && (e.read (id1 7)).bonus == 3 &&
  refused (e.activate third 0 [id1 3]) &&
  succeeds (e.finishTurn.activate third.next.next 0 [id1 3]) (fun _ => true)

#guard succeeds (powered "N-001" n001 third) fun e =>
  let again := match (e.activate third 0 [id1 3]).eval with
    | .unresolved _ => true
    | _ => false
  again && succeeds (e.declare third (id1 7) (id2 0)) fun pair =>
    succeeds (pair.1.resolve pair.2) fun f => (f.board .second).info.life == 15

#guard succeeds (powered "N-001" n001 third) fun e =>
  succeeds (e.enter third .second .hand (id2 8)) fun x =>
    succeeds ((x.rest (id2 8)).declare third (id1 7) (id2 8)) fun pair =>
      succeeds (pair.1.resolve pair.2) fun f =>
        (f.read (id2 8)).wounds == 11 && (f.board .second).zones .trash == [id2 8]

#guard succeeds (powered "N-001" n001 ⟨.first, 0⟩) fun e =>
  match (e.declare ⟨.first, 0⟩ (id1 7) (id2 0)).eval with
  | .unresolved _ => true
  | _ => false

end NarutoCard.Fixture
