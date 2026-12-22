module
meta import Vir.Attributes
public import Lean.Data.Json
public import NarutoCard.Game.Replay

public section
namespace Audit
open NarutoCard
open Lean (Json toJson fromJson?)

-- These codecs include private state. Only the separate test program imports them.
deriving instance Lean.ToJson, Lean.FromJson for Seat
deriving instance Lean.ToJson, Lean.FromJson for CardId
deriving instance Lean.ToJson, Lean.FromJson for Zone
deriving instance Lean.ToJson, Lean.FromJson for CardKey
deriving instance Lean.ToJson, Lean.FromJson for Kind
deriving instance Lean.ToJson, Lean.FromJson for AttackEffect
deriving instance Lean.ToJson, Lean.FromJson for Frequency
deriving instance Lean.ToJson, Lean.FromJson for Destination
deriving instance Lean.ToJson, Lean.FromJson for MainEffect
deriving instance Lean.ToJson, Lean.FromJson for Ability
deriving instance Lean.ToJson, Lean.FromJson for EntryEffect
deriving instance Lean.ToJson, Lean.FromJson for EXCondition
deriving instance Lean.ToJson, Lean.FromJson for SingleEntry
deriving instance Lean.ToJson, Lean.FromJson for IdentityRule
deriving instance Lean.ToJson, Lean.FromJson for Timing
deriving instance Lean.ToJson, Lean.FromJson for Op
deriving instance Lean.ToJson, Lean.FromJson for Targets
deriving instance Lean.ToJson, Lean.FromJson for Support
deriving instance Lean.ToJson, Lean.FromJson for Offense
deriving instance Lean.ToJson, Lean.FromJson for CardDef
deriving instance Lean.ToJson, Lean.FromJson for Roster
deriving instance Lean.ToJson, Lean.FromJson for Edition
deriving instance Lean.ToJson, Lean.FromJson for Rulings
deriving instance Lean.ToJson, Lean.FromJson for Deal
deriving instance Lean.ToJson, Lean.FromJson for Reply
deriving instance Lean.ToJson, Lean.FromJson for Answer
deriving instance Lean.ToJson, Lean.FromJson for Action
deriving instance Lean.ToJson, Lean.FromJson for Input

deriving instance Lean.ToJson for Orientation
deriving instance Lean.ToJson for Reference
deriving instance Lean.ToJson for Attack
deriving instance Lean.ToJson for Activation
deriving instance Lean.ToJson for Queue
deriving instance Lean.ToJson for Window
deriving instance Lean.ToJson for Request
deriving instance Lean.ToJson for Phase
deriving instance Lean.ToJson for Control
deriving instance Lean.ToJson for Status
deriving instance Lean.ToJson for Event

structure Sample where
  edition : Edition
  ruling : Rulings
  rosters : Roster × Roster
  keys : List (CardId × CardKey)
  catalog : List (CardNo × CardDef)
  starter : Seat
  deals : Deal × Deal
  inputs : List Input
  deriving Lean.ToJson, Lean.FromJson

def sample (r : Record) : Sample :=
  let cfg := r.config
  let keys := ((cfg.roster .first).all ++ (cfg.roster .second).all).map (fun c => (c, cfg.key c))
  let numbers := (keys.map (fun (_,k) => k.number)).eraseDups
  let catalog := numbers.filterMap (fun n => (cfg.catalog n).map (n, ·))
  ⟨cfg.edition, cfg.rulings, (cfg.roster .first, cfg.roster .second), keys, catalog,
    r.setup.starter, (r.setup.deal .first, r.setup.deal .second), r.inputs⟩

def bySeat {α : Type} (pair : α × α) : Seat → α
  | .first => pair.1
  | .second => pair.2

def restore (d : Sample) : Record :=
  let cfg : Config := {
    edition := d.edition, rulings := d.ruling, roster := bySeat d.rosters
    catalogVersion := "audit"
    key := fun c => (d.keys.lookup c).getD ⟨"", ""⟩
    catalog := fun n => d.catalog.lookup n }
  ⟨cfg, ⟨d.starter, bySeat d.deals⟩, d.inputs⟩

def snapshot (cfg : Config) (s : GameState) (events : List Event) : Json :=
  let side := fun p =>
    let b := s.board p
    let zones := [Zone.deck,.hand,.field,.support,.trash,.exile].map b.zones
    Json.arr #[toJson zones, toJson b.info.life, toJson b.info.reveals,
      toJson b.chakra.slots, toJson b.chakra.spent, toJson ((cfg.roster p).all.map b.info.status)]
  .arr #[toJson s.turn.number, toJson s.turn.actor, toJson s.control,
    side .first, side .second, toJson events]

def run (r : Record) : String := Id.run do
  let .ok start := init r.config r.setup | return "invalid setup"
  let mut s := start
  let mut frames := #[snapshot r.config s []]
  for input in r.inputs do
    match stepWithEvents r.config s input with
    | .ok (next, events) =>
      s := next
      frames := frames.push (snapshot r.config s events)
    | .illegal reason => return (Json.arr (frames.push (.str ("illegal:" ++ reason)))).compress
    | .unresolved reason => return "unresolved:" ++ reason
    | .unsupported reason => return "unsupported:" ++ reason
  return (Json.arr frames).compress

@[vir_export]
def verify (text : String) : String :=
  match Json.parse text >>= fromJson? with
  | .ok d => run (restore d)
  | .error e => e

end Audit
