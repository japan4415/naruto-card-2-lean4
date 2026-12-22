module

public import NarutoCard.Model.Zones
public import NarutoCard.Rules.Damage

@[expose] public section

namespace NarutoCard

abbrev CardNo := String
abbrev EffectId := Nat

structure CardKey where
  number : CardNo
  revision : String
  deriving DecidableEq, Repr

inductive Kind where
  | leader | character | ex | summon | chakra
  deriving DecidableEq, Repr

def Kind.mobile (k : Kind) : Bool := k == .character || k == .ex

inductive AttackEffect where
  | boostSelf (amount : Nat)
  deriving DecidableEq, Repr

inductive Frequency where
  | once | unmarked | repeatable
  deriving DecidableEq, Repr

inductive Destination where
  | top | exile
  deriving DecidableEq, Repr

inductive MainEffect where
  | boost (amount : Nat)
  | cycle (destination : Destination)
  | readySummon (maxCharacters : Nat)
  deriving DecidableEq, Repr

structure Ability where
  id : EffectId
  cost : Nat
  frequency : Frequency
  effect : MainEffect
  deriving DecidableEq, Repr

inductive EntryEffect where
  | twin | block
  deriving DecidableEq, Repr

structure EXCondition where
  minimumPower : Nat
  onEntry : EntryEffect
  deriving DecidableEq, Repr

inductive SingleEntry where
  | named (name : String) | reveal
  deriving DecidableEq, Repr

inductive IdentityRule where
  | number | name
  deriving DecidableEq, Repr

inductive Timing where
  | ownMain | defending | quick | response
  deriving DecidableEq, Repr

inductive Op where
  | deploy | stop | heal (n : Nat) | lose (n : Nat) | koRested | negate
  | koAll | koOne | bounce | doublePower
  deriving DecidableEq, Repr

inductive Targets where
  | none | rested (maxCount : Nat) | opponentSupport
  | character (allowEX : Bool)
  deriving DecidableEq, Repr

structure Support where
  timing : Timing
  cost : Nat
  targets : Targets
  ops : List Op
  deriving DecidableEq, Repr

/-- Missing printed values must be resolved before a rule can read them. -/
structure CardDef where
  revision : String
  kind : Kind
  colors : List String := []
  life : Option Nat := none
  offense : Option Offense := none
  hp : Option Nat := none
  recovery : Bool := false
  hasteAt : Option Nat := none
  main : Option Ability := none
  onAttack : Option AttackEffect := none
  ex : Option EXCondition := none
  singleEX : Option (Nat × SingleEntry) := none
  printedName : Option String := none
  attributes : List String := []
  traits : List String := []
  lockIfRevealed : Option String := none
  support : Option Support := none
  inspectAfterSupport : Bool := false
  deriving DecidableEq, Repr

structure Roster where
  leader : CardId
  summon : CardId
  chakra : List CardId
  deck : List CardId
  deriving DecidableEq, Repr

def Roster.all (r : Roster) := r.leader :: r.summon :: (r.chakra ++ r.deck)

inductive Edition where
  | demo | retail
  deriving DecidableEq, Repr

def Edition.deckSize : Edition → Nat
  | .demo => 30
  | .retail => 50

/-- Additional hypotheses must be explicit in a replay. No unresolved
    interaction is settled by default. See rules-research §6. -/
structure Rulings where
  addBeforeDouble : Option Bool := none
  firstHaste : Option Bool := none
  repeatUnmarked : Option Bool := none
  loseDuringEffect : Option Bool := none
  sameCard : Option IdentityRule := none
  shuffleSearch : Option Bool := none
  defenderFirst : Option Bool := none
  newestFirst : Option Bool := none
  refundNegated : Option Bool := none
  spentDestination : Option Zone := none
  deriving DecidableEq, Repr

/-- The catalog selects a single revision per number, shared across seats. -/
structure Config where
  edition : Edition
  catalogVersion : String
  catalog : CardNo → Option CardDef
  key : CardId → CardKey
  roster : Seat → Roster
  rulings : Rulings := {}

def Config.card (cfg : Config) (id : CardId) : Option CardDef := do
  let key := cfg.key id
  let d ← cfg.catalog key.number
  if d.revision = key.revision then some d else none

theorem Config.same_revision {cfg : Config} {a b : CardId} {x y : CardDef}
    (ha : cfg.card a = some x) (hb : cfg.card b = some y)
    (h : (cfg.key a).number = (cfg.key b).number) :
    x = y ∧ (cfg.key a).revision = (cfg.key b).revision := by
  cases hc : cfg.catalog (cfg.key b).number with
  | none => simp [card, h, hc] at ha
  | some d =>
    simp [card, h, hc] at ha
    simp [card, hc] at hb
    exact ⟨ha.2.symm.trans hb.2, ha.1.symm.trans hb.1⟩

end NarutoCard
