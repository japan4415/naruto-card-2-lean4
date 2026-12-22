module

public import Lean.Data.Json
public import NarutoCard.Cards.Practice
public import NarutoCard.Game.Replay

public section
namespace Table
open NarutoCard
open Lean (Json toJson)

def seat : Seat → Nat | .first => 0 | .second => 1

-- Slots persist while the same support is present. Positions never enter the rules.
abbrev Row := List (Option CardId)
structure TableState where
  game : GameState
  rows : Seat → Row := fun _ => List.replicate 5 none
  seq : Nat := 0
  windowStart : Option Nat := none

def syncRow (old : Row) (cards : List CardId) (preferred : Option Nat) : Row := Id.run do
  let mut row := old.map (fun c => c.filter cards.contains)
  for c in cards do
    if !row.contains (some c) then
      let pos := match preferred with
        | some i => if row[i]? == some none then i else row.idxOf none
        | none => row.idxOf none
      row := row.set pos (some c)
  return row

def advance (t : TableState) (g : GameState) (pos : Option Nat) : TableState :=
  let row := fun p => syncRow (t.rows p) ((g.board p).zones .support) pos
  let a := row .first
  let b := row .second
  let start := match g.control with
    | .window _ => some (t.windowStart.getD (t.seq + 1))
    | _ => none
  ⟨g, (fun p => if p == .first then a else b), t.seq + 1, start⟩

def opsText : Op → String
  | .deploy => "登場" | .stop => "攻撃を中止" | .heal n => s!"ライフ +{n}"
  | .lose n => s!"ライフ −{n}" | .koRested => "レスト中の対象をKO"
  | .negate => "直前の発動を無効化" | .koAll => "全キャラクターをKO"
  | .koOne => "対象をKO" | .bounce => "手札に戻す" | .doublePower => "POWを2倍"

def supportInfo (s : Support) : Json :=
  let target := match s.targets with
    | .none => "none" | .opponentSupport => "activation"
    | .character true => "any" | .character false => "normal" | .rested _ => "rested"
  let timing := match s.timing with
    | .ownMain => "自分のメイン" | .defending => "防御時"
    | .quick => "クイック" | .response => "発動への応答"
  Json.mkObj [("cost", toJson s.cost), ("target", .str target), ("timing", .str timing),
    ("effect", .str (String.intercalate "・" (s.ops.map opsText)))]

-- The keys below name visible positions within one seat's current frame.
-- The host pairs them with match, seat and sequence. No CardId is serialized.
def card (g : GameState) (c : CardId) (key : String) : Json := Id.run do
  let some d := Practice.cfg.card c | return .null
  let u := (g.board c.owner).info.status c
  let power := match ((Edit.begin Practice.cfg g.board).offense c).eval with
    | .ok a => some a.power | _ => none
  let kind := if d.kind == .leader then "leader" else if d.kind == .ex then "ex" else "normal"
  return Json.mkObj [("key", .str key), ("number", .str (Practice.number c)),
    ("color", toJson d.colors.head?), ("kind", .str kind), ("pow", toJson power),
    ("dmg", toJson (d.offense.map Offense.dmg)), ("hp", toJson (d.hp.map (· - u.wounds))),
    ("rest", toJson (u.orientation == .rested)), ("blocked", toJson (u.blockedTurn == some g.turn.number)),
    ("mainCost", toJson (d.main.map Ability.cost)), ("single", toJson d.singleEX.isSome),
    ("support", (d.support.map supportInfo).getD .null)]

def fieldKey (g : GameState) (viewer : Seat) (c : CardId) : String :=
  let side := if viewer == c.owner then "" else "x"
  if c == (Practice.cfg.roster c.owner).leader then side ++ "L"
  else side ++ "F" ++ toString (((g.board c.owner).zones .field).idxOf c)

def sideView (t : TableState) (viewer p : Seat) : Json :=
  let g := t.game
  let s := g.board p
  let r := Practice.cfg.roster p
  let own := p == viewer
  let field := fun c => card g c (fieldKey g viewer c)
  let hand := if own then (s.zones .hand).zipIdx.map (fun (c,i) => card g c s!"H{i}") else []
  let row := (t.rows p).zipIdx.map fun (slot, i) =>
    match slot with
    | none => Json.null
    | some c =>
      let up := g.control.activations.any (fun a => a.reply.card == c)
      let face := if own || up then card g c (if own then s!"S{i}" else s!"xS{i}") else .null
      Json.mkObj [("up", toJson up), ("face", face)]
  Json.mkObj [("seat", toJson (seat p)), ("life", toJson s.info.life), ("leader", field r.leader),
    ("summonRest", toJson ((s.info.status r.summon).orientation == .rested)),
    ("chakra", toJson (s.chakra.slots.map (fun c => !s.chakra.spent.contains c))),
    ("field", toJson ((s.zones .field).map field)), ("support", toJson row),
    ("count", toJson (s.zones .hand).length), ("hand", toJson hand),
    ("revealed", toJson (s.info.reveals.head?.map Practice.number)),
    ("revealCount", toJson s.info.reveals.length), ("deck", toJson (s.zones .deck).length), ("trash", toJson (s.zones .trash).length),
    ("exile", toJson (s.zones .exile).length)]

def phase : Control → String
  | .phase .main => "main" | .phase .refresh => "refresh" | .phase .draw => "draw"
  | .phase .endTurn => "end" | .choose .. => "choice" | .window _ => "window"
  | .declared _ => "declare" | .combat _ => "combat" | .resolving .. => "resolve"
  | .won _ => "won"

def attack : Control → Option Attack
  | .declared a | .combat a => some a
  | .window w => w.attack
  | .resolving _ q | .choose _ (.inspect q) => q.attack
  | _ => none

def eventText : Event → String
  | .ko xs => s!"KO × {xs.length}" | .exCost xs => s!"EX登場の条件 × {xs.length}"
  | .stopped _ => "攻撃中止" | .negated _ _ => "発動無効"

def view (t : TableState) (p : Seat) (events : List Event := []) : Json :=
  let g := t.game
  let line := (attack g.control).map fun a =>
    [fieldKey g p a.source.id, fieldKey g p a.target.id]
  let winner := match g.control with | .won w => some (seat w) | _ => none
  let pending := g.control.activations.map fun a =>
    Json.mkObj [("index", toJson a.serial), ("seat", toJson (seat a.reply.card.owner)),
      ("number", .str (Practice.number a.reply.card)), ("negated", toJson a.negated),
      ("targets", toJson (a.reply.targets.map Practice.number)), ("against", toJson a.reply.against)]
  Json.mkObj [("seq", toJson t.seq), ("windowStart", toJson t.windowStart), ("turn", toJson g.turn.number),
    ("actor", toJson (seat g.turn.actor)), ("player", toJson ((g.control.player g.turn).map seat)),
    ("phase", .str (phase g.control)), ("winner", toJson winner),
    ("attack", toJson line), ("pending", toJson pending), ("events", toJson (events.map eventText)),
    ("self", sideView t p p), ("other", sideView t p p.other)]

end Table
