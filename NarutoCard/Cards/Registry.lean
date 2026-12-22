module

public import NarutoCard.Cards.Leaders
public import NarutoCard.Cards.EX
public import NarutoCard.Cards.Support

@[expose] public section

namespace NarutoCard.Cards

/-- Evidence for fields used by this model. Does not certify retail legality. -/
inductive Evidence where
  | demoOfficial | starterPreview | eventPhoto
  deriving DecidableEq, Repr

structure Entry where
  number : CardNo
  card : CardDef
  source : Evidence
  deriving DecidableEq, Repr

def named (name color : String) (d : CardDef) : CardDef :=
  { d with printedName := some name, colors := [color] }

def photo (number name color : String) (d : CardDef) (dmg power hp : Nat)
    (traits : List String := []) : Entry :=
  ⟨number, { named name color d with
    offense := some ⟨dmg, power⟩, hp := some hp, traits := traits }, .eventPhoto⟩

def plain : CardDef := { revision := "demo-2026-12", kind := .character }

/-- Partial, December-only observations. Never substitute the summer N-014. -/
def observed : List Entry := [
  ⟨"N-001", named "うずまきナルト" "red" n001, .demoOfficial⟩,
  photo "N-002" "秋道チョウジ" "red" n002 1 7 3,
  photo "N-003" "うずまきナルト" "red" n003 4 11 10,
  photo "N-004" "うずまきナルト" "red" wipe 1 5 4,
  photo "N-005" "ガマブン太" "red"
    { plain with kind := .ex, singleEX := some (10, .named "自来也") } 3 10 8,
  photo "N-006" "自来也" "red" n006 1 7 4,
  photo "N-007" "波風ミナト" "red" n007 2 8 8,
  photo "N-008" "奈良シカマル" "red" n008 1 6 4,
  photo "N-009" "はたけカカシ" "red" n016 1 7 4,
  photo "N-010" "日向ヒナタ" "red" n010 1 5 5,
  ⟨"N-012", named "うちはサスケ" "blue" n012, .demoOfficial⟩,
  photo "N-013" "うちはイタチ" "blue"
    { plain with lockIfRevealed := some "うちは一族" } 2 8 8 ["うちは一族"],
  photo "N-014" "うちはサスケ" "blue" n014 4 10 11 ["うちは一族"],
  photo "N-015" "うちはサスケ" "blue" wipe 1 4 5 ["うちは一族"],
  photo "N-016" "うちはシスイ" "blue" n016 1 5 6 ["うちは一族"],
  photo "N-017" "大蛇丸" "blue" n006 1 4 7,
  photo "N-018" "香燐" "blue" n018 1 4 6,
  photo "N-019" "重吾" "blue" plain 3 7 7,
  photo "N-020" "春野サクラ" "blue" n020 1 6 4,
  photo "N-021" "鬼灯水月" "blue"
    { supportCard ⟨.quick, 1, .none, [.deploy]⟩ with inspectAfterSupport := true } 1 5 5,
  photo "N-022" "マンダ" "blue"
    { plain with kind := .ex, singleEX := some (0, .reveal) } 3 8 10,
  ⟨"ST01-001", st01001, .starterPreview⟩,
  ⟨"ST02-001", st02001, .starterPreview⟩,
  ⟨"ST03-001", st03001, .starterPreview⟩,
  ⟨"SP-001", { revision := "demo-2026-12", kind := .summon }, .demoOfficial⟩]

def lookup (no : CardNo) : Option CardDef :=
  (observed.find? (fun e => e.number == no)).map Entry.card

def omissions (expected : List CardNo) : List CardNo :=
  expected.filter (fun n => (lookup n).isNone)

theorem unambiguous : (observed.map Entry.number).Nodup := by decide

theorem omissions_spec {ns : List CardNo} {n : CardNo} :
    n ∈ omissions ns ↔ n ∈ ns ∧ lookup n = none := by simp [omissions]

end NarutoCard.Cards
