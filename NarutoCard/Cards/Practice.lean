module

public import NarutoCard.Cards.Registry
public import NarutoCard.Rules.Init

@[expose] public section

namespace NarutoCard.Practice

/-- Artificial multiplicities. The photos do not specify an actual distribution.
    Only the chakra slot is synthetic. SP-001 is the summon slot for both sides. -/
def numbers : Seat → List CardNo
  | .first => ["N-007", "N-002", "N-003", "N-004", "N-005", "N-006", "N-008", "N-009", "N-010"]
  | .second => ["N-018", "N-013", "N-014", "N-015", "N-016", "N-017", "N-019", "N-020",
                "N-021", "N-022"]

def number (c : CardId) : CardNo :=
  match c.serial with
  | 0 => if c.owner = .first then "N-001" else "N-012"
  | 1 => "SP-001"
  | n =>
    if n < 7 then "test-chakra"
    else
      let ns := numbers c.owner
      ns[(n - 7) % ns.length]?.getD "missing"

def cfg : Config :=
  { edition := .demo
    roster := fun p => ⟨⟨p, 0⟩, ⟨p, 1⟩, (List.range 5).map (fun i => ⟨p, 2 + i⟩),
      (List.range Edition.demo.deckSize).map (fun i => ⟨p, 7 + i⟩)⟩
    catalogVersion := "observed-2026-12/fixture"
    catalog := fun n => if n = "test-chakra" then
      some { revision := "test", kind := .chakra } else Cards.lookup n
    key := fun c => ⟨number c, if number c = "test-chakra" then "test" else "demo-2026-12"⟩
    rulings := { defenderFirst := some true } }

def ordered : Setup := ⟨.first, fun p => ⟨(cfg.roster p).deck, none⟩⟩

end NarutoCard.Practice
