import NarutoCard.Cards.Registry
import NarutoCard.Game.LeaderCoverage

namespace NarutoCard

theorem Cards.leader_fields {n : CardNo} {d : CardDef} (found : lookup n = some d)
    (kind : d.kind = .leader) : d.recovery = true ∧ d.main.isSome = true := by
  have checked : ∀ row ∈ observed, row.card.kind = .leader →
      row.card.recovery = true ∧ row.card.main.isSome = true := by decide +kernel
  obtain ⟨row, hit, rfl⟩ := Option.map_eq_some_iff.mp found
  exact checked row (List.mem_of_find?_eq_some hit) kind

variable {cfg : Config} {s : GameState} {p : Seat}

/-- Only compare the selected slot. The fixture's chakra cards need
    not be in the public catalog. -/
def Config.registeredLeader (cfg : Config) (p : Seat) : Prop :=
  let n := (cfg.key (cfg.roster p).leader).number
  cfg.catalog n = Cards.lookup n

theorem LegalDeck.leader_fields (legal : LegalDeck cfg p) (catalog : cfg.registeredLeader p) :
    (cfg.card (cfg.roster p).leader).any CardDef.recovery = true ∧
    ((cfg.card (cfg.roster p).leader).bind CardDef.main).isSome = true := by
  obtain ⟨d, card⟩ := legal.defined (id := (cfg.roster p).leader) (by simp [Roster.all])
  have kind := legal.2.2.1
  simp [Config.isKind, card] at kind
  have found := card
  simp only [Config.card] at found
  unfold Config.registeredLeader at catalog
  rw [catalog] at found
  cases h : Cards.lookup (cfg.key (cfg.roster p).leader).number with
  | none => simp [h] at found
  | some row =>
    simp [h] at found
    obtain ⟨_, rfl⟩ := found
    simpa [card] using Cards.leader_fields h kind

theorem Reachable.registered_recharge (reach : Reachable cfg s)
    (phase : s.control = .phase .main) (catalog : cfg.registeredLeader s.turn.actor) (who : Seat) :
    Covered cfg s (.play who .recharge) :=
  reach.recharge_covered phase who (((reachable_wf reach).1 _).1.leader_fields catalog).1

theorem Reachable.registered_activation (reach : Reachable cfg s)
    (catalog : cfg.registeredLeader s.turn.actor) (id : EffectId) (cost : List CardId)
    (fresh : id ∉ ((Edit.begin cfg s.board).read (cfg.roster s.turn.actor).leader).used) :
    ((Edit.begin cfg s.board).activate s.turn id cost).Covered := by
  have printed := (((reachable_wf reach).1 _).1.leader_fields catalog).2
  obtain ⟨a, text⟩ := Option.isSome_iff_exists.mp printed
  exact (Edit.activate_covered_iff ..).mpr ⟨a, text, fun _ used => False.elim (fresh used)⟩

end NarutoCard
