module

public import NarutoCard.Model.State
public import NarutoCard.Rules.Deal

@[expose] public section

namespace NarutoCard

structure Setup where
  starter : Seat
  deal : Seat → Deal

def Config.printedLife (cfg : Config) (p : Seat) :=
  (cfg.card (cfg.roster p).leader).bind CardDef.life

def StartOK (cfg : Config) (i : Setup) (r : Schedule) (p : Seat) : Prop :=
  LegalDeck cfg p ∧ (i.deal p).Valid r (cfg.roster p).deck ∧
  0 < (cfg.printedLife p).getD 0

instance (cfg : Config) (i : Setup) (r : Schedule) (p : Seat) :
    Decidable (StartOK cfg i r p) := by unfold StartOK; infer_instance

def Setup.side (i : Setup) (cfg : Config) (r : Schedule) (p : Seat) : PlayerState :=
  (i.deal p).player (cfg.roster p) r
    ((cfg.printedLife p).getD 0 + if p = i.starter then 0 else r.bonus)

def Init (cfg : Config) (i : Setup) (s : GameState) : Prop :=
  ∃ r, cfg.edition.schedule = some r ∧ (∀ p, StartOK cfg i r p) ∧
    s.turn = ⟨i.starter, 0⟩ ∧ s.control = .phase .refresh ∧
    ∀ p, s.board p = i.side cfg r p

def init (cfg : Config) (i : Setup) : Outcome GameState :=
  match cfg.edition.schedule with
  | none => .unresolved "opening procedure"
  | some r =>
    if !(cfg.listed .first && cfg.listed .second) then .unsupported "missing catalog entry"
    else if !(cfg.isKind (cfg.roster .first).leader .leader &&
               cfg.isKind (cfg.roster .second).leader .leader) then .illegal "leader slot"
    else if (cfg.printedLife .first).isNone || (cfg.printedLife .second).isNone then
      .unsupported "leader LIFE"
    else if StartOK cfg i r .first ∧ StartOK cfg i r .second then
      .ok ⟨i.side cfg r, ⟨i.starter, 0⟩, .phase .refresh⟩
    else .illegal "deck or opening order"

variable {cfg : Config} {i : Setup} {s : GameState}

theorem init_spec : init cfg i = .ok s ↔ Init cfg i s := by
  constructor
  · unfold init
    split
    · simp
    · next r he =>
      split
      · simp
      split
      · simp
      split
      · simp
      · split
        · next valid =>
          intro h
          cases h
          exact ⟨r, he, fun | .first => valid.1 | .second => valid.2,
            rfl, rfl, fun _ => rfl⟩
        · simp
  · rintro ⟨r, hr, ok, turn, control, board⟩
    have known (p : Seat) : (cfg.printedLife p).isNone = false := by
      have pos := (ok p).2.2
      cases h : cfg.printedLife p <;> simp_all
    simp only [init, hr, (ok .first).1.listed, (ok .second).1.listed,
      (ok .first).1.2.2.1, (ok .second).1.2.2.1, Bool.and_self,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [known, Bool.or_self, Bool.false_eq_true, ↓reduceIte, ok, and_self,
      Outcome.ok.injEq]
    cases s
    simp_all
    exact (funext board).symm

theorem init_exists {r : Schedule} (hr : cfg.edition.schedule = some r)
    (h : ∀ p, StartOK cfg i r p) : ∃ s, init cfg i = .ok s :=
  ⟨⟨i.side cfg r, ⟨i.starter, 0⟩, .phase .refresh⟩,
    init_spec.mpr ⟨r, hr, h, rfl, rfl, fun _ => rfl⟩⟩

theorem init_wf (h : init cfg i = .ok s) : WellFormed cfg s := by
  obtain ⟨_, _, ok, _, tag, side⟩ := init_spec.mp h
  refine ⟨?_, by rw [tag]; rfl⟩
  intro p
  rw [side]
  exact (ok p).2.1.player_ok (ok p).1 _

end NarutoCard
