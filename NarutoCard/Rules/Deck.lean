module

public import NarutoCard.Model.Catalog

@[expose] public section

namespace NarutoCard

def Config.isKind (cfg : Config) (id : CardId) (k : Kind) : Bool :=
  (cfg.card id).map CardDef.kind == some k

def Config.compatible (cfg : Config) (leader c : CardId) : Bool :=
  match cfg.card leader, cfg.card c with
  | some l, some d => d.kind.mobile && l.colors.any (fun color => d.colors.contains color)
  | _, _ => false

def Config.copies (cfg : Config) (xs : List CardId) (n : CardNo) :=
  (xs.map (fun c => (cfg.key c).number)).count n

/-- Construction profile from research §1. For the demo the four-copy/color
    checks are an explicit construction assumption, not a claim about its contents. -/
def LegalDeck (cfg : Config) (p : Seat) : Prop :=
  let r := cfg.roster p
  r.all.Nodup ∧ (∀ c ∈ r.all, c.owner = p) ∧
  cfg.isKind r.leader .leader ∧ cfg.isKind r.summon .summon ∧
  r.chakra.length = 5 ∧ (∀ c ∈ r.chakra, cfg.isKind c .chakra = true) ∧
  r.deck.length = cfg.edition.deckSize ∧
  ∀ c ∈ r.deck, cfg.compatible r.leader c = true ∧ cfg.copies r.deck (cfg.key c).number ≤ 4

instance (cfg : Config) (p : Seat) : Decidable (LegalDeck cfg p) := by
  unfold LegalDeck
  dsimp only
  infer_instance

def checkDeck (cfg : Config) (p : Seat) := decide (LegalDeck cfg p)

theorem checkDeck_spec (cfg : Config) (p : Seat) :
    checkDeck cfg p = true ↔ LegalDeck cfg p := by simp [checkDeck]

theorem registered_nodup {cfg : Config} (a : LegalDeck cfg .first) (b : LegalDeck cfg .second) :
    ((cfg.roster .first).all ++ (cfg.roster .second).all).Nodup := by
  refine List.nodup_append.mpr ⟨a.1, b.1, ?_⟩
  rintro c hc _ hd rfl
  have h := a.2.1 c hc
  rw [b.2.1 c hd] at h
  contradiction

theorem copy_limit {cfg : Config} {p : Seat} (h : LegalDeck cfg p)
    {c : CardId} (hc : c ∈ (cfg.roster p).deck) :
    cfg.copies (cfg.roster p).deck (cfg.key c).number ≤ 4 :=
  (h.2.2.2.2.2.2.2 c hc).2

def Config.listed (cfg : Config) (p : Seat) :=
  (cfg.roster p).all.all fun c => (cfg.card c).isSome

theorem LegalDeck.listed {cfg : Config} {p : Seat} (h : LegalDeck cfg p) :
    cfg.listed p = true := by
  obtain ⟨_, _, leader, slot, _, pool, _, deck⟩ := h
  apply List.all_eq_true.mpr
  intro c hc
  cases absent : cfg.card c with
  | some => rfl
  | none =>
    simp only [Roster.all, List.mem_cons, List.mem_append] at hc
    rcases hc with eq | eq | mem | mem
    · subst c; simp [Config.isKind, absent] at leader
    · subst c; simp [Config.isKind, absent] at slot
    · have k := pool c mem
      simp [Config.isKind, absent] at k
    · have k := (deck c mem).1
      simp [Config.compatible, absent] at k

theorem LegalDeck.defined {cfg : Config} {p : Seat} (h : LegalDeck cfg p)
    {id : CardId} (member : id ∈ (cfg.roster p).all) :
    ∃ d, cfg.card id = some d :=
  Option.isSome_iff_exists.mp (List.all_eq_true.mp h.listed id member)

end NarutoCard
