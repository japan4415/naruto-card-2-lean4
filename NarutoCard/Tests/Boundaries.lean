import NarutoCard.Tests.RegisteredPaths
import NarutoCard.Game.Coverage

namespace NarutoCard.Fixture.Paths

private def wrongCost (p : Seat) : List CardId → List CardId
  | [] => [⟨p, 2⟩]
  | _ :: rest => rest

/-- Change one choice, leaving the exact same reachable board and actor.
    For a summon, select a copy with the same number and revision still
    in the deck. Fail the check if a new action has no boundary case. -/
def variation (cfg : Config) (s : GameState) : Input → Option (Input × String)
  | .play p (.summon c) => do
    let other ← ((s.board p).zones .deck).find? (fun j => cfg.key j == cfg.key c)
    return (.play p (.summon other), "zone or individual")
  | .play p (.main id cost target) =>
    some (.play p (.main id (wrongCost p cost) target), "chakra")
  | .play p (.support a) =>
    some (.play p (.support { a with cost := wrongCost p a.cost }), "chakra")
  | .play p (.ex c a _) => some (.play p (.ex c a a), "two distinct characters")
  | .play p (.singleEX c _) => some (.play p (.singleEX c c), "own character")
  | _ => none

def boundary (x : ExampleRun) : Bool :=
  let cfg := x.prior.config
  match x.prior.run with
  | .ok s =>
    match variation cfg s x.action with
    | some (i, expected) =>
      match step cfg s i with
      | .illegal reason => reason == expected
      | _ => false
    | none => false
  | _ => false

set_option maxHeartbeats 18000000 in
theorem boundaries_checked : paths.all boundary = true := by decide +kernel

theorem registered_boundary {n : CardNo} (h : n ∈ Cards.observed.map Cards.Entry.number) :
    ∃ x ∈ paths, x.number = n ∧ x.Valid ∧
      ∃ s i reason, x.prior.run = .ok s ∧ Reachable x.prior.config s ∧
        (∃ t, Step x.prior.config s x.action t) ∧
        variation x.prior.config s x.action = some (i, reason) ∧ i ≠ x.action ∧
        Covered x.prior.config s i ∧ Reject x.prior.config s i reason ∧
        ∀ t, ¬ Step x.prior.config s i t := by
  obtain ⟨x, hx, number, valid⟩ := registered_path h
  refine ⟨x, hx, number, valid, ?_⟩
  obtain ⟨s, t, _, prior, reach, _, _, st, _⟩ := valid
  have checked := List.all_eq_true.mp boundaries_checked x hx
  simp only [boundary, prior] at checked
  split at checked <;> try contradiction
  next i reason modify =>
    split at checked <;> try contradiction
    next msg bad =>
      have denied := illegal_sound bad
      have same : msg = reason := eq_of_beq checked
      subst msg
      refine ⟨s, i, reason, prior, reach, ⟨t, st⟩, modify, ?_,
        denied.covered, denied, fun _ => reject_excludes_step denied⟩
      intro eq
      rw [eq] at denied
      exact reject_excludes_step denied st

end NarutoCard.Fixture.Paths
