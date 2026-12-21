import NarutoCard.Tests.EXPaths
import NarutoCard.Tests.CounterPaths

namespace NarutoCard.Fixture.Paths

def paths : List ExampleRun :=
  basic ++ starters ++ mainSupports ++ exPaths ++ defenses ++ counters

/-- Compare multiplicities too: an omitted number cannot be replaced
    by another successful example for a different card. -/
theorem paths_match :
    (paths.map ExampleRun.number).Perm (Cards.observed.map Cards.Entry.number) := by
  decide +kernel

theorem paths_valid {x : ExampleRun} (h : x ∈ paths) : x.Valid := by
  have all : paths.all ExampleRun.check = true := by
    simp [paths, List.all_append, basic_checked, starters_checked,
      mainSupports_checked, exPaths_checked, defenses_checked, counters_checked]
  exact ExampleRun.sound (List.all_eq_true.mp all x h)

/-- One complete path per registered number under that record's own
    assumptions. The witness does not establish coverage of other inputs. -/
theorem registered_path {n : CardNo} (h : n ∈ Cards.observed.map Cards.Entry.number) :
    ∃ x ∈ paths, x.number = n ∧ x.Valid := by
  obtain ⟨x, member, eq⟩ := List.mem_map.mp (paths_match.mem_iff.mpr h)
  exact ⟨x, member, eq, paths_valid member⟩

theorem registered_coverage {n : CardNo} (h : n ∈ Cards.observed.map Cards.Entry.number) :
    ∃ x ∈ paths, x.number = n ∧ x.Valid ∧ x.whole.CoveredInputs := by
  obtain ⟨x, hx, number, valid⟩ := registered_path h
  exact ⟨x, hx, number, valid, valid.covered_inputs⟩

end NarutoCard.Fixture.Paths
