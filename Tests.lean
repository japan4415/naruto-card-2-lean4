import NarutoCard.Tests.Piles
import NarutoCard.Tests.Draws
import NarutoCard.Tests.Zones
import NarutoCard.Tests.Chakra
import NarutoCard.Tests.Damage
import NarutoCard.Tests.Deck
import NarutoCard.Tests.Turn
import NarutoCard.Tests.Deal
import NarutoCard.Tests.Init
import NarutoCard.Tests.Plan
import NarutoCard.Tests.Edit
import NarutoCard.Tests.Main
import NarutoCard.Tests.Attack
import NarutoCard.Tests.Power
import NarutoCard.Tests.Leader
import NarutoCard.Tests.EX
import NarutoCard.Tests.Support
import NarutoCard.Tests.Resolve
import NarutoCard.Tests.Victory
import NarutoCard.Tests.Actions
import NarutoCard.Tests.Step
import NarutoCard.Tests.Replay
import NarutoCard.Tests.Progress
import NarutoCard.Tests.Registry
import NarutoCard.Tests.Targets
import NarutoCard.Tests.Double
import NarutoCard.Tests.Reveal
import NarutoCard.Tests.SingleEX
import NarutoCard.Tests.Inspect
import NarutoCard.Tests.Witness
import NarutoCard.Tests.Integrated
import NarutoCard.Tests.ExampleRun
import NarutoCard.Tests.InitialPaths
import NarutoCard.Tests.MainSupportPaths
import NarutoCard.Tests.EXPaths
import NarutoCard.Tests.DefensePaths
import NarutoCard.Tests.CounterPaths
import NarutoCard.Tests.RegisteredPaths
import NarutoCard.Tests.Boundaries
import NarutoCard.Tests.ShortDraw
import NarutoCard.Tests.EmptyReveal
import NarutoCard.Tests.AlternativeReply
import NarutoCard.Tests.RegisteredReplay
import NarutoCard
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean

-- Inspect theorems in every imported project module, including private
-- declarations and lemmas not used by the main proofs.
run_cmd do
  let header := (← getEnv).header
  let trusted := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for name in header.moduleNames, data in header.moduleData do
    if (`NarutoCard).isPrefixOf name then
      for decl in data.constants do
        if decl.isAxiom then
          throwError "unexpected axiom {decl.name} in {name}"
        if decl.isTheorem then
          checked := checked + 1
          for ax in ← collectAxioms decl.name do
            unless trusted.contains ax do
              throwError "{name} / {decl.name} depends on {ax}"
  if checked == 0 then throwError "no project theorems found"
  logInfo m!"Checked the axiom dependencies of {checked} theorems."
