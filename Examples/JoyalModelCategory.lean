module

import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration

open CategoryTheory HomotopicalAlgebra HigherToposTheory HigherToposTheory.SimplicialMap Opposite SSet
open scoped Simplicial

noncomputable section

local instance : ModelCategory SSet.{0} := joyalModelCategory

-- The endpoint of the walking isomorphism is an acyclic Joyal cofibration,
-- although its inner fibration does not lift the walking isomorphism itself.
example : trivialCofibrations SSet.{0} coherentIso.sourceInclusion ∧
    InnerFibration coherentIso.sourceInclusion.{0} ∧
    ¬ fibrations SSet.{0} coherentIso.sourceInclusion := by
  have hMono : Mono coherentIso.sourceInclusion.{0} := stdSimplex.isTerminalObj₀.mono_from _
  refine ⟨⟨?_, ?_⟩, innerFibration_coherentIso_sourceInclusion, ?_⟩
  · rw [joyalModelCategory_classes.{0}.1]
    exact hMono
  · rw [joyalModelCategory_classes.{0}.2.1]
    exact coherentIso.categoricalEquivalence_sourceInclusion
  · rw [joyalModelCategory_classes.{0}.2.2]
    intro h
    let i := coherentIso.sourceInclusion.{0}
    let sq : CommSq (𝟙 _) i i (𝟙 _) := ⟨by simp⟩
    obtain ⟨l⟩ := ((h i ⟨hMono, coherentIso.categoricalEquivalence_sourceInclusion⟩).sq_hasLift
      sq).exists_lift
    exact coherentIso_sourceInclusion_app_ne_target (l.l.app (op ⦋0⦌) coherentIso.x₁)
      (congrArg (fun f : coherentIso.{0} ⟶ coherentIso.{0} ↦ f.app (op ⦋0⦌) coherentIso.x₁)
        l.fac_right)
