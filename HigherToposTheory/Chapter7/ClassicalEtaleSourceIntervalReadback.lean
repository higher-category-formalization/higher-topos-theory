module

import all HigherToposTheory.Chapter7.ClassicalEtaleSourceIntervalFromFamily

/-! Read the original source coefficient class from the very cone family
used in the comparison. -/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisEquivalenceRecognition SliceClassification

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)

set_option maxHeartbeats 650000 in
private theorem coefficientSourceInterval_readback {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (r : (Δ[1] : SSet.{u + 2}) ⟶ (ihom (simplicialRightCone (UL.obj (BoundedMappingIndex J X)))).obj
      spaces.{u + 1})
    (hr : r ≫ (MonoidalClosed.pre (simplicialRightConeDiagram.app (UL.obj (BoundedMappingIndex J X)))).app
      spaces.{u + 1} = liftedStrictCoefficient f ≫ literalBoundedMappingClassifier J hX)
    (hv : ∀ (b : (Δ[1] : SSet.{u + 2}) _⦋0⦌) (W : KanCat.{u}),
      (liftedStrictCoefficient f).app (op ⦋0⦌) b = ULift.up (spaces.ofKan W) →
      r.app (op ⦋0⦌) b = functionSpaceVertexEquiv _ _ (boundedSourceCone J X W)) :
    ∃ H : SSet.Homotopy (boundedSourceCone J X Y) (boundedSourceCone J X Z),
      coefficientInterval H = r ∧ natTransHom H = natTransHom (boundedSourceConeCoefficientHomotopy J X f) := by
  have h₀ := hv (stdSimplex.obj₀Equiv.symm 0) Y (liftedStrictCoefficient_end f 0)
  have h₁ := hv (stdSimplex.obj₀Equiv.symm 1) Z (liftedStrictCoefficient_end f 1)
  obtain ⟨H, hH⟩ := exists_homotopy_of_coefficientInterval r h₀ h₁
  exact ⟨H, hH, boundedSourceInterval_class J hX f H (by dsimp only; rw [hH]; exact hr)⟩

end

end HigherToposTheory.HoyoisTestSpaceNaturality
