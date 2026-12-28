module

import all HigherToposTheory.Chapter7.ClassicalEtaleCoefficientSourceFamily

/-! Restrict the family of original bounded source cones to a strict coefficient interval. -/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The restricted family retains both stipulated source cones and projects to
the literal classifier on the entire coefficient interval. -/
private theorem exists_coefficientSourceFamily_onStrictInterval
    {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)
    {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (h : ∀ i : Fin 2, (liftedStrictCoefficient f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      ULift.up (spaces.ofKan (![Y, Z] i))) :
    let T := UL.obj (BoundedMappingIndex J X)
    let p := (MonoidalClosed.pre (simplicialRightConeDiagram.app T)).app spaces.{u + 1}
    ∃ r : (Δ[1] : SSet.{u + 2}) ⟶ (ihom (simplicialRightCone T)).obj spaces.{u + 1},
      (∀ i : Fin 2, r.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
        functionSpaceVertexEquiv _ _ (boundedSourceCone J X (![Y, Z] i))) ∧
      r ≫ p = liftedStrictCoefficient f ≫ literalBoundedMappingClassifier J hX := by
  obtain ⟨R, hR, hV⟩ := exists_coefficientSourceFamily J hX
  let k := liftedStrictCoefficient f
  refine ⟨k ≫ R, ?_, (Category.assoc k R _).trans (congrArg (k ≫ ·) hR)⟩
  intro i
  change R.app (op ⦋0⦌) (k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) = _
  rw [h i]
  exact hV _

end

end HigherToposTheory.HoyoisTestSpaceNaturality
