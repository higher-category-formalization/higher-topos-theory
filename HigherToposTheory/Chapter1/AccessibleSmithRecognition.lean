module

import all HigherToposTheory.Chapter1.PerfectModelRecognition

open CategoryTheory MorphismProperty HomotopicalAlgebra

universe w u v

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C]

/- The bounded presentation and solution set now come from
`HigherToposTheory.Chapter1.PerfectModelRecognition`, which adapts
Mathlib's `Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.isColimit`
(copyright 2026 Joël Riou, Apache-2.0). -/
open HigherToposTheory renaming exists_arrow_solutionSet_of_accessible →
  accessibleArrowSolutionSet in
/-- For an accessible actual weak class, all squares from a small class
factor through weak equivalences in one small family. -/
theorem exists_arrow_solutionSet_of_accessible [IsLocallyPresentable.{w} C]
    {W : MorphismProperty C} (hW : IsAccessibleSubcategory.{w} (fun a : Arrow C ↦ W a.hom))
    (I : MorphismProperty C) [IsSmall.{w} I] :
    ∃ (B : ObjectProperty (Arrow C)) (_ : ObjectProperty.Small.{w} B),
      (∀ b, B b → W b.hom) ∧
      ∀ (i : I.toSet) (A : Arrow C), W A.hom → ∀ f : i.val ⟶ A,
        ∃ (b : Subtype B) (l : i.val ⟶ b.val) (r : b.val ⟶ A), l ≫ r = f :=
  accessibleArrowSolutionSet hW I

/-- Smith recognition using an accessible weak class, an actual left-proper
condition and a weakly saturated intersection of cofibrations and weak
equivalences. -/
theorem exists_leftProper_combinatorialModelCategory_of_accessible [IsLocallyPresentable.{w} C]
    (W I : MorphismProperty C) [IsSmall.{w} I] [W.HasTwoOutOfThreeProperty]
    [IsWeaklySaturated.{w} (weakSaturation.{w} I ⊓ W)]
    (hW : IsAccessibleSubcategory.{w} (fun a : Arrow C ↦ W a.hom))
    (hP : W.IsStableUnderCobaseChangeAgainst (weakSaturation.{w} I)) (hIR : I.rlp ≤ W) :
    ∃ M : ModelCategory C, letI := M
      IsLeftProper C ∧ cofibrations C = weakSaturation.{w} I ∧ weakEquivalences C = W ∧
        fibrations C = (weakSaturation.{w} I ⊓ W).rlp ∧
        ∃ (J : MorphismProperty C) (_ : IsSmall.{w} J),
          trivialCofibrations C = weakSaturation.{w} J := by
  obtain ⟨M, hc, hw, hf, hJ⟩ :=
    exists_combinatorialModelCategory_of_accessible (weakSaturation.{w} I) W I rfl hW
      (by simpa only [rlp_weakSaturation] using hIR)
  refine ⟨M, ?_, hc, hw, hf, hJ⟩
  change (weakEquivalences C).IsStableUnderCobaseChangeAgainst (cofibrations C)
  rwa [hw, hc]

end HigherToposTheory
