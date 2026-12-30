module

import HigherToposTheory.Chapter4.WeakExponentialLimit.StraightenedEndCylinder
import HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricUnitReadback
import all Examples.WeakExponentialCofinalUnit
import all Examples.WeakExponentialExponentMate

/-!
# Straightening the moving symmetric unit

For minimum on the four-element chain the actual end inverse supplies all
presheaf cylinders. At the first face of each cylinder the unstraightened
family has distinct values at the identities of `0` and `3`.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.Straightening
open scoped Simplicial

namespace WeakExponentialExponentMateExamples

noncomputable section

private abbrev E := L ≫ R

private def sliceLabel
    (s : SliceParameterizedMap (endSourceFibration C) (endTargetFibration (𝟙 C) E) Δ[0])
    (i : A) : C _⦋1⦌ :=
  (s.val ≫ pullback.fst (twistedArrowProjection C) (endBaseMap (𝟙 C) E)).app (op ⦋0⦌)
    ((Edge.id (point i)).edge, stdSimplex.obj₀Equiv.symm 0)

private theorem movingStraightenedEnd :
    ∃ (d : EndStraightening (𝟙 C) E)
      (a : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf
        (RightTransformations (𝟙 C) E))
      (H : SliceParameterizedMap (endSourceFibration C) (endTargetFibration (𝟙 C) E)
        (RightTransformations (𝟙 C) E ⊗ Δ[1])),
      H.reparameterize SSet.ι₀ = d.readFamily a ∧
      H.reparameterize SSet.ι₁ = endFamilyEquiv (𝟙 C) E _ (rightTransformationsToEnd (𝟙 C) E) ∧
      Nonempty (d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf Δ[0]) ∧
      ∀ b : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf Δ[0],
        ∃ (p : Δ[0] ⟶ RightTransformations (𝟙 C) E)
          (h : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf
            (Δ[0] ⊗ Δ[1])),
          h.reparameterize SSet.ι₀ = a.reparameterize p ∧ h.reparameterize SSet.ι₁ = b ∧
          sliceLabel (d.readFamily (h.reparameterize SSet.ι₀)) 0 ≠
            sliceLabel (d.readFamily (h.reparameterize SSet.ι₀)) 3 := by
  obtain ⟨d⟩ := exists_endStraightening (𝟙 C) E
  obtain ⟨a, H, h₀, h₁, criterion⟩ := d.exists_presheaf_criterion
  obtain ⟨v⟩ := transformation_point
  refine ⟨d, a, H, h₀, h₁, ⟨a.reparameterize (SSet.yonedaEquiv.symm v)⟩, fun b ↦ ?_⟩
  obtain ⟨p, h, e₀, e₁⟩ := criterion.mp
    (exists_rightTransformation_of_end_inverse movingEndInverse) b
  refine ⟨p, h, e₀, e₁, ?_⟩
  obtain ⟨s, hs, _⟩ := movingEnd
  have he : ∀ t : Δ[0] ⟶ comparisonEnd (𝟙 C) E, t = s := by
    intro t
    apply LeanFormalizations.Quasicategories.sectionSpace_hom_ext
    have := mono_twistedArrowProjection_nerve A
    apply (cancel_mono (twistedArrowProjection C)).1
    exact (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv _ _ _ _).property.trans
      (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv _ _ _ _).property.symm
  rw [e₀, ← d.toEnd_family, he (_ ≫ d.toEnd)]
  unfold sliceLabel
  rw [endFamilyEquiv_edgeAt, endFamilyEquiv_edgeAt]
  exact hs

end

end WeakExponentialExponentMateExamples
