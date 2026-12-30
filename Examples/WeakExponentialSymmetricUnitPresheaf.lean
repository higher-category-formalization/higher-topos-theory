module

import HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricUnitPresheaf
import all Examples.WeakExponentialCofinalUnit
import all Examples.WeakExponentialExponentMate

/-!
# Lifting the symmetric unit for minimum on the four-element chain

Start with the ordinary transformation constructed from the end labels.
For any choice of straightening the two sections coincide by thinness,
so the presheaf cylinder exists for this particular transformation. Verify
both transpose triangles and movement on the lifted unit itself.
-/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.Straightening
open scoped Simplicial

namespace WeakExponentialExponentMateExamples

noncomputable section

open SimplicialPresheaf.ParameterizedTransformation

private theorem movingPresheafLift :
    ∃ (d : EndStraightening (𝟙 C) (L ≫ R))
      (b : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf Δ[0])
      (p : Δ[0] ⟶ RightTransformations (𝟙 C) (L ≫ R)),
      let η := unitOfRightTransformation p
      IsQuasicategoryLeftAdjoint L R ∧ η.IsUnit ∧
      (∀ a, chosen.SymmetricUnitTriangles (point 1) interchange a (η.component a).edge) ∧
      (∀ a, (η.component a).edge = d.identityLabel b a) ∧
      d.identityLabel b (point 0) ≠ d.identityLabel b (point 3) ∧
      (η.component (point 0)).edge ≠ (Edge.id (point 0)).edge := by
  obtain ⟨d⟩ := exists_endStraightening (𝟙 C) (L ≫ R)
  obtain ⟨_, b, _, _, _, _, hb⟩ := chosen.exists_symmetricUnitPresheaf (point 1) interchange d
  obtain ⟨B, H, h₀, h₁⟩ := d.exists_comparison_cylinder
  have hA := (d.toEnd_homotopy_iff B _).2 ⟨H, h₀, h₁⟩
  obtain ⟨v⟩ := transformation_point
  let p := SSet.yonedaEquiv.symm v
  have he : p ≫ rightTransformationsToEnd (𝟙 C) (L ≫ R) = mappingHomEquiv b ≫ d.toEnd := by
    apply LeanFormalizations.Quasicategories.sectionSpace_hom_ext
    have := mono_twistedArrowProjection_nerve A
    apply (cancel_mono (twistedArrowProjection C)).1
    exact (sectionSpaceHomEquiv _ _ _ _).property.trans (sectionSpaceHomEquiv _ _ _ _).property.symm
  obtain ⟨h, e₀, e₁⟩ := (d.hits_iff_presheaf_cylinder B hA p b).1 (by
    rw [he]
    exact ⟨simplicialHomotopyOfCylinder (fst _ _ ≫ mappingHomEquiv b ≫ d.toEnd)
      (by rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp])
      (by rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp])⟩)
  obtain ⟨ha, hu, ht⟩ := chosen.symmetricUnit_of_presheaf_cylinder (point 1) interchange d
    b hb p B hA h e₀ e₁
  have labels (a : C _⦋0⦌) : ((unitOfRightTransformation p).component a).edge =
      d.identityLabel b a := by
    rw [unitOfRightTransformation_component, d.identityLabel_eq, he]
  refine ⟨d, b, p, ha, hu, ht, labels, ?_, unitAtZero_moves _⟩
  rw [← labels, ← labels]
  intro eq
  have hsrc := ((unitOfRightTransformation p).component (point 0)).src_eq
  rw [eq, ((unitOfRightTransformation p).component (point 3)).src_eq] at hsrc
  exact (by decide : (3 : A) ≠ 0) (nerveEquiv.symm.injective hsrc)

end

end WeakExponentialExponentMateExamples
