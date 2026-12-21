module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.LeftComparison
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.RightRestriction
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.FixedSourceIdentity
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.CommonRowCylinder

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed SSet Opposite
open HigherToposTheory HigherToposTheory.CartesianIntervalCorrespondence
open LeanFormalizations.Quasicategories (IsInitial)
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories
noncomputable section
set_option backward.isDefEq.respectTransparency false

open RightExtensionCylinder

private theorem rightComparisonVertex_initial {C D : SSet.{u}} [C.Quasicategory]
    (g : D ⟶ C) :
    IsInitial _ (fixedRestrictionVertex (sourceIn g) (𝟙 C) (comparison g ≫ sourceCoordinate g)
      (sourceIn_comparison_sourceCoordinate g)) := by
  let v := fixedRestrictionVertex (sourceIn g) (𝟙 C) (comparison g ≫ sourceCoordinate g)
    (sourceIn_comparison_sourceCoordinate g)
  let e := rightRestrictionIso g
  have hv : e.hom.app _ v = fixedSourceIdentityVertex _ := by
    apply SSet.yonedaEquiv.symm.injective
    have hv' : SSet.yonedaEquiv (SSet.yonedaEquiv.symm v ≫ e.hom) = e.hom.app _ v := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [← hv', Equiv.symm_apply_apply]
    apply (LeanFormalizations.Quasicategories.fixedSourceArrowsHomEquiv _).injective
    apply Subtype.ext
    rw [fixedSourceIdentityVertex_cylinder]
    exact rightRestrictionIso_identity_cylinder g
  have hMapped : IsInitial _ (e.hom.app _ v) :=
    hv.symm ▸ isInitial_fixedSourceIdentityVertex _
  have h : IsInitial _ (e.inv.app _ (e.hom.app _ v)) :=
    (isInitial_iff_of_trivialKanFibrations (trivialKanFibrations.of_isIso e.inv)
      (e.hom.app _ v)).1 hMapped
  have eq : e.inv.app _ (e.hom.app _ v) = v := by
    change (e.hom ≫ e.inv).app _ v = _
    rw [Iso.hom_inv_id]
    rfl
  change IsInitial _ v
  exact eq ▸ h

/-- The supplied universal adjunction unit is strongly initial in the strict
restriction fiber for the original left extension cylinder. -/
theorem isInitial_leftUnitVertex {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit) :
    IsInitial _ (leftUnitVertex η) := by
  let s := LeftExtensionCylinder.sourceIn f
  let t := sourceIn g
  let r := comparison g
  let z := sourceCoordinate g
  obtain ⟨p, hp, hSource, hPrism, hTarget⟩ := exists_leftUnitCylinderComparison η hη
  have hs : s ≫ (p ≫ z) = 𝟙 C := by
    rw [← Category.assoc, hSource, sourceInclusion_sourceCoordinate]
  have ht : t ≫ (r ≫ z) = 𝟙 C := sourceIn_comparison_sourceCoordinate g
  let : Mono s := mono_of_mono_fac hs
  let : Mono t := mono_of_mono_fac ht
  have hst : s ≫ p = t ≫ r := hSource.trans (sourceIn_comparison g).symm
  obtain ⟨Q, i, j, q, hi, hj, h, hP, hR, _⟩ :=
    commonCylinderUnder s t p r hp (categoricalEquivalences_comparison g) hst
  let a := q ≫ z
  have hsa : (s ≫ i) ≫ a = 𝟙 C := by
    rw [Category.assoc, show i ≫ a = p ≫ z from (Category.assoc _ _ _).symm.trans (congrArg (· ≫ z) hP)]
    exact hs
  let x := SSet.yonedaEquiv (curry (fst C (Δ[0] : SSet.{u}) ≫ 𝟙 C))
  let v := fixedRestrictionVertex (s ≫ i) (𝟙 C) a hsa
  have hLeft : i ≫ a = leftUnitExtension η := by
    change i ≫ q ≫ z = _
    rw [← Category.assoc, hP]
    apply (LeftExtensionCylinder.isPushout f).hom_ext
    · exact hPrism.trans ((LeftExtensionCylinder.isPushout f).inl_desc _ _ _).symm
    · exact hTarget.trans ((LeftExtensionCylinder.isPushout f).inr_desc _ _ _).symm
  have hRight : j ≫ a = r ≫ z := by
    change j ≫ q ≫ z = _
    rw [← Category.assoc, hR]
  have hVLeft :
      (fixedRestrictionMap s i x).app _ v = leftUnitVertex η := by
    dsimp only [v]
    rw [fixedRestrictionVertex_map, leftUnitVertex_eq_fixedRestrictionVertex]
    congr 1
  have hVRight :
      (fixedRestrictionMap t j x).app _ (h ▸ v) =
        fixedRestrictionVertex t (𝟙 C) (r ≫ z) ht := by
    dsimp only [v]
    rw [fixedRestrictionVertex_transport, fixedRestrictionVertex_map]
    congr 1
  have hInit := initial_fixedRestriction_via_common s t i j h hi hj x v
  rw [hVLeft, hVRight] at hInit
  exact hInit.2 (rightComparisonVertex_initial g)

end
end HigherToposTheory.AdjointFunctorCategories
