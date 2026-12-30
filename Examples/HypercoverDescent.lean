module

import HigherToposTheory.Chapter6.HypercoverDescent
import HigherToposTheory.Chapter6.ConstantHypercoverings
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.TruncatedHomotopyDetection
import HigherToposTheory.Chapter7.SheafTopos

/-!
# An ineffective hypercover in a slice of sheaves on the pseudosphere

The constant hypercover at a specified ∞-connective nonequivalence lies in the original slice.
The original realization represents the same morphism, which the ordinary hypercover
localization inverts although it is not an equivalence before localization.
-/

open Opposite SSet HigherToposTheory
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

noncomputable section

private abbrev PseudoSphereSheaves : SSet.{1} :=
  sheavesOfSpace (ULift.{1} (ULift.{0} PseudoSphere)) spaces.{0}

example : ∃ (a x : PseudoSphereSheaves _⦋0⦌) (e : Edge a x),
    SSet.yonedaEquiv.symm e.edge ∈ hypercoverRealizationArrows PseudoSphereSheaves ∧
    IsHypercovering (SSet.const (overcategoryVertex e)) ∧
    (¬ IsEffectiveHypercovering (SSet.const (overcategoryVertex e))) ∧
    ∃ L : PseudoSphereSheaves ⟶ (fullSubcategory PseudoSphereSheaves
        (hypercompleteObjects PseudoSphereSheaves) : SSet.{1}),
      IsLocalizationAt (fun _ _ f ↦
        SSet.yonedaEquiv.symm f.edge ∈ hypercoverRealizationArrows PseudoSphereSheaves) L ∧
      CategoryTheory.IsIso (homMk (e.map L)) := by
  let hX := isInfinityTopos_sheavesOfSpace (ULift.{1} (ULift.{0} PseudoSphere))
  let := hX.quasicategory_ambient
  obtain ⟨a, x, e, hConn, _, _, hNontrunc⟩ :=
    exists_infinityConnective_not_isTruncatedMorphism_sheavesOfSpace_pseudoSphere.{0}
  let := quasicategory_simplicialOvercategory
    (SSet.const x : (Δ[0] : SSet.{1}) ⟶ PseudoSphereSheaves)
  let z := overcategoryVertex e
  have hz : IsNConnectiveObject ⊤ z := (hX.isNConnectiveObject_overcategoryVertex_iff e ⊤).2 hConn
  have hCover := (isInfinityTopos_simplicialOvercategory hX x).isHypercovering_const hz
  have hVertex : (SSet.const z : AugmentedSimplicialObjectIn _).app (op ⦋0⦌)
      augmentedEmptyVertex = z := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, SSet.comp_const, SSet.yonedaEquiv_symm_zero]
  have hArrow : SSet.yonedaEquiv.symm e.edge ∈ hypercoverRealizationArrows PseudoSphereSheaves :=
    ⟨a, x, e, Equiv.apply_symm_apply _ _, _, hCover, _, isGeometricRealization_const z, hVertex⟩
  refine ⟨a, x, e, hArrow, hCover, ?_, ?_⟩
  · intro hEff
    have hFinal := hEff.isFinal_of_isGeometricRealization (isGeometricRealization_const z)
    rw [hVertex] at hFinal
    have he : CategoryTheory.IsIso (homMk e) := (isFinal_overcategoryVertex_iff e).1 hFinal
    exact hNontrunc (-2) ((isTruncatedMorphism_neg_two_iff_isIso e).2 he)
  · obtain ⟨L, hL⟩ := hX.exists_isLocalizationAt_hypercoverRealizationArrows
    exact ⟨L, hL, hL.1 e hArrow⟩
