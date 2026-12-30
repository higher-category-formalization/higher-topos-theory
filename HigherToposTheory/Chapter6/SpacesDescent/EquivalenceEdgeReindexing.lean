module

import all HigherToposTheory.Chapter6.SpacesDescent.EquivalenceEdgeSliceRestrictions
import all HigherToposTheory.Chapter6.SpacesDescent.OverEdgePostcomposeCylinder
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
import HigherToposTheory.Chapter2.CartesianFibrationEquivalence

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (lift snd lift_snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open DisjointCoproductPullback

set_option backward.isDefEq.respectTransparency false

/-- Cartesian reindexing along an equivalence edge can itself be presented
by a categorical equivalence of the two actual original overcategories. -/
theorem exists_sliceReindexing_of_equivalenceEdge {C : SSet.{u}} [C.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ C)
    (he : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv e)))) :
    ∃ g, (slicePullbackCorrespondence e).IsAssociatedRight g ∧ categoricalEquivalences g := by
  let p := arrowEndpoint C 1
  let M := slicePullbackCorrespondence e
  let r := overEdgeToTarget e
  let A := simplicialOvercategory (edgeEndpointPoint e 1)
  have hr : categoricalEquivalences r := categoricalEquivalences_overEdgeToTarget_of_invStruct e
    ((isIso_homMk_iff_nonempty_invStruct _).1 he)
  have hrCart : IsCartesianFibration r :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
      (isRightFibration_simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (edgeVertex_δ_zero e))).1
  have hrTriv : trivialKanFibrations r :=
    (isCategoricalEquivalence_iff_trivialKanFibrations_of_isCartesianFibration r hrCart).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences r).2 hr)
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hrTriv
  obtain ⟨k, hk⟩ := exists_section_of_rlp_monomorphisms hrTriv
  let g := k ≫ overEdgeToSource e
  have hg : categoricalEquivalences g := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_postcomp _ _ hr (hk.symm ▸ categoricalEquivalences.id_mem A))
    (categoricalEquivalences_overEdgeToSource e)
  let H : A ⊗ Δ[1] ⟶ pullback p e :=
    pullback.lift (arrowsOfOverEdge k) (snd _ _) (arrowsOfOverEdge_over k)
  have face (i : Fin 2) (δ : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (hδ : δ = SSet.const (stdSimplex.obj₀Equiv.symm i)) (h : δ ≫ e = edgeEndpointPoint e i) :
      IntervalCorrespondence.intervalFace A i ≫ H =
        (k ≫ simplicialOvercategoryRestrict δ h) ≫ overcategoryToFixedTargetArrowFiber _ ≫
          (SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫ pullback.fst _ _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, arrowsOfOverEdge_face k i δ hδ h]
      simp only [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
        Iso.inv_hom_id_assoc]
      rfl
    · rw [Category.assoc, pullback.lift_snd, lift_snd]
      simp only [Category.assoc, pullback.condition, SSet.comp_const]
  refine ⟨g, ⟨⟨H, pullback.lift_snd _ _ _, ?_, ?_⟩, fun x => ?_⟩, hg⟩
  · have h := face 0 _ stdSimplex.δ_one_eq_const (edgeVertex_δ_one e)
    change _ = (k ≫ overEdgeToSource e) ≫ _ at h
    exact h
  · have h := face 1 _ stdSimplex.δ_zero_eq_const (edgeVertex_δ_zero e)
    change _ = (k ≫ r) ≫ _ at h
    rw [hk, Category.id_comp] at h
    exact h
  · apply HigherToposTheory.isCartesianEdge_of_isPullback (IsPullback.of_hasPullback p e)
    rw [Category.assoc, pullback.lift_fst]
    have hBase : IsEquivalenceEdge ((IntervalCorrespondence.intervalEdge x ≫ arrowsOfOverEdge k) ≫ p) := by
      rw [Category.assoc, arrowsOfOverEdge_over, ← Category.assoc, IntervalCorrespondence.intervalEdge, lift_snd,
        Category.id_comp]
      exact he
    apply (HigherToposTheory.isCartesianEdge_arrowTarget_iff_isEquivalenceEdge _ hBase).2
    obtain ⟨y, hy⟩ := arrowsOfOverEdge_source_const k x
    rw [Category.assoc, hy]
    exact ColimitTransformation.isIso_homMk_const _ _ rfl

end
end HigherToposTheory
