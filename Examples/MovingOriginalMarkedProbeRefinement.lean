module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeRadialBridge
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeStageBridge
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.CoherentComponentTransitions
import all Examples.BoundedHypercoverColimit
import all Examples.CoherentHypercoverIndex

/-! The two original refinements of the two-cell resolution move the same
literal map to different points of the actual completed probe stage. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex CoherentHypercoverIndex HoyoisDegreeZero HoyoisLocalizedComparison
open HypercoverIndexExample

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

private abbrev splitClass := ObjectClass.split HypercoverIndexExample.J HypercoverIndexExample.base

theorem moving_originalProbeRefinement_points :
    ∃ (a b : Index splitClass) (r s : a ⟶ b) (K : KanCat.{0})
      (v : b.obj.left ⟶ (Functor.const (Codiscrete Bool)ᵒᵖ).obj K.obj),
      (originalProbeRefinement K r).hom.app (op ⦋0⦌) (originalProbeStagePoint K v) ≠
        (originalProbeRefinement K s).hom.app (op ⦋0⦌) (originalProbeStagePoint K v) := by
  let a := ofAugmentation splitClass source.obj.hom
    (HypercoverFiniteRefinementExample.Split.id_isSplitHypercover HypercoverIndexExample.base HypercoverIndexExample.J)
  let b := ofAugmentation splitClass target.obj.hom
    (SplitHypercoverResolution.isSplitHypercover_toBase_comp HypercoverIndexExample.J (𝟙 HypercoverIndexExample.Y)
      StrictLocalLifting.StrictLocalAcyclic.id)
  obtain ⟨l, hl⟩ := HypercoverIndexExample.moving
  let r₀ := (vertexEquiv source target).symm (SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ l))
  let s₀ := (vertexEquiv source target).symm (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ l))
  let r : a ⟶ b := ObjectProperty.homMk r₀.hom
  let s : a ⟶ b := ObjectProperty.homMk s₀.hom
  have hrs : r₀ ≠ s₀ := fun h =>
    hl (SSet.yonedaEquiv.injective ((vertexEquiv source target).symm.injective h))
  let K := DerivedHypercoverColimit.toKan.obj (complete b)
  let v := (colimConstAdj.homEquiv b.obj.left K.obj) (exInfinityUnit.app (colimit b.obj.left))
  refine ⟨a, b, r, s, K, v, ?_⟩
  change (spacesHom (sourceStageRefinement K r)).hom.app (op ⦋0⦌)
      (originalComparisonStagePoint K b v) ≠
    (spacesHom (sourceStageRefinement K s)).hom.app (op ⦋0⦌) (originalComparisonStagePoint K b v)
  rw [originalStageRefinement_point, originalStageRefinement_point]
  intro hp
  have hm : r.hom.left ≫ v = s.hom.left ≫ v := by
    let D := simplicialPresheafMappingSpace a.obj.left (constantCoefficient K.obj)
    let := mono_exInfinityUnit_app D
    let hMono : Mono ((exInfinityUnit.app D).app (op ⦋0⦌)) :=
      (NatTrans.mono_iff_mono_app _).1 inferInstance _
    let e := eqToIso (congrArg (fun x => (spaces.vertexEquiv x).obj)
      (largeStrictDiagram_stage K a)) ≪≫ liftedSpaceValueIso (stageKan (constantCoefficient K.obj) a)
    apply (simplicialPresheafMappingVertexEquiv _ _).injective
    apply (mono_iff_injective ((exInfinityUnit.app D).app (op ⦋0⦌))).1 hMono
    apply ULift.up_injective
    exact (mono_iff_injective (e.inv.app (op ⦋0⦌))).1 inferInstance hp
  apply hrs
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  apply HypercoverIndexExample.colimMap_injective
  have h := congrArg ((colimConstAdj.homEquiv a.obj.left K.obj).symm) hm
  rw [colimConstAdj.homEquiv_naturality_left_symm,
    colimConstAdj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply] at h
  let := mono_exInfinityUnit_app (colimit b.obj.left)
  exact (cancel_mono (exInfinityUnit.app (colimit b.obj.left))).1 h

end
end HigherToposTheory.HoyoisEquivalenceRecognition
