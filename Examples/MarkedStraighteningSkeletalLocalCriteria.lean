module

import all HigherToposTheory.Chapter3.MarkedStraighteningSkeletalLocalCriteria
import all HigherToposTheory.Chapter3.MarkedStraighteningSkeletalBases
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentModelData
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentDescent
import all HigherToposTheory.Chapter3.MarkedSharpSequentialRefinedTowers
import all HigherToposTheory.Chapter3.MarkedSharpRestrictedSequentialLabel
import all HigherToposTheory.Chapter3.MarkedSharpSequentialFatApex
import all HigherToposTheory.Chapter3.MarkedSharpSequentialRefinement
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import HigherToposTheory.Chapter2.JoyalBergnerSmallGeneration

/-!
The vertex stage of the walking simplex lacks its nondegenerate edge.
The next stage attaches that edge, and the original sharp comparison
uses the induced relabel along this transition.
-/

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSimplicialPresheafDiagram
open MarkedSimplicialPresheafDiagram.MarkedBarFamily
open SSet.relativeCellComplexOfMono

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev edgeBase : SSet.{u} := Δ[1]
private abbrev edgeStages := markedStraighteningSkeletalBases edgeBase.{u}
private abbrev edgeInitial := Subcomplex.ι (⊥ : edgeBase.{u}.Subcomplex)

private def edgeCell : Cell edgeInitial.{u} 1 where
  simplex := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  nonDegenerate := stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1
  notMem := by
    rintro ⟨⟨_, h⟩, _⟩
    exact h

private theorem edgeTransition_not_iso : ¬ IsIso (r edgeInitial.{u} 1) := by
  intro hi
  have : IsIso ((r edgeInitial.{u} 1).app (op ⦋1⦌)) :=
    ((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋1⦌)).map_isIso (r edgeInitial.{u} 1)
  let x : (skeletonOfMono edgeInitial.{u} 2 : SSet.{u}) _⦋1⦌ :=
    ⟨edgeCell.simplex, skeletonOfMono_obj_eq_top edgeInitial (by decide : 1 < 2) ▸ Set.mem_univ _⟩
  obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso ((r edgeInitial.{u} 1).app (op ⦋1⦌))).2 x
  have h := congrArg Subtype.val hy
  change y.val = edgeCell.simplex at h
  have hm : edgeCell.simplex ∈ (skeletonOfMono edgeInitial.{u} 1).obj (op ⦋1⦌) :=
    h ▸ y.property
  rcases (edgeCell.mem_skeletonOfMono_obj_iff.1 hm) with h | h
  · exact edgeCell.notMem h
  · exact (Nat.lt_irrefl 1) h

private theorem edgeStageOne_to_two
    (M : ∀ T : SSet.{u}, MarkedOriginalSharpModels T) :
    (M ((edgeStages.{u}).obj 2).left).Criterion := by
  obtain ⟨N, _, hC, _⟩ := JoyalBergner.exists_bergnerModelCategory_quillenEquivalence.{u}
  let := N
  let A := (∂Δ[1] : SSet.{u})
  have hA : (M A).Criterion :=
    markedOriginalCriterion_of_iso (markedStraighteningSkeletalStageIso A 1) _ _
      (markedOriginalCriterion_skeletalStageOne A M)
  have hB : (M edgeBase.{u}).Criterion := markedOriginalCriterion_simplex 1 _
  have hBoundary : (M (sigmaBoundary edgeInitial.{u} 1)).Criterion :=
    markedOriginalCriterion_coproduct _ (coproductIsCoproduct (fun _ : Cell edgeInitial.{u} 1 ↦ A))
      _ (fun _ ↦ M A) (fun _ ↦ hA)
  have hSimplex : (M (sigmaStdSimplex edgeInitial.{u} 1)).Criterion :=
    markedOriginalCriterion_coproduct _ (coproductIsCoproduct (fun _ : Cell edgeInitial.{u} 1 ↦ edgeBase.{u}))
      _ (fun _ ↦ M edgeBase.{u}) (fun _ ↦ hB)
  let T := (edgeStages.{u}.obj 2).left
  have ht : (M T).Criterion :=
    markedOriginalCriterion_of_iso (markedStraighteningSkeletalStageIso edgeBase.{u} 2).symm _ _ hB
  have he : (M T).RightEssentiallySurjective := by
    let := (M T).slice
    let := (M T).projective
    have := (M T).adjunction.right_isEquivalence_iff_criterion.2 ht
    infer_instance
  exact markedOriginalCriterion_skeletalSuccessor edgeBase.{u} 1 hC M hBoundary hSimplex
    (markedOriginalCriterion_skeletalStageOne edgeBase.{u} M) he

private theorem edgeStages_criterion (M : ∀ T : SSet.{u}, MarkedOriginalSharpModels T) :
    ∀ n, (M ((edgeStages.{u}).obj n).left).Criterion := by
  intro n
  match n with
  | 0 =>
    exact markedOriginalCriterion_initial
      ((Subcomplex.isInitialBot (X := edgeBase.{u})).ofIso
        (SSet.relativeCellComplex edgeBase.{u}).isoBot.symm) _
  | 1 => exact markedOriginalCriterion_skeletalStageOne edgeBase.{u} M
  | 2 => exact edgeStageOne_to_two M
  | n + 3 =>
      let : edgeBase.{u}.HasDimensionLT (n + 3) := edgeBase.{u}.hasDimensionLT_of_le 2 _ (by omega)
      exact markedOriginalCriterion_of_iso (markedStraighteningSkeletalStageIso edgeBase.{u} (n + 3)).symm
        (M edgeBase.{u}) _ (markedOriginalCriterion_simplex 1 (M edgeBase.{u}))

private theorem movingEdge_checkedComparison (M : ∀ T : SSet.{u}, MarkedOriginalSharpModels T)
    (F G : AmbientDg edgeBase.{u})
    (hF : letI := (M edgeBase.{u}).projective; IsCofibrant F ∧ IsFibrant F)
    (hG : letI := (M edgeBase.{u}).projective; IsFibrant G) :
    (¬ IsIso (r edgeInitial.{u} 1)) ∧
    (sequentialPredecessorMap (sequentialOriginalSharpTower edgeStages F G) 1 =
      markedRestrictedFatSharpEndLabelMap F G
        (Over.homMk (coherentRealization.map (r edgeInitial.{u} 1))
          (stageStepRealized edgeStages 1) :
            Over.mk (coherentRealization.map (sharpStageLabel edgeStages 1)) ⟶
              Over.mk (coherentRealization.map (sharpStageLabel edgeStages 2)))) ∧
    simplicialGeometricWeakEquivalences (coherentMarkedUnstraighteningOriginalSharpEnd F G) :=
  ⟨edgeTransition_not_iso, sequentialOriginalSharpTransition_eq edgeStages F G 1,
    geometricWeakEquivalence_originalSharpEnd_of_skeletalStages M (edgeStages_criterion M) F G hF hG⟩

end
end HigherToposTheory
