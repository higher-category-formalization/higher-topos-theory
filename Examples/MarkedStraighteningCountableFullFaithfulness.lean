module

import all HigherToposTheory.Chapter3.MarkedStraighteningCountableFullFaithfulness
import all HigherToposTheory.Chapter3.MarkedStraighteningFiniteSkeletalAssembly
import all HigherToposTheory.Chapter3.MarkedStraighteningSkeletalLocalCriteria
import all HigherToposTheory.Chapter3.MarkedOriginalObjectModelData
import all HigherToposTheory.Chapter3.MarkedSharpSequentialRefinedTowers
import all HigherToposTheory.Chapter3.MarkedSharpRestrictedSequentialLabel
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpScalarComparison
import all HigherToposTheory.Chapter3.MarkedUnstraighteningFamilies
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction
import all Examples.MarkedStraighteningSkeletalLocalCriteria

/-!
The literal vertex-to-edge stage of the walking simplex is nonconstant.
For an edge of the original sharp end, both vertex restrictions commute
with original unstraightening of the parameterized family.
-/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram MarkedSimplicialPresheafDiagram.MarkedBarFamily
open SSet.relativeCellComplexOfMono

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private def edgeModelFamily : MarkedOriginalObjectModelData.{u} :=
  exists_markedOriginalCriterion_allSkeletalStages.{u}.choose

private theorem edgeModelFamily_stage (n : ℕ) :
    edgeModelFamily.{u}.Criterion ((SSet.relativeCellComplex edgeBase.{u}).F.obj n) :=
  exists_markedOriginalCriterion_allSkeletalStages.{u}.choose_spec n edgeBase.{u}

private theorem edgeParameterFaces_ne :
    (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≠ stdSimplex.δ 1 := by
  intro h
  have hFaces : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.δ 1 :=
    stdSimplex.fullyFaithful.map_injective h
  have hVertices := congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0) hFaces
  exact (by decide : (1 : Fin 2) ≠ 0) hVertices

private theorem movingEdge_countableFullFaithfulness
    (F G : AmbientDg edgeBase.{u})
    (hF : letI := edgeModelFamily.{u}.projective (coherentRealization.obj edgeBase.{u})
      IsCofibrant F ∧ IsFibrant F)
    (hG : letI := edgeModelFamily.{u}.projective (coherentRealization.obj edgeBase.{u}); IsFibrant G)
    (t : (Δ[1] : SSet.{u}) ⟶ markedSharpDiagramEnd F G) :
    let U := coherentMarkedUnstraighteningFunctor (𝟙 (coherentRealization.obj edgeBase.{u}))
    let v := coherentMarkedUnstraighteningOriginalSharpEnd F G
    (¬ IsIso (r edgeInitial.{u} 1)) ∧
    ((stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≠ stdSimplex.δ 1) ∧
    (sequentialPredecessorMap (sequentialOriginalSharpTower edgeStages F G) 1 =
      markedRestrictedFatSharpEndLabelMap F G
        (Over.homMk (coherentRealization.map (r edgeInitial.{u} 1))
          (stageStepRealized edgeStages 1) :
          Over.mk (coherentRealization.map (sharpStageLabel edgeStages 1)) ⟶
            Over.mk (coherentRealization.map (sharpStageLabel edgeStages 2)))) ∧
    simplicialGeometricWeakEquivalences v ∧
    (∀ i : Fin 2,
      (sharpMapOverEquiv Δ[0] (U.obj F) (U.obj G) ((stdSimplex.δ i ≫ t) ≫ v)).val =
        sharp.map (stdSimplex.δ i) ▷ (U.obj F).left ≫
          (markedUnstraighteningSharpFamily
            ((markedOriginalSharpScalarIso (sharp.obj Δ[1]) F).inv ≫
              markedSharpEndFamilies F G Δ[1] t)).left) ∧
    (let M := edgeModelFamily.{u}
     letI := M.slice edgeBase.{u}
     letI := M.projective (coherentRealization.obj edgeBase.{u})
     let q := M.quillen edgeBase.{u}
     q.rightDerived.Full ∧ q.rightDerived.Faithful ∧ q.WeakEquivalenceCriterion) := by
  let M := edgeModelFamily.{u}
  refine ⟨edgeTransition_not_iso, edgeParameterFaces_ne, sequentialOriginalSharpTransition_eq edgeStages F G 1,
    originalSharpEnd_geometric_of_skeletalCriteria (M.sharpModels edgeBase.{u})
      (fun n ↦ M.sharpModels ((SSet.relativeCellComplex edgeBase.{u}).F.obj n))
      edgeModelFamily_stage F G hF hG, ?_, ?_⟩
  · intro i
    rw [Category.assoc, sharpMapOverEquiv_comp, coherentMarkedUnstraighteningOriginalSharpEnd_parameter]
  · let := M.slice edgeBase.{u}
    let := M.projective (coherentRealization.obj edgeBase.{u})
    let q := M.quillen edgeBase.{u}
    have hStage := edgeModelFamily_stage.{u} 2
    have hFinite : q.WeakEquivalenceCriterion :=
      markedOriginalCriterion_of_iso (markedStraighteningSkeletalStageIso edgeBase.{u} 2)
        (M.sharpModels _) (M.sharpModels _) hStage
    let : q.rightDerived.IsEquivalence := q.right_isEquivalence_iff_criterion.2 hFinite
    obtain ⟨hFull, hFaithful⟩ :=
      markedOriginalRightFullyFaithful_of_skeletalStages M edgeBase.{u} edgeModelFamily_stage
    exact ⟨hFull, hFaithful,
      markedOriginalCriterion_of_skeletalStages M edgeBase.{u} edgeModelFamily_stage inferInstance⟩

end
end HigherToposTheory
