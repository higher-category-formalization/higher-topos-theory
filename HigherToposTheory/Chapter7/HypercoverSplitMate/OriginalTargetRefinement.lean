module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.CompletedMarkedAugmentation
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiteralComponentStageFunctor
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.OriginalRefinementComponents
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence

/-! Identify the actual target edge of a strict refinement with completed
precomposition, so the native augmentation square can be used on paths. -/

open CategoryTheory EnrichedCategory Opposite SSet HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison HoyoisDegreeZero HypercoverIndex CoherentHypercoverIndex
open LocalModelStructure

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

private abbrev targetRefinement {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :=
  ((edgeULiftUp.{u + 2} (literalRefinementEdge r)).ofEq
    (originalLiftedStage_eq b).symm (originalLiftedStage_eq a).symm).map
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (localDiagram M dM K) ≫ spacesValueUniverseLift.{u})

private theorem targetRefinement_eq {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    (spacesHom (targetRefinement M dM K r)).hom = completedMarkedRestriction M dM K r := by
  let g := simplicialPresheafMappingPrecomp (localCoefficient M dM K.obj) r.hom.left
  let f : localStageKan M dM K b ⟶ localStageKan M dM K a :=
    ObjectProperty.homMk (exInfinity.map g)
  let e := (coherentNerveEdgeEquiv (C := CK.{u}) (localStageKan M dM K b)
    (localStageKan M dM K a)).symm (ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} f)))
  have h := kanLiftChart_edge (targetRefinement M dM K r) (largeLocalDiagram_stage M dM K b)
    (largeLocalDiagram_stage M dM K a) e f (Equiv.apply_symm_apply _ _) (by
      change spacesValueUniverseLift.app (op ⦋1⦌) (ULift.up
        ((mappingSpaces (A := ObjectClass.split J X) (localCoefficient M dM K.obj)).app (op ⦋1⦌) (completedRefinementSimplex r))) = _
      rw [mappingSpaces_completedRefinement]
      have he := ordinaryIntervalEdge_lift f
      change e.val ≫ (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).hom =
        SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge at he
      have hv := congrArg SSet.yonedaEquiv he
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hv
      let E := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
      change (liftedSimplicialNerveMap kanValueUniverseLift).app (op ⦋1⦌)
        (ULift.up (E.inv.app (op ⦋1⦌) (spacesEdgeOfHom f).edge)) =
        (liftedSimplicialNerveMap kanValueUniverseLift).app (op ⦋1⦌)
          (ULift.up (SSet.yonedaEquiv e.val))
      rw [← hv, E.hom_inv_id_app_apply])
  apply (cancel_epi (localChart M dM K b)).1
  exact h.trans (IsIso.hom_inv_id_assoc _ _).symm

/-- The underlying Kan map of the actual lifted target refinement acts
on uncompleted coefficient maps by the literal strict precomposition. -/
private theorem targetRefinement_raw {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    rawLocalStage M dM K b ≫ (spacesHom (targetRefinement M dM K r)).hom =
      (SSet.uliftFunctor.{u + 1, u}).map
        (simplicialPresheafMappingPrecomp (localCoefficient M dM K.obj) r.hom.left) ≫
      rawLocalStage M dM K a := by
  rw [targetRefinement_eq]
  exact completedMarkedRestriction_raw M dM K r

/-- The augmentation and the actual coherent refinement have a strict square
as maps of Kan complexes. -/
private theorem targetRefinement_augmentation {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    (spacesHom (originalStageAugmentation M dM K b)).hom ≫ (spacesHom (targetRefinement M dM K r)).hom =
      (spacesHom (originalStageAugmentation M dM K a)).hom := by
  rw [targetRefinement_eq]
  exact completedMarkedRestriction_augmentation M dM K r

end

end HigherToposTheory.HoyoisEquivalenceRecognition
