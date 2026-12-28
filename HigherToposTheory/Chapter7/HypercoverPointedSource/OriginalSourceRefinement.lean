module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiteralComponentStageFunctor
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.OriginalRefinementComponents
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence
import HigherToposTheory.Chapter7.SheafSectionsMapClasses

/-! Read a strict refinement on the actual completed source and its colimit cone. -/

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero
open HoyoisLocalizedComparison HoyoisDegreeZero HypercoverDisplayedColimit CoherentHypercoverIndex HypercoverIndex CoherentHypercoverIndex
open HypercoverExInfinity
open CategoryTheory.CartesianMonoidalCategory (whiskerRight_fst)

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) {a b : Index (ObjectClass.split J X)}

private abbrev L := SSet.uliftFunctor.{u + 1, u}

private abbrev sourceRefinement (r : a ⟶ b) : Edge (originalLiftedStage b) (originalLiftedStage a) :=
  (edgeULiftUp.{u + 2} (literalRefinementEdge r)).ofEq
    (originalLiftedStage_eq b).symm (originalLiftedStage_eq a).symm

private abbrev sourceStageRefinement (r : a ⟶ b) :=
  (sourceRefinement r).map (largeStrictDiagram K)

/-- The refinement in the lifted coherent source acts by the completed
precomposition of the original strict presheaf map. -/
theorem originalStageRefinement_raw (r : a ⟶ b) :
    rawToStage (largeStrictDiagram_stage K b) ≫ (spacesHom (sourceStageRefinement K r)).hom =
      L.map (simplicialPresheafMappingPrecomp (constantCoefficient K.obj) r.hom.left) ≫
        rawToStage (largeStrictDiagram_stage K a) := by
  let g := simplicialPresheafMappingPrecomp (constantCoefficient K.obj) r.hom.left
  let f : completedKan _ ⟶ completedKan _ := ObjectProperty.homMk (exInfinity.map g)
  let e := (coherentNerveEdgeEquiv (C := CK.{u}) (completedKan _) (completedKan _)).symm
    (ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} f)))
  refine rawToStage_edge _ _ _ e g (Equiv.apply_symm_apply _ _) ?_
  change spacesValueUniverseLift.app (op ⦋1⦌) (ULift.up
    ((mappingSpaces (A := ObjectClass.split J X) (constantCoefficient K.obj)).app (op ⦋1⦌) (completedRefinementSimplex r))) = _
  rw [mappingSpaces_completedRefinement]
  have he := ordinaryIntervalEdge_lift f
  have hs : (ordinaryIntervalEdge f : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) =
      SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge := by
    rfl
  rw [hs] at he
  have hv := congrArg SSet.yonedaEquiv he
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hv
  change spacesValueUniverseLift.app (op ⦋1⦌) (ULift.up (spacesEdgeOfHom f).edge) = _
  let E := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
  change (liftedSimplicialNerveMap kanValueUniverseLift).app (op ⦋1⦌)
    (ULift.up (E.inv.app (op ⦋1⦌) (spacesEdgeOfHom f).edge)) =
    (liftedSimplicialNerveMap kanValueUniverseLift).app (op ⦋1⦌)
      (ULift.up (SSet.yonedaEquiv e.val))
  apply congrArg (fun w => (liftedSimplicialNerveMap kanValueUniverseLift).app (op ⦋1⦌)
    (ULift.up w))
  change E.inv.app (op ⦋1⦌) (spacesEdgeOfHom f).edge = SSet.yonedaEquiv e.val
  rw [← hv, E.hom_inv_id_app_apply]

private theorem precomp_mappingVertex (r : a ⟶ b)
    (v : b.obj.left ⟶ constantCoefficient K.obj) :
    (simplicialPresheafMappingPrecomp (constantCoefficient K.obj) r.hom.left).app (op ⦋0⦌)
      (simplicialPresheafMappingVertexEquiv _ _ v) =
    simplicialPresheafMappingVertexEquiv _ _ (r.hom.left ≫ v) := by
  change presheafTensorMapLeft r.hom.left Δ[0] ≫ (presheafTensorFst _ Δ[0] ≫ v) =
    presheafTensorFst _ Δ[0] ≫ r.hom.left ≫ v
  have h : presheafTensorMapLeft r.hom.left Δ[0] ≫ presheafTensorFst _ Δ[0] =
      presheafTensorFst _ Δ[0] ≫ r.hom.left := by
    apply NatTrans.ext
    funext T
    exact whiskerRight_fst _ _
  rw [← Category.assoc, h, Category.assoc]

/-- The point moves by literal precomposition under the actual refinement edge. -/
theorem originalStageRefinement_point (r : a ⟶ b)
    (v : b.obj.left ⟶ constantCoefficient K.obj) :
    (spacesHom (sourceStageRefinement K r)).hom.app (op ⦋0⦌)
      (originalComparisonStagePoint K b v) = originalComparisonStagePoint K a (r.hom.left ≫ v) := by
  have h := congrArg (fun f => f.app (op ⦋0⦌)
    (ULift.up (simplicialPresheafMappingVertexEquiv _ _ v)))
    (originalStageRefinement_raw K r)
  change (spacesHom (sourceStageRefinement K r)).hom.app (op ⦋0⦌)
    (originalComparisonStagePoint K b v) =
    (rawToStage (largeStrictDiagram_stage K a)).app (op ⦋0⦌)
      (ULift.up ((simplicialPresheafMappingPrecomp (constantCoefficient K.obj)
        r.hom.left).app (op ⦋0⦌) (simplicialPresheafMappingVertexEquiv _ _ v))) at h
  rw [precomp_mappingVertex K r v] at h
  exact h

private theorem sourceCone_refinement_class (r : a ⟶ b) :
    homMk (sourceStageRefinement K r) ≫ homMk (originalComponentLeg K a) =
      homMk (originalComponentLeg K b) := by
  let T := largeComparisonIndex J X
  have naturality (q : simplicialRightCone T ⟶ spaces.{u + 1}) (D : T ⟶ spaces.{u + 1})
      (z : spaces.{u + 1} _⦋0⦌) (hb : colimitConeDiagram q = D)
      (hz : colimitConeApex q = z) (i j : T _⦋0⦌) (e : Edge i j) :
      homMk (e.map D) ≫ homMk ((colimitConeLeg q j).ofEq
        (congrArg (fun f : T ⟶ spaces.{u + 1} => f.app (op ⦋0⦌) j) hb) hz) =
      homMk ((colimitConeLeg q i).ofEq
        (congrArg (fun f : T ⟶ spaces.{u + 1} => f.app (op ⦋0⦌) i) hb) hz) := by
    subst D z
    exact homMk_map_comp_homMk_colimitConeLeg q e
  let h := spaceColimitFunctor_vertex (largeStrictDiagram (J := J) (X := X) K)
  exact naturality (HoyoisDegreeZero.sourceCone K) (largeStrictDiagram K)
    (originalComparisonSource K) h.1 h.2.2.symm _ _ (sourceRefinement r)

/-- The literal refinement and the two original legs bound a triangle of
the actual completed source cone. -/
theorem originalSourceLeg_refinement (r : a ⟶ b) :
    Nonempty (Edge.CompStruct (sourceStageRefinement K r) (originalComponentLeg K a)
      (originalComponentLeg K b)) := by
  exact compStruct_of_homMk_comp_eq (sourceCone_refinement_class K r)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
