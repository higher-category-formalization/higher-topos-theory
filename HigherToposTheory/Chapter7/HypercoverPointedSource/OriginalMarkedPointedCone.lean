module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedConeVertices
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedFamilyLift
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedPointedApex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.ActualPointedSourceCone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.PointedKanVertex

/-! One colimiting pointed right cone keeps the entire prescribed
original strict marking family, including the radial apex. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HoyoisLocalizedComparison HypercoverIndex CoherentPointedReindexing

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))
  (v : a.obj.left ⟶ constantCoefficient K.obj)

private abbrev markedWithApex := MarkedSource a ⊕ PUnit.{u+3}

private def markedWithApex_vertex : markedWithApex a → (simplicialUndercategory (qVertex a)) _⦋0⦌ :=
  Sum.elim (originalMarkedConeBaseVertex a) (fun _ => originalMarkedConeApexVertex a)

private theorem markedWithApex_vertex_injective : Function.Injective (markedWithApex_vertex a) := by
  rintro (j | ⟨⟩) (k | ⟨⟩) h
  · exact congrArg Sum.inl (originalMarkedConeBaseVertex_injective a h)
  · exact False.elim (originalMarkedConeBase_ne_apex a j h)
  · exact False.elim (originalMarkedConeBase_ne_apex a k h.symm)
  · rfl

private def markedWithApex_value : markedWithApex a → KanCat.{u+1} :=
  Sum.elim (fun j : MarkedSource a =>
    spaces.vertexEquiv ((largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage j.obj.left)))
    (fun _ => spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K))

private abbrev markedWithApex_map (i : markedWithApex a) :
    spaces.vertexEquiv ((largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage a)) ⟶ markedWithApex_value K a i :=
  match i with
  | .inl j => spacesHom (sourceStageRefinement K j.obj.hom)
  | .inr _ => spacesHom (originalComponentLeg K a)

private theorem markedWithApex_readback (i : markedWithApex a) :
    (simplicialUndercategoryHomEquiv (qVertex a) Δ[0]
      (SSet.const (markedWithApex_vertex a i))).val ≫ sourceCone K =
      kanEdgeJoin (markedWithApex_map K a i) := by
  cases i with
  | inl j => exact originalMarkedConeBase_readback K a j
  | inr w =>
    change (simplicialUndercategoryHomEquiv (qVertex a) Δ[0]
      (SSet.const (originalMarkedConeApexVertex a))).val ≫ sourceCone K = _
    rw [originalMarkedConeApex_const]
    exact actualSourceConeRadial_readback K a

private abbrev originalStrictMarkPoint (j : MarkedSource a) :=
  originalComparisonStagePoint K j.obj.left (j.obj.hom.hom.left ≫ v)

private theorem originalStrictMarkPoint_comp (j : MarkedSource a) :
    actualSourceStagePointMap K a v ≫ spacesHom (sourceStageRefinement K j.obj.hom) =
      pointHom (Y := markedWithApex_value K a (.inl j)) (originalStrictMarkPoint K a v j) := by
  apply ObjectProperty.hom_ext
  let g := spacesHom (sourceStageRefinement K j.obj.hom)
  change SSet.const (originalComparisonStagePoint K a v) ≫ g.hom = SSet.const (originalStrictMarkPoint K a v j)
  exact (SSet.const_comp _ _).trans (congrArg SSet.const (originalStageRefinement_point K j.obj.hom v))

private theorem kanPointVertex_join {Y : KanCat.{u+1}} (f : onePointSpace.{u+1} ⟶ Y) :
    (simplicialUndercategoryHomEquiv onePointSpaceVertex Δ[0] (SSet.const (kanPointVertex f))).val =
      kanEdgeJoin f := by
  change (simplicialUndercategoryHomEquiv _ Δ[0] (SSet.const (underVertexOfEdge (spacesEdgeOfHom f)))).val = _
  rw [← SSet.yonedaEquiv_symm_zero (underVertexOfEdge (spacesEdgeOfHom f))]
  dsimp only [underVertexOfEdge]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

private theorem sourcePointedRightCone_base_const (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) (j : MarkedSource a) :
    SSet.const (X := Δ[0]) (strictMarkVertex a j) ≫ colimitConeDiagram (sourcePointedRightCone K a v l) =
      SSet.const (originalMarkedConeBaseVertex a j) ≫ pointedDiagram (actualSourceCoconeBasepoint K a v) l := by
  change SSet.const (strictMarkVertex a j) ≫ simplicialRightConeDiagram.app _ ≫
    markedRightCone _ ≫ pointedDiagram _ _ = _
  rw [← Category.assoc (simplicialRightConeDiagram.app _), ← Category.assoc (SSet.const (strictMarkVertex a j)),
    SSet.const_comp]
  rfl

/-- A single colimiting lift in the actual pointed source reads each
strict marked vertex and the original apex at their literal Kan points. -/
theorem exists_originalMarkedPointedCone :
    ∃ l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v),
      IsColimitDiagram (sourcePointedRightCone K a v l) ∧
      colimitConeApex (sourcePointedRightCone K a v l) =
        kanPointVertex (pointHom (Y := spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)) (sourceApexPoint K a v)) ∧
      (∀ j : MarkedSource a,
        (colimitConeDiagram (sourcePointedRightCone K a v l)).app (op ⦋0⦌) (strictMarkVertex a j) =
          kanPointVertex (pointHom (Y := markedWithApex_value K a (.inl j)) (originalStrictMarkPoint K a v j))) ∧
      ∀ i : markedWithApex a,
        (simplicialUndercategoryHomEquiv (actualSourceCoconeBasepoint K a v).edge Δ[0]
          (SSet.const (markedWithApex_vertex a i) ≫ l.map)).val =
          strictJoinedTriangle (actualSourceStagePointMap K a v) (markedWithApex_map K a i) := by
  let p := actualSourceCoconeBasepoint K a v
  obtain ⟨l, hl⟩ := exists_lift_at_strict_triangle_family p
    (actualSourceStagePointMap K a v) (markedWithApex_map K a) (markedWithApex_vertex a)
    (markedWithApex_vertex_injective a) rfl (markedWithApex_readback K a)
  have h (i : markedWithApex a) :
      (simplicialUndercategoryHomEquiv onePointSpaceVertex Δ[0]
        (SSet.const (markedWithApex_vertex a i) ≫ pointedDiagram p l)).val =
        kanEdgeJoin (actualSourceStagePointMap K a v ≫ markedWithApex_map K a i) := by
    rw [pointedDiagram_readback, hl i, strictJoinedTriangle_left]
  refine ⟨l, sourcePointedRightCone_colimit K a v l, ?_, (fun j => ?_), hl⟩
  · have ha := h (Sum.inr PUnit.unit)
    change (simplicialUndercategoryHomEquiv onePointSpaceVertex Δ[0]
      (SSet.const (originalMarkedConeApexVertex a) ≫ pointedDiagram p l)).val =
        kanEdgeJoin (actualSourceStagePointMap K a v ≫ spacesHom (originalComponentLeg K a)) at ha
    rw [originalMarkedConeApex_const, ← markedRightCone_apex_eq_radial a,
      Category.assoc, actualSourceConeRadial_point K a v] at ha
    apply SSet.yonedaEquiv.symm.injective
    rw [colimitConeApex, Equiv.symm_apply_apply, SSet.yonedaEquiv_symm_zero]
    change simplicialRightConePoint.app (coherentMarkedSlice a) ≫ sourcePointedRightCone K a v l =
      SSet.const _
    apply (simplicialUndercategoryHomEquiv onePointSpaceVertex Δ[0]).injective
    apply Subtype.ext
    exact ha.trans (kanPointVertex_join _).symm
  · have hj := h (Sum.inl j)
    change (simplicialUndercategoryHomEquiv onePointSpaceVertex Δ[0]
      (SSet.const (originalMarkedConeBaseVertex a j) ≫ pointedDiagram p l)).val =
        kanEdgeJoin (actualSourceStagePointMap K a v ≫ spacesHom (sourceStageRefinement K j.obj.hom)) at hj
    rw [← sourcePointedRightCone_base_const K a v l j, originalStrictMarkPoint_comp] at hj
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp]
    apply (simplicialUndercategoryHomEquiv onePointSpaceVertex Δ[0]).injective
    exact Subtype.ext (hj.trans (kanPointVertex_join _).symm)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
