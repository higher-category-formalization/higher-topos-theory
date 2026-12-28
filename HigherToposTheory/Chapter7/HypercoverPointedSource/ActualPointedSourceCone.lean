module

public import HigherToposTheory.Chapter5.PointedRefinementReadback
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.SpacesPointClasses
import all HigherToposTheory.Chapter1.SpacesComponents

/-! Prepend the original literal point to the fixed source cone, keeping its
specified value at the actual radial leg. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison HoyoisDegreeZero CoherentPointedReindexing
open HypercoverDisplayedColimit

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))

private abbrev I := largeComparisonIndex J X
private abbrev Q := HoyoisDegreeZero.sourceCone (J := J) (X := X) K

private theorem sourceCone_base :
    colimitConeDiagram (Q (J := J) (X := X) K) = largeStrictDiagram (J := J) (X := X) K :=
  (spaceColimitFunctor_vertex (largeStrictDiagram (J := J) (X := X) K)).1

private abbrev sourceApexPoint (v : a.obj.left ⟶ constantCoefficient K.obj) :=
  (spacesHom (originalComponentLeg K a)).hom.app (op ⦋0⦌) (originalComparisonStagePoint K a v)

private abbrev qVertex : (Δ[0] : SSet.{u + 2}) ⟶ simplicialRightCone (I (J := J) (X := X)) :=
  SSet.const (originalLiftedStage a) ≫ simplicialRightConeDiagram.app (I (J := J) (X := X))

private theorem kanEdgeJoin_src {A B : KanCat.{u}} (f : A ⟶ B) :
    simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫ kanEdgeJoin f =
      SSet.const (spaces.ofKan A) := by
  rw [kanEdgeJoin, ← Category.assoc, simplicialJoinStdIso_inl]
  rw [show AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) by decide]
  exact (spacesEdgeOfHom f).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)

private theorem kanEdgeJoin_tgt {A B : KanCat.{u}} (f : A ⟶ B) :
    simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫ kanEdgeJoin f =
      SSet.const (spaces.ofKan B) := by
  rw [kanEdgeJoin, ← Category.assoc, simplicialJoinStdIso_inr]
  rw [show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) by decide]
  exact (spacesEdgeOfHom f).δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)

private theorem ofKan_vertexEquiv (x : spaces.{u} _⦋0⦌) : spaces.ofKan (spaces.vertexEquiv x) = x :=
  spaces.vertexEquiv.injective (spaces.vertexEquiv_ofKan _)

private abbrev actualSourceStagePointMap (v : a.obj.left ⟶ constantCoefficient K.obj) :=
  pointHom (Y := spaces.vertexEquiv ((largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage a)))
    (originalComparisonStagePoint K a v)

def actualSourceCoconeBasepoint (v : a.obj.left ⟶ constantCoefficient K.obj) :
    Basepoint (Q K) (qVertex a) where
  edge := kanEdgeJoin (actualSourceStagePointMap K a v)
  source := by
    rw [kanEdgeJoin_src]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, EnrichedOver.yonedaEquiv_nervePoint]
    exact (simplicialNerveVertexEquiv KanCat.{u + 1}).injective rfl
  target := by
    rw [kanEdgeJoin_tgt, ofKan_vertexEquiv, Category.assoc]
    change _ = SSet.const (originalLiftedStage a) ≫ colimitConeDiagram (Q K)
    rw [sourceCone_base, SSet.const_comp]

private def actualSourceConeRadial :
    (Δ[0] : SSet.{u + 2}) ⟶ simplicialUndercategory (qVertex a) :=
  (simplicialUndercategoryHomEquiv (qVertex a) _).symm
    ⟨simplicialJoinBifunctor.map (SSet.const (originalLiftedStage a) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})), by
      exact simplicialJoinInl_naturality _ _⟩

private theorem actualSourceConeRadial_readback :
    (simplicialUndercategoryHomEquiv (qVertex a) _ (actualSourceConeRadial a)).val ≫ Q K =
      kanEdgeJoin (spacesHom (originalComponentLeg K a)) := by
  rw [actualSourceConeRadial, Equiv.apply_symm_apply, kanEdgeJoin]
  apply (cancel_epi (simplicialJoinStdIso 0 0).inv).1
  rw [Iso.inv_hom_id_assoc, ← Category.assoc]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (SSet.const (originalLiftedStage a) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫ Q K) = _
  rw [← colimitConeLeg_edge (Q K) (originalLiftedStage a)]
  let e := originalComponentLeg K a
  change e.edge = (spacesEdgeOfHom (spacesHom e)).edge
  exact (edge_eq_of_hom e.edge (congrArg spaces.vertexEquiv e.src_eq.symm)
    (congrArg spaces.vertexEquiv e.tgt_eq)).symm

theorem actualSourceConeRadial_point (v : a.obj.left ⟶ constantCoefficient K.obj) :
    actualSourceStagePointMap K a v ≫ spacesHom (originalComponentLeg K a) =
      pointHom (Y := spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)) (sourceApexPoint K a v) := by
  apply ObjectProperty.hom_ext
  exact SSet.const_comp _ _

/-- A single pointed diagram on the undercategory in the actual source cone.
It reads the literal Kan point at the radial leg to the original source apex. -/
theorem exists_actualPointedSourceCone (v : a.obj.left ⟶ constantCoefficient K.obj) :
    ∃ l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v),
      let p := actualSourceCoconeBasepoint K a v
      pointedDiagram p l ≫ pointedSpacesProjection = simplicialUndercategoryProjection (qVertex a) ≫ Q K ∧
      (simplicialUndercategoryHomEquiv onePointSpaceVertex _
        (actualSourceConeRadial a ≫ pointedDiagram p l)).val =
        kanEdgeJoin (pointHom (Y := spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K))
          (sourceApexPoint K a v)) := by
  let p := actualSourceCoconeBasepoint K a v
  obtain ⟨l, hl⟩ := exists_pointedDiagram_strict_readback p (actualSourceConeRadial a)
    (actualSourceStagePointMap K a v) (spacesHom (originalComponentLeg K a)) rfl
    (actualSourceConeRadial_readback K a)
  exact ⟨l, pointedDiagram_projection p l, hl.trans (congrArg kanEdgeJoin (actualSourceConeRadial_point K a v))⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
