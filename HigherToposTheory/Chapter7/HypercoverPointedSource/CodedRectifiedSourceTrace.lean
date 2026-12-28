module

import HigherToposTheory.Chapter7.HeytingVanishing
import all HigherToposTheory.Chapter7.HypercoverPointedSource.RectifiedSourceTransport
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedSourceChartComparison
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.BoundedHypercoverColimit
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalBasepointTransport
import all HigherToposTheory.Chapter7.BoundedHypercoverInitiality
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedPointedSourceChart
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourcePointComponents
import LeanFormalizations.Quasicategories.FilteredUniverse

/-! The coherent bounded source chart places a prescribed literal coefficient
map in the projective Kan rectification and preserves the specified apex path. -/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverInitiality HypercoverIndex HoyoisLocalizedComparison HoyoisDegreeZero
open LeanFormalizations.Quasicategories.SimplicialComponents

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {P : Type u} [PartialOrder P] {i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op}

private abbrev liftValue := SSet.uliftFunctor.{u + 1, u}
private abbrev codedStage (b : BoundedSplitHypercover.Index J X) :=
  opObjEquiv.symm (boundedVertex J X b)

/-- The exact rectified source path over a coded hypercover, including the
four paths that determine its homotopy-category class. -/
structure CodedRectifiedSourceTrace (K : KanCat.{u}) (R : BoundedKanEvaluation i K)
    (b : BoundedSplitHypercover.Index J X)
    (v : (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b).obj.left ⟶ constantCoefficient K.obj)
    {p : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌}
    (hp : Edge ((spacesHom (originalComponentLeg K (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b))).hom.app
      (op ⦋0⦌) (originalComparisonStagePoint K (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b) v)) p) where
  chart : BoundedSourceChart K (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b) (codedStage b)
  stagePoint : (originalStage K (codedStage b)).obj _⦋0⦌
  stagePath : Edge (chart.stage.app (op ⦋0⦌) (ULift.up stagePoint))
    (originalComparisonStagePoint K (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b) v)
  trace : OriginalPointTrace R stagePoint
  apexPath : Edge ((liftValue.map (colimit.ι R.diagram trace.stage ≫ trace.apexComparison) ≫
    chart.apex).app (op ⦋0⦌) (ULift.up trace.point)) p
  apexPath_class : homMk apexPath =
    homMk ((edgeULiftUp.{u + 1} trace.apexPath).map chart.apex) ≫
      homMk (SliceClassification.homEdge chart.leg (ULift.up stagePoint)) ≫
      homMk (stagePath.map (spacesHom (originalComponentLeg K (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b))).hom) ≫
      homMk hp

/-- The checked source chart and the strict Kan rectification read the
specified raw point and source leg at the same coded hypercover. -/
theorem exists_codedRectifiedSourceTrace (K : KanCat.{u}) (R : BoundedKanEvaluation i K) (hi : IsCofinal i)
    (b : BoundedSplitHypercover.Index J X)
    (v : (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b).obj.left ⟶ constantCoefficient K.obj)
    {p : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌}
    (hp : Edge ((spacesHom (originalComponentLeg K (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b))).hom.app
      (op ⦋0⦌) (originalComparisonStagePoint K (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b) v)) p) :
    Nonempty (CodedRectifiedSourceTrace K R b v hp) := by
  obtain ⟨m, chart, g, _, _, _, ⟨hx⟩⟩ := exists_codedPointedBoundedSourceChart K b v
  obtain ⟨trace, apexPath, hclass⟩ :=
    exists_rectifiedSourceTrace_pathClass R hi chart v _ hx hp
  exact ⟨⟨chart, _, hx, trace, apexPath, hclass⟩⟩

private theorem codedStage_surjective :
    Function.Surjective (codedStage (J := J) (X := X)) := by
  intro j
  let E := smallIndexIso (HypercoverIndex.ObjectClass.split J X)
  let y := E.hom.app (op ⦋0⦌) (opObjEquiv j)
  obtain ⟨b, hb⟩ := (mem_fullSubcategory_obj_zero _ _).1 y.property
  refine ⟨b, opObjEquiv.injective ?_⟩
  rw [codedStage, Equiv.apply_symm_apply]
  unfold boundedVertex
  have hy : (E.inv.app (op ⦋0⦌)) y = opObjEquiv j := by
    change (E.hom ≫ E.inv).app (op ⦋0⦌) (opObjEquiv j) = _
    rw [Iso.hom_inv_id]
    rfl
  refine (congrArg (fun k => E.inv.app (op ⦋0⦌) k) ?_).trans hy
  exact Subtype.ext hb

/-- Every point of the original colimit is represented on a coded bounded
hypercover using its actual strict coefficient vertex and its original leg. -/
theorem exists_codedOriginalSourcePoint (K : KanCat.{u})
    (p : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌) :
    ∃ (b : BoundedSplitHypercover.Index J X)
      (v : (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b).obj.left ⟶ constantCoefficient K.obj),
      Nonempty (Edge ((spacesHom (originalComponentLeg K (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b))).hom.app
        (op ⦋0⦌) (originalComparisonStagePoint K (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b) v)) p) := by
  let D := (SSet.uliftFunctor.{u + 2, u + 1}).obj (BoundedMappingIndex J X)
  let : (BoundedMappingIndex J X).Quasicategory := (quasicategory_ulift_iff _).2
    (smallBoundedIndex_op_filtered (HypercoverIndex.ObjectClass.split J X)).1
  let : D.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let q := boundedSourceCone J X K
  let hq := boundedSourceCone_isColimit (J := J) (X := X) K
  let hF := boundedSourceCone_base (J := J) (X := X) K
  let hx := boundedSourceCone_apex (J := J) (X := X) K
  let Q := componentsAtOfCone q hq hF hx
  obtain ⟨j, c, hc⟩ := Types.jointly_surjective_of_isColimit Q.isColimit (π₀.mk p)
  induction j using HomotopyCategory.rec with | mk j
  obtain ⟨b, hb⟩ := codedStage_surjective j.down
  have hj : ULift.up (codedStage b) = j := ULift.ext hb
  subst j
  let a := HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b
  let j := ULift.up (codedStage b)
  let hI := boundedSourceInclusion_codedVertex b
  let e₀ := (colimitConeLeg q j).ofEq
    (congrArg (fun f : D ⟶ spaces.{u + 1} => f.app (op ⦋0⦌) j) hF) hx
  let he₀ := congrArg (fun k => (largeStrictDiagram K).app (op ⦋0⦌) k) hI
  let e := e₀.ofEq he₀ rfl
  have he : e = originalComponentLeg K a := Edge.ext (boundedSourceCone_leg K a j hI)
  have hLeg := componentsAtOfCone_leg q hq hF hx j
  change (Q.legs.app (HomotopyCategory.mk j)) c = _ at hc
  rw [hLeg] at hc
  obtain ⟨c₀, rfl⟩ := π₀.mk_surjective c
  have hc₀ : mapπ₀ (spacesHom e₀).hom (π₀.mk c₀) = π₀.mk p :=
    (spacesπ₀_map_homMk e₀ _).symm.trans hc
  have move {v w y : spaces.{u + 1} _⦋0⦌} (r : Edge v y) (h : v = w)
      (c : (spaces.vertexEquiv v).obj _⦋0⦌) :
      mapπ₀ (spacesHom (r.ofEq h rfl)).hom
        (π₀.mk (show (spaces.vertexEquiv w).obj _⦋0⦌ from h ▸ c)) = mapπ₀ (spacesHom r).hom (π₀.mk c) := by
    cases h
    exact congrArg (fun k => mapπ₀ (spacesHom k).hom (π₀.mk c)) (Edge.ext rfl)
  let c₁ : (spaces.vertexEquiv ((largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage a))).obj _⦋0⦌ :=
    he₀ ▸ c₀
  have hTransfer : mapπ₀ (spacesHom e).hom (π₀.mk c₁) = π₀.mk p :=
    (move e₀ he₀ c₀).trans hc₀
  obtain ⟨v, hv⟩ := originalSourcePoint_surjective_components K a (π₀.mk c₁)
  let := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).property
  refine ⟨b, v, (piZero_mk_eq_iff_nonempty_edge _ _).1 ?_⟩
  exact (mapπ₀_mk _ _).symm.trans ((congrArg (mapπ₀ (spacesHom (originalComponentLeg K a)).hom) hv).trans
    ((congrArg (fun k => mapπ₀ (spacesHom k).hom (π₀.mk c₁)) he.symm).trans hTransfer))

/-- The checked ordinary Kan rectification represents each actual source
vertex through a literal coded point and the specified apex path class. -/
theorem exists_codedRectifiedRepresentation (K : KanCat.{u})
    (R : BoundedKanEvaluation i K) (hi : IsCofinal i)
    (p : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌) :
    ∃ (b : BoundedSplitHypercover.Index J X)
      (v : (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b).obj.left ⟶ constantCoefficient K.obj)
      (hp : Edge ((spacesHom (originalComponentLeg K (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b))).hom.app
        (op ⦋0⦌) (originalComparisonStagePoint K (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b) v)) p),
      Nonempty (CodedRectifiedSourceTrace K R b v hp) := by
  obtain ⟨b, v, ⟨hp⟩⟩ := exists_codedOriginalSourcePoint K p
  exact ⟨b, v, hp, exists_codedRectifiedSourceTrace K R hi b v hp⟩

end

end HigherToposTheory.HoyoisEquivalenceRecognition
