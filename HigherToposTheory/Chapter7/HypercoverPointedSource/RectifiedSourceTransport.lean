module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalBasepointTransport
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedPointedSourceChart
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter6.AdjunctionCounits

/-! The compatibility needed to read the projective Kan model in the actual source colimit. -/

open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HypercoverInitiality HypercoverIndex HoyoisLocalizedComparison

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {P : Type u} [PartialOrder P] {i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op}
  {K : KanCat.{u}} {a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} {j : (BoundedMappingIndex J X) _⦋0⦌}

private abbrev up := SSet.uliftFunctor.{u + 1, u}

/-- The rectified point can be joined to the actual source vertex by a path
whose class is the composite of the specified rectification, chart homotopy,
stage path, and original point path. -/
theorem exists_rectifiedSourceTrace_pathClass (R : BoundedKanEvaluation i K) (hi : IsCofinal i)
    (chart : BoundedSourceChart K a j)
    (v : a.obj.left ⟶ constantCoefficient K.obj)
    (x : (originalStage K j).obj _⦋0⦌)
    (hx : Edge (chart.stage.app (op ⦋0⦌) (ULift.up x)) (originalComparisonStagePoint K a v))
    {p : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌}
    (hp : Edge ((spacesHom (originalComponentLeg K a)).hom.app (op ⦋0⦌)
      (originalComparisonStagePoint K a v)) p) :
    ∃ (t : OriginalPointTrace R x)
      (e : Edge ((up.map (colimit.ι R.diagram t.stage ≫ t.apexComparison) ≫ chart.apex).app
        (op ⦋0⦌) (ULift.up t.point)) p),
      homMk e = homMk ((edgeULiftUp.{u + 1} t.apexPath).map chart.apex) ≫
        homMk (SliceClassification.homEdge chart.leg (ULift.up x)) ≫
        homMk (hx.map (spacesHom (originalComponentLeg K a)).hom) ≫ homMk hp := by
  obtain ⟨t⟩ := exists_originalPointTrace R hi x
  let : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj.KanComplex :=
    (spaces.vertexEquiv _).property
  have := exists_edge_of_homotopyCategory_hom
    (homMk ((edgeULiftUp.{u + 1} t.apexPath).map chart.apex) ≫
      homMk (SliceClassification.homEdge chart.leg (ULift.up x)) ≫
      homMk (hx.map (spacesHom (originalComponentLeg K a)).hom) ≫ homMk hp)
  obtain ⟨e, he⟩ := this
  exact ⟨t, e, he⟩

end

end HigherToposTheory.HoyoisEquivalenceRecognition
