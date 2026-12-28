module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalStrictMarkedArrowReadback
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConeTetrahedron
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedLegFaces

/-! The actual strict marked refinement has the original ordinary
coefficient triangle at the base of its pointed tetrahedron. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HoyoisLocalizedComparison HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) {j k : MarkedSource a} (f : j ⟶ k)

private abbrev originalStrictMarkEdge : Edge (strictMarkVertex a k) (strictMarkVertex a j) :=
  (edgeULiftUp.{u+2} (nerve.edgeMk f.op)).map (strictMarkedSourceSlice a)

private abbrev originalStrictMarkJoinTriangle : (Δ[2] : SSet.{u+2}) ⟶ largeComparisonIndex J X :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u+2} 0 1).inv ≫
    (simplicialUndercategoryHomEquiv (SSet.const (originalLiftedStage a)) Δ[1]
      (SSet.yonedaEquiv.symm (originalStrictMarkEdge a f).edge)).val

/-- It is the same pair of strict original refinements in the actual
coefficient index, including every simplex coordinate. -/
theorem originalStrictMarkRefinementTriangle :
    SSet.yonedaEquiv (originalStrictMarkJoinTriangle a f) = refinementPair f.hom.left k.obj.hom := by
  have hchart := markedSliceSimplexChart_val (originalLiftedStage a) 1 (originalStrictMarkEdge a f).edge
  rw [prefixTriangle_inv] at hchart
  exact (congrArg SSet.yonedaEquiv (hchart.symm.trans (strictMarkJoin_simplex a (edgePoint a f)))).trans
    (strictMarkJoin_simplex_down a f)

/-- The full joined triangle stays a strict ordinary chain after the
actual original coefficient diagram and universe lift. -/
theorem originalStrictMarkRefinementTriangle_values (K : KanCat.{u}) :
    ∃ d : ComposableArrows KanCat.{u+1} 2,
      SSet.yonedaEquiv (originalStrictMarkJoinTriangle a f ≫ largeStrictDiagram K) =
        (ordinaryToSimplicialNerve KanCat.{u+1}).app (op ⦋2⦌) d := by
  obtain ⟨d, hd⟩ := refinementPair_value_strict f.hom.left k.obj.hom K
  exact ⟨d, (SSet.yonedaEquiv_comp _ _).trans
    ((congrArg ((largeStrictDiagram K).app (op ⦋2⦌)) (originalStrictMarkRefinementTriangle a f)).trans hd)⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
