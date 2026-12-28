module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalStrictMarkRefinementTriangle
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedPointedLegChart
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedConeBase

/-! The four exact faces of the lifted marked refinement belong to
the same pointed diagram as the actual marked cone legs. -/

open CategoryTheory Opposite MonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HoyoisLocalizedComparison HypercoverIndex CoherentPointedReindexing

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)
  (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) {j k : MarkedSource a} (f : j ⟶ k)

private abbrev strictMarkEdgeMap := SSet.yonedaEquiv.symm (originalStrictMarkEdge a f).edge

private abbrev originalMarkedRefinementBaseMap := strictMarkEdgeMap a f ≫ originalMarkedConeBaseMap a

private abbrev originalMarkedRefinementTetrahedron :=
  markedTetraLegChart ≫ (simplicialUndercategoryHomEquiv (actualSourceCoconeBasepoint K a v).edge Δ[1]
    (originalMarkedRefinementBaseMap a f ≫ l.map)).val

private abbrev originalMarkedPointedBaseEdge :=
  (originalStrictMarkEdge a f).map (colimitConeDiagram (sourcePointedRightCone K a v l))

private theorem originalMarkedRefinementLower_readback :
    markedLegChart ≫
      ((simplicialUndercategoryHomEquiv (qVertex a) Δ[1] (originalMarkedRefinementBaseMap a f)).val ≫ sourceCone K) =
        originalStrictMarkJoinTriangle a f ≫ largeStrictDiagram K := by
  let x : (Δ[0] : SSet.{u+2}) ⟶ largeComparisonIndex J X := SSet.const (originalLiftedStage a)
  let e := strictMarkEdgeMap a f
  change markedLegChart ≫
      ((simplicialUndercategoryHomEquiv (coneMark x) Δ[1]
        ((e ≫ simplicialRightConeDiagram.app (coherentMarkedSlice a)) ≫ markedRightCone x)).val ≫ sourceCone K) = _
  rw [Category.assoc e, markedRightCone_diagram, simplicialUndercategoryHomEquiv_postcomp, Category.assoc]
  change markedLegChart ≫ ((simplicialUndercategoryHomEquiv x Δ[1] e).val ≫ colimitConeDiagram (sourceCone K)) = _
  rw [sourceCone_base, markedLegChart_std, Category.assoc]

/-- The lower face is the original coefficient triangle of the two
strict marked refinements. -/
theorem originalMarkedRefinement_lower :
    stdSimplex.δ (0 : Fin 4) ≫ originalMarkedRefinementTetrahedron K a v l f =
      originalStrictMarkJoinTriangle a f ≫ largeStrictDiagram K := by
  have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr.{u+2}
  rw [← Iso.eq_comp_inv] at h
  change stdSimplex.δ (firstTwoFace 0) ≫ (markedTetraLegChart ≫ _) = _
  rw [← Category.assoc, markedTetraLegChart_first, ← h, Category.assoc]
  let p := actualSourceCoconeBasepoint K a v
  exact (congrArg (markedLegChart ≫ ·) (lifted_refinement_readback p l (originalMarkedRefinementBaseMap a f))).trans
    (originalMarkedRefinementLower_readback K a f)

/-- The upper face is the exact joined triangle of the actual pointed
refinement on the base of the same colimit cone. -/
theorem originalMarkedRefinement_upper :
    stdSimplex.δ (1 : Fin 4) ≫ originalMarkedRefinementTetrahedron K a v l f =
      pointedJoinedTriangle (originalMarkedPointedBaseEdge K a v l f).edge := by
  have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl.{u+2}
  rw [← Iso.eq_comp_inv] at h
  change stdSimplex.δ (firstTwoFace 1) ≫ (markedTetraLegChart ≫ _) = _
  rw [← Category.assoc, markedTetraLegChart_first, ← h, Category.assoc]
  let p := actualSourceCoconeBasepoint K a v
  let e := strictMarkEdgeMap a f
  have hmap : SSet.yonedaEquiv.symm (originalMarkedPointedBaseEdge K a v l f).edge =
      originalMarkedRefinementBaseMap a f ≫ pointedDiagram p l :=
    (SSet.yonedaEquiv_symm_comp (originalStrictMarkEdge a f).edge
      (colimitConeDiagram (sourcePointedRightCone K a v l))).symm.trans (by
        let s := simplicialRightConeDiagram.app (coherentMarkedSlice a)
        let m := markedRightCone (SSet.const (originalLiftedStage a))
        let d := pointedDiagram p l
        change e ≫ s ≫ m ≫ d = (e ≫ s ≫ m) ≫ d
        exact (congrArg (e ≫ ·) (Category.assoc s m d).symm).trans (Category.assoc e (s ≫ m) d).symm)
  have hs := pointedDiagram_readback p l (originalMarkedRefinementBaseMap a f)
  change markedLegChart ≫ _ = _
  exact (congrArg (markedLegChart ≫ ·) hs.symm).trans
    ((congrArg (fun t => markedLegChart ≫ (simplicialUndercategoryHomEquiv onePointSpaceVertex Δ[1] t).val)
      hmap.symm).trans (congrArg (· ≫ _) markedLegChart_std))

end
end HigherToposTheory.HoyoisEquivalenceRecognition
