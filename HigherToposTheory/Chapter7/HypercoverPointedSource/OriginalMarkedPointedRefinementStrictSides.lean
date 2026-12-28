module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedPointedRefinementFaces
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedLegUpperPath

/-! Both pointing sides of the original refinement tetrahedron
are the prescribed strict triangles on the same marked lift. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)
  (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) {j k : MarkedSource a} (f : j ⟶ k)

private theorem originalMarkedRefinementBaseMap_ends :
    stdSimplex.δ (0 : Fin 2) ≫ originalMarkedRefinementBaseMap a f = SSet.const (originalMarkedConeBaseVertex a j) ∧
    stdSimplex.δ (1 : Fin 2) ≫ originalMarkedRefinementBaseMap a f = SSet.const (originalMarkedConeBaseVertex a k) := by
  let e := originalStrictMarkEdge a f
  have h (i : Fin 2) (z : (coherentMarkedSlice a) _⦋0⦌) (he : (coherentMarkedSlice a).δ i e.edge = z) :
      stdSimplex.δ i ≫ (SSet.yonedaEquiv.symm e.edge ≫ originalMarkedConeBaseMap a) =
        SSet.const ((originalMarkedConeBaseMap a).app (op ⦋0⦌) z) := by
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, he, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    rfl
  exact ⟨h 0 _ e.tgt_eq, h 1 _ e.src_eq⟩

/-- The two side triangles record the strict point followed by the
literal two marked arrows at the endpoints of this refinement. -/
theorem originalMarkedRefinement_strict_sides (hl : exactMarkedTriangleFamily K a v l) :
    stdSimplex.δ (2 : Fin 4) ≫ originalMarkedRefinementTetrahedron K a v l f =
      SSet.yonedaEquiv.symm (spacesTriangleOfHom (actualSourceStagePointMap K a v)
        (spacesHom (sourceStageRefinement K j.obj.hom))).simplex ∧
    stdSimplex.δ (3 : Fin 4) ≫ originalMarkedRefinementTetrahedron K a v l f =
      SSet.yonedaEquiv.symm (spacesTriangleOfHom (actualSourceStagePointMap K a v)
        (spacesHom (sourceStageRefinement K k.obj.hom))).simplex := by
  let p := actualSourceCoconeBasepoint K a v
  let e := originalMarkedRefinementBaseMap a f
  have h₂ := markedTetraLeg_end p l e 0
  have h₃ := markedTetraLeg_end p l e 1
  have read (i : MarkedSource a) :
      strictTriangleChartInv ≫ (simplicialUndercategoryHomEquiv p.edge Δ[0]
        (SSet.const (originalMarkedConeBaseVertex a i) ≫ l.map)).val =
        SSet.yonedaEquiv.symm (spacesTriangleOfHom (actualSourceStagePointMap K a v)
          (spacesHom (sourceStageRefinement K i.obj.hom))).simplex := by
    let t : (Δ[2] : SSet.{u+2}) ⟶ spaces.{u+1} :=
      SSet.yonedaEquiv.symm (spacesTriangleOfHom (actualSourceStagePointMap K a v)
        (spacesHom (sourceStageRefinement K i.obj.hom))).simplex
    exact (congrArg (strictTriangleChartInv.{u+2} ≫ ·) (hl (.inl i))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t) strictTriangleChart_inv_hom.{u+2}).trans
        (Category.id_comp _)))
  obtain ⟨hJ, hK⟩ := originalMarkedRefinementBaseMap_ends a f
  constructor
  · change stdSimplex.δ (lastTwoFace 0) ≫ (markedTetraLegChart ≫ _) = _
    refine h₂.trans ?_
    change strictTriangleChartInv ≫ (simplicialUndercategoryHomEquiv p.edge Δ[0]
      ((stdSimplex.δ 0 ≫ e) ≫ l.map)).val = _
    rw [hJ]
    exact read j
  · change stdSimplex.δ (lastTwoFace 1) ≫ (markedTetraLegChart ≫ _) = _
    refine h₃.trans ?_
    change strictTriangleChartInv ≫ (simplicialUndercategoryHomEquiv p.edge Δ[0]
      ((stdSimplex.δ 1 ≫ e) ≫ l.map)).val = _
    rw [hK]
    exact read k

end
end HigherToposTheory.HoyoisEquivalenceRecognition
