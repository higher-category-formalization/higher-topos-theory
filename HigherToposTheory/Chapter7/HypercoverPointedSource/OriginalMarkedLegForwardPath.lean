module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedLegPathSquare
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourcePathComposition
import all HigherToposTheory.Chapter4.IdempotentCoherence

/-! The whiskered lower face of the actual pointed leg tetrahedron
evaluates to the stipulated forward path at the actual stage point. -/

open CategoryTheory EnrichedCategory Opposite MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories HigherToposTheory.CoherentBoundary
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HoyoisLocalizedComparison HypercoverIndex CoherentPointedReindexing
open CartesianMonoidalCategory

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)
  (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) (j : MarkedSource a)

private abbrev legTet := SSet.yonedaEquiv (originalMarkedLegTetrahedron K a v l j)

private theorem legTet_lower :
    (spaces.{u+1}).δ 0 (legTet K a v l j) = (originalSourceConeTriangle K j.obj.hom).simplex := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, originalMarkedLegTetrahedron_lower, Equiv.apply_symm_apply]

private theorem legTet_marked
    (hl : exactMarkedTriangleFamily K a v l) :
    (spaces.{u+1}).δ 3 (legTet K a v l j) =
      (spacesTriangleOfHom (actualSourceStagePointMap K a v)
        (spacesHom (sourceStageRefinement K j.obj.hom))).simplex := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, (originalMarkedLegTetrahedron_strict_faces K a v l hl j).2,
    Equiv.apply_symm_apply]

private abbrev legTetBase :=
  spaces.vertexEquiv ((largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage a))

private abbrev legTetTarget :=
  spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)

private theorem legTet_middle :
    (legTet K a v l j).obj (node 1) = legTetBase K a :=
  (congrArg (fun z : spaces.{u+1} _⦋2⦌ => z.obj (node 0)) (legTet_lower K a v l j)).trans
    (triangle_src (originalSourceConeTriangle K j.obj.hom))

private theorem legTet_target :
    (legTet K a v l j).obj (node 3) = legTetTarget (J := J) (X := X) K :=
  (congrArg (fun z : spaces.{u+1} _⦋2⦌ => z.obj (node 2)) (legTet_lower K a v l j)).trans
    (triangle_tgt (originalSourceConeTriangle K j.obj.hom))

private theorem legTet_source (hl : exactMarkedTriangleFamily K a v l) :
    (legTet K a v l j).obj (node 0) = onePointSpace.{u+1} := by
  have h := congrArg (fun z : spaces.{u+1} _⦋2⦌ => z.obj (node 0))
    (legTet_marked K a v l j hl)
  exact h

private abbrev legTetPoint (hl : exactMarkedTriangleFamily K a v l) :
    ((legTet K a v l j).obj (node 0)).obj _⦋0⦌ :=
  movePoint (legTet_source K a v l j hl).symm PUnit.unit

private theorem legTet_shortEval (hl : exactMarkedTriangleFamily K a v l) :
    shortInterval ((spaces.{u+1}).δ 3 (legTet K a v l j)) 0 1 (by decide) ≫
      evalAtVertex (legTetPoint K a v l j hl) _ =
    SSet.const (movePoint (legTet_middle K a v l j).symm (originalComparisonStagePoint K a v)) := by
  let T := legTet K a v l j
  let e := spacesEdgeOfHom (actualSourceStagePointMap K a v)
  have hE : spaces.{u+1}.δ 2 (spaces.{u+1}.δ 3 T) = e.edge := by
    rw [legTet_marked K a v l j hl]
    exact (spacesTriangleOfHom (actualSourceStagePointMap K a v)
      (spacesHom (sourceStageRefinement K j.obj.hom))).d₂
  have hp : (spacesHom e).hom.app (op ⦋0⦌) PUnit.unit = originalComparisonStagePoint K a v := by
    rw [spacesHom_spacesEdgeOfHom]
    let Y := legTetBase K a
    change Y.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (originalComparisonStagePoint K a v) = _
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  exact (shortInterval_eval (spaces.{u+1}.δ 3 T) (legTetPoint K a v l j hl)).trans
    (congrArg SSet.const ((readStageEdge e _ hE (legTet_source K a v l j hl) (legTet_middle K a v l j)
      PUnit.unit).trans (congrArg (movePoint (legTet_middle K a v l j).symm)
        hp)))

/-- The lower side of the actual tetrahedral square, precomposed with
the literal source point, is precisely the original forward path. -/
theorem originalMarkedLeg_forwardPath (hl : exactMarkedTriangleFamily K a v l) :
    squareSide 0 1 ≫ (apexSquare (legTet K a v l j) ≫
      evalAtVertex (legTetPoint K a v l j hl) _ ≫ moveValue (legTet_target K a v l j)) =
      SSet.yonedaEquiv.symm (originalSourceRefinementPath K j.obj.hom v).edge := by
  let T := legTet K a v l j
  let A := T.obj (node 0)
  let B := T.obj (node 1)
  let D := T.obj (node 3)
  let p := legTetPoint K a v l j hl
  let q := movePoint (legTet_middle K a v l j).symm (originalComparisonStagePoint K a v)
  let k := moveValue (legTet_target K a v l j)
  let f := shortInterval (spaces.{u+1}.δ 3 T) 0 1 (by decide)
  let g := triangleInterval (spaces.{u+1}.δ 0 T)
  let h := lift f g ≫ eComp SSet.{u+1} A B D
  have hEval := evaluate_homComp_of_const A B D f g p q (legTet_shortEval K a v l j hl)
  calc
    _ = (squareSide 0 1 ≫ apexSquare T) ≫ evalAtVertex p D.obj ≫ k :=
      (Category.assoc _ _ _).symm
    _ = h ≫ evalAtVertex p D.obj ≫ k :=
      congrArg (fun m => m ≫ evalAtVertex p D.obj ≫ k) (apexSquare_side_whiskered T).1
    _ = g ≫ evalAtVertex q D.obj ≫ k :=
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ k) hEval)).trans (Category.assoc _ _ _)
    _ = _ := evaluate_originalSourceConeTriangle_at K j.obj.hom v _ (legTet_lower K a v l j)
      (legTet_middle K a v l j) (legTet_target K a v l j)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
