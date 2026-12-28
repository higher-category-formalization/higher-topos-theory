module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedIntervalLift
import all HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter7.ToposSpaceTensoring
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter7.SpacesPointClasses

/-! The literal interval of the point restriction gives the exact
basepoint transport between the original and strictified maps. -/

open CategoryTheory Opposite MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition


universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

private theorem diagramInterval_end {Y Z : SSet.{u}} (r : (Δ[1] : SSet.{u}) ⟶ (ihom Y).obj Z)
    (i : Fin 2) (g : Y ⟶ Z) (h : stdSimplex.δ i ≫ r = functionSpaceDiagramPoint g) :
    ((ihom Y).obj Z).δ i (SSet.yonedaEquiv r) =
      (functorSimplicialSetVertexEquiv Y Z).symm g := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, h, functionSpaceDiagramPoint,
    Equiv.apply_symm_apply, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]

public def diagramIntervalHomotopy {Y Z : SSet.{u}} {f g : Y ⟶ Z}
    (r : (Δ[1] : SSet.{u}) ⟶ (ihom Y).obj Z)
    (h₁ : stdSimplex.δ (1 : Fin 2) ≫ r = functionSpaceDiagramPoint g)
    (h₀ : stdSimplex.δ (0 : Fin 2) ≫ r = functionSpaceDiagramPoint f) :
    SSet.Homotopy g f :=
  functorSimplicialSetEdgeEquiv g f (Edge.mk (SSet.yonedaEquiv r)
    (diagramInterval_end r 1 g h₁) (diagramInterval_end r 0 f h₀))

public theorem diagramIntervalHomotopy_eval {Y Z : SSet.{u}} {f g : Y ⟶ Z}
    (r : (Δ[1] : SSet.{u}) ⟶ (ihom Y).obj Z)
    (h₁ : stdSimplex.δ (1 : Fin 2) ≫ r = functionSpaceDiagramPoint g)
    (h₀ : stdSimplex.δ (0 : Fin 2) ≫ r = functionSpaceDiagramPoint f)
    (y : Y _⦋0⦌) :
    SSet.yonedaEquiv.symm (SliceClassification.homEdge (diagramIntervalHomotopy r h₁ h₀) y).edge =
      r ≫ evalAtVertex y Z := by
  rw [SliceClassification.homEdge_yoneda, comp_evalAtVertex]
  change _ ≫ uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv r)) = _
  rw [Equiv.symm_apply_apply]

public theorem pointRestriction_eval {A B : KanCat.{u}} (a : A.obj _⦋0⦌) :
    (MonoidalClosed.pre (pointHom (Y := A) a).hom).app B.obj ≫ evalAtVertex (K := onePointSpace.{u}.obj) PUnit.unit B.obj =
      evalAtVertex a B.obj := by
  rw [ToposSpaceTensoring.pre_comp_evalAtVertex]
  have h : (pointHom (Y := A) a).hom.app (op ⦋0⦌) PUnit.unit = a := by
    change A.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a = a
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  rw [h]


end
end HigherToposTheory.HoyoisEquivalenceRecognition
