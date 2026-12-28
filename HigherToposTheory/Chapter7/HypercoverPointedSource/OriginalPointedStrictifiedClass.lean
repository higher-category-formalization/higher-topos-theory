module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedSliceArrowReadback
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedStrictSliceFace
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedLegPathSquare
import all HigherToposTheory.Chapter7.ArrowsOverEdgeFibres

/-! The pointed class of the actual edge is the strict comparison
class of the map obtained by lifting its entire pointing interval. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open BifibrantSliceNerve RelativeHomotopyBoundary

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 235000

private def originalEdgeClass {X : SSet.{u}} (e : X _⦋1⦌) : Arrow X.HomotopyCategory :=
  Arrow.mk (homMk (Edge.mk e rfl rfl))

private theorem originalEdgeClass_edge {X : SSet.{u}} {v w : X _⦋0⦌} (e : Edge v w) :
    originalEdgeClass e.edge = Arrow.mk (homMk e) := by
  obtain ⟨s, h₀, h₁⟩ := e
  subst v w
  rfl

private theorem edgeClass_eq_comp_of_degenerate {X : SSet.{u}} {w z j : X _⦋0⦌}
    (i : Edge w z) (f : Edge z j) (g : Edge w j) (x : X _⦋0⦌)
    (hi : i.edge = (Edge.id x).edge) (h : homMk i ≫ homMk f = homMk g) :
    originalEdgeClass f.edge = originalEdgeClass g.edge := by
  have hix : w = x := i.src_eq.symm.trans ((congrArg (X.δ 1) hi).trans (Edge.id x).src_eq)
  have hiw : i.edge = (Edge.id w).edge :=
    hi.trans (congrArg (fun t => (Edge.id t).edge) hix.symm)
  obtain ⟨hz, H⟩ := homMk_cancel_first_constant i f g hiw h
  exact (originalEdgeClass_edge (f.ofEq hz rfl)).trans
    ((congrArg Arrow.mk H).trans (originalEdgeClass_edge g).symm)

private theorem mapped_edgeClass_eq_of_degenerate {X Y : SSet.{u}} (K : X ⟶ Y)
    {w z j : X _⦋0⦌} (i : Edge w z) (f : Edge z j) (g : Edge w j) (x : Y _⦋0⦌)
    (hi : (i.map K).edge = (Edge.id x).edge) (h : homMk i ≫ homMk f = homMk g) :
    originalEdgeClass (f.map K).edge = originalEdgeClass (g.map K).edge := by
  have hK := congrArg (mapHomotopyCategory K).map h
  rw [Functor.map_comp] at hK
  exact edgeClass_eq_comp_of_degenerate (i.map K) (f.map K) (g.map K) x hi hK

/-- The tetrahedron identifies the class of the original pointed edge
with the strict comparison class, at the two literal endpoint vertices. -/
theorem originalPointedStrictifiedClass {A B : KanCat.{u}} (a : A.obj _⦋0⦌) (b : B.obj _⦋0⦌)
    (f g : A ⟶ B) (hg : g.hom.app (op ⦋0⦌) a = b)
    (x : pointedNerve.{u} _⦋1⦌)
    (T : Edge.CompStruct (simplicialNerveEdge (liftKanMap f))
      (simplicialNerveEdge (liftKanMap (pointHom (Y := A) a)))
      (simplicialNerveEdge (liftKanMap (pointHom (Y := B) b))))
    (hT : SSet.yonedaEquiv.symm T.simplex = raisedOppositeTriangle
      (SSet.yonedaEquiv (pointedJoinedTriangle x)))
    (F : (Δ[3] : SSet.{u+1}) ⟶ originalOppositeNerve.{u})
    (h₀ : stdSimplex.δ (0 : Fin 4) ≫ F = SSet.yonedaEquiv.symm T.simplex)
    (h₁ : stdSimplex.δ (1 : Fin 4) ≫ F = strictTriangle (liftKanMap g) (liftKanMap (pointHom (Y := A) a)))
    (h₂ : stdSimplex.δ (2 : Fin 4) ≫ F = strictTriangle (𝟙 (originalOppositeKanObj B)) (liftKanMap (pointHom (Y := B) b))) :
    originalEdgeClass (SSet.opObjEquiv.symm x) =
      originalEdgeClass ((pointedKanComparison.{u}).app (op ⦋1⦌) (simplicialNerveEdge (ordinaryStrictArrow a b g hg)).edge) := by
  let K := toNativeShared.{u} ≫ pointedKanSliceIso.{u}.hom
  let P := liftKanMap (pointHom (Y := B) b)
  let I := originalStrictPointedTriangleStruct (𝟙 (originalOppositeKanObj B)) P P (Category.id_comp P)
  let R := originalPointedStrictFace a b g hg
  let ei := (triangleEdgeInSlice I).map K
  let ef := (triangleEdgeInSlice T).map K
  let eg := (triangleEdgeInSlice R).map K
  have hC : homMk (triangleEdgeInSlice I) ≫ homMk (triangleEdgeInSlice T) = homMk (triangleEdgeInSlice R) :=
    originalPointedNativeSliceRelation (liftKanMap f) (liftKanMap g)
      (liftKanMap (pointHom (Y := A) a)) P (originalPointedStrictFace_comm a b g hg) T F h₀ h₁ h₂
  have hi := originalPointedIdentitySliceFace b
  let v := (pointedKanComparison.{u}).app (op ⦋0⦌) (simplicialNerveVertex (C := D.{u}) (ordinaryStrictPoint b))
  have hdeg : ei.edge = (Edge.id v).edge :=
    (congrArg (pointedKanSliceIso.{u}.hom.app (op ⦋1⦌)) hi).trans
      (SSet.σ_naturality_apply pointedKanSliceIso.{u}.hom 0 _)
  have hf : ef.edge = SSet.opObjEquiv.symm x := originalPointedSliceArrowReadback x T hT
  have hg' : eg.edge = (pointedKanComparison.{u}).app (op ⦋1⦌)
      (simplicialNerveEdge (ordinaryStrictArrow a b g hg)).edge :=
    congrArg (pointedKanSliceIso.{u}.hom.app (op ⦋1⦌)) (originalPointedStrictSliceFace a b g hg)
  have hArrow := mapped_edgeClass_eq_of_degenerate K (triangleEdgeInSlice I) (triangleEdgeInSlice T)
    (triangleEdgeInSlice R) v hdeg hC
  exact (congrArg originalEdgeClass hf).symm.trans (hArrow.trans (congrArg originalEdgeClass hg'))

end
end HigherToposTheory.HoyoisEquivalenceRecognition
