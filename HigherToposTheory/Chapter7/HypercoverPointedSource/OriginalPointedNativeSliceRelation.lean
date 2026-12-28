module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedNativeTetrahedron
import all HigherToposTheory.Chapter6.OriginalHemisphereLastVertexTransport

/-! Read the native strictification tetrahedron as an equality of
pointed slice morphisms on the three prescribed faces. -/

open CategoryTheory Opposite MonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open RelativeHomotopyBoundary

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 155000

private abbrev originalOppositeNerve := simplicialNerveFunctor.obj KOp.{u}

private def originalStrictTriangleStruct {x y z : Ord KOp.{u}} (f : x ⟶ y) (g : y ⟶ z) :
    Edge.CompStruct (simplicialNerveEdge f) (simplicialNerveEdge g) (simplicialNerveEdge (f ≫ g)) := by
  let t := SSet.yonedaEquiv (strictTriangle f g)
  have face (i : Fin 3) {u v : originalOppositeNerve.{u} _⦋0⦌} (e : Edge u v)
      (h : stdSimplex.δ i ≫ strictTriangle f g = SSet.yonedaEquiv.symm e.edge) :
      originalOppositeNerve.{u}.δ i t = e.edge :=
    (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _))
  obtain ⟨h₂, h₁, h₀⟩ := strictTriangle_faces f g
  exact ⟨t, face 2 _ h₂, face 0 _ h₀, face 1 _ h₁⟩

private def originalStrictPointedTriangleStruct {x y z : Ord KOp.{u}} (q : x ⟶ y) (m : y ⟶ z)
    (p : x ⟶ z) (h : q ≫ m = p) :
    Edge.CompStruct (simplicialNerveEdge q) (simplicialNerveEdge m) (simplicialNerveEdge p) :=
  h ▸ originalStrictTriangleStruct q m

private theorem originalStrictPointedTriangleStruct_simplex {x y z : Ord KOp.{u}} (q : x ⟶ y) (m : y ⟶ z)
    (p : x ⟶ z) (h : q ≫ m = p) :
    SSet.yonedaEquiv.symm (originalStrictPointedTriangleStruct q m p h).simplex = strictTriangle q m := by
  subst p
  exact Equiv.symm_apply_apply _ _

/-- The native lifted tetrahedron yields the equality on the very three
pointed edges represented by its terminal-vertex faces. -/
theorem originalPointedNativeSliceRelation {w j a : Ord KOp.{u}}
    (g q : w ⟶ j) (m : j ⟶ a) (p : w ⟶ a) (hq : q ≫ m = p)
    (T : Edge.CompStruct (simplicialNerveEdge g) (simplicialNerveEdge m) (simplicialNerveEdge p))
    (F : (Δ[3] : SSet.{u+1}) ⟶ originalOppositeNerve.{u})
    (h₀ : stdSimplex.δ (0 : Fin 4) ≫ F = SSet.yonedaEquiv.symm T.simplex)
    (h₁ : stdSimplex.δ (1 : Fin 4) ≫ F = strictTriangle q m)
    (h₂ : stdSimplex.δ (2 : Fin 4) ≫ F = strictTriangle (𝟙 w) p) :
    SSet.HomotopyCategory.homMk (triangleEdgeInSlice (originalStrictPointedTriangleStruct (𝟙 w) p p (Category.id_comp p))) ≫
      SSet.HomotopyCategory.homMk (triangleEdgeInSlice T) =
        SSet.HomotopyCategory.homMk (triangleEdgeInSlice (originalStrictPointedTriangleStruct q m p hq)) := by
  obtain ⟨c⟩ := exists_sliceComposition_of_tetrahedron
    (originalStrictPointedTriangleStruct (𝟙 w) p p (Category.id_comp p)) T
    (originalStrictPointedTriangleStruct q m p hq) F h₀
    (h₁.trans (originalStrictPointedTriangleStruct_simplex q m p hq).symm)
    (h₂.trans (originalStrictPointedTriangleStruct_simplex (𝟙 w) p p (Category.id_comp p)).symm)
  exact SSet.HomotopyCategory.homMk_comp_homMk c

end
end HigherToposTheory.HoyoisEquivalenceRecognition
