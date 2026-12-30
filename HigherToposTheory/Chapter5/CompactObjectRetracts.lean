module

public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import Mathlib.CategoryTheory.Retract

import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import HigherToposTheory.Chapter5.ColimitConeRetracts
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Retracts of κ-compact objects

[HTT Remark 5.3.4.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=419),
April 2017, printed p. 401.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false in
/-- A retract triangle makes the two compactness tests on the same colimit
cone a retract in the functor quasicategory after applying covariant Yoneda. So the functor
corepresented by `x` sends the cone `c` to a colimit cone if the functor corepresented by `y`
does. -/
theorem IsColimitDiagram.compactTestCone_of_retractTriangle {C K : SSet.{u}}
    {x y : C _⦋0⦌} {i : C.Edge x y} {r : C.Edge y x} (h : Edge.CompStruct i r (Edge.id x))
    {c : simplicialRightCone K ⟶ C} (hc : IsColimitDiagram (compactTestCone y c)) :
    IsColimitDiagram (compactTestCone x c) := by
  let d := (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map c
  let f := covariantYonedaFamily C ≫ (pre d).app spaces.{u}
  let vertex (z : C _⦋0⦌) : ((SSet.uliftFunctor.{u + 1, u}).obj C.op) _⦋0⦌ :=
    ULift.up (opObjEquiv.symm z)
  have evaluation (z : C _⦋0⦌) : f.app (op ⦋0⦌) (vertex z) =
      functionSpaceVertexEquiv _ _ (compactTestCone z c) := by
    change ((pre d).app spaces.{u}).app _ ((covariantYonedaFamily C).app _ (vertex z)) = _
    rw [covariantYonedaFamily_vertex, functionSpaceVertexEquiv_pre]
    rfl
  let liftEdge {z t : C.op _⦋0⦌} (e : C.op.Edge z t) :
      ((SSet.uliftFunctor.{u + 1, u}).obj C.op).Edge (ULift.up z) (ULift.up t) :=
    Edge.mk (ULift.up e.edge) (ULift.ext e.src_eq) (ULift.ext e.tgt_eq)
  let triangle : Edge.CompStruct (liftEdge (opEdge r)) (liftEdge (opEdge i))
      (liftEdge (opEdge (Edge.id x))) :=
    ⟨ULift.up (opTriangle h).simplex, ULift.ext (opTriangle h).d₂,
      ULift.ext (opTriangle h).d₀, ULift.ext (opTriangle h).d₁⟩
  have hIdentity : liftEdge (opEdge (Edge.id x)) = Edge.id (vertex x) := by
    rw [opEdge_id]
    exact Edge.ext rfl
  have hRetract := HomotopyCategory.homMk_comp_homMk (triangle.map f)
  rw [hIdentity, Edge.map_id, HomotopyCategory.homMk_id] at hRetract
  have hTests : Nonempty (Retract
      (HomotopyCategory.mk (f.app (op ⦋0⦌) (vertex x)))
      (HomotopyCategory.mk (f.app (op ⦋0⦌) (vertex y)))) :=
    ⟨⟨HomotopyCategory.homMk ((liftEdge (opEdge r)).map f),
      HomotopyCategory.homMk ((liftEdge (opEdge i)).map f), hRetract⟩⟩
  rw [evaluation x, evaluation y] at hTests
  exact isColimitDiagram_of_functorRetract hTests hc

/-- If `x` is a retract of `y` in the homotopy category and the functor corepresented by `y` sends
the cone `c` to a colimit cone, then so does the functor corepresented by `x`. -/
theorem IsColimitDiagram.compactTestCone_of_retract {C K : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (h : Retract (HomotopyCategory.mk x) (HomotopyCategory.mk y))
    {c : simplicialRightCone K ⟶ C} (hc : IsColimitDiagram (compactTestCone y c)) :
    IsColimitDiagram (compactTestCone x c) := by
  obtain ⟨(i : C.Edge x y), hi⟩ := exists_edge_of_homotopyCategory_hom h.i
  obtain ⟨(r : C.Edge y x), hr⟩ := exists_edge_of_homotopyCategory_hom h.r
  have hComp : HomotopyCategory.homMk i ≫ HomotopyCategory.homMk r =
      HomotopyCategory.homMk (Edge.id x) :=
    (congrArg₂ (· ≫ ·) hi hr).trans (h.retract.trans (HomotopyCategory.homMk_id x).symm)
  obtain ⟨triangle⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hComp
  exact IsColimitDiagram.compactTestCone_of_retractTriangle triangle hc

/-- A retract triangle in the simplicial set exhibits `x` as a retract of `y`. If `y` is
κ-compact, then so is `x`. -/
theorem IsKappaCompactObject.of_retractTriangle {C : SSet.{u}} {κ : Cardinal.{v}}
    {x y : C _⦋0⦌} {i : C.Edge x y} {r : C.Edge y x}
    (h : Edge.CompStruct i r (Edge.id x)) (hy : IsKappaCompactObject.{u, v, w} κ y) :
    IsKappaCompactObject.{u, v, w} κ x :=
  ⟨hy.1, fun hK c hc ↦
    IsColimitDiagram.compactTestCone_of_retractTriangle h (hy.2 hK c hc)⟩

/-- HTT Remark 5.3.4.16. An actual retract of a κ-compact object is κ-compact. -/
theorem IsKappaCompactObject.of_retract {C : SSet.{u}} {κ : Cardinal.{v}} {x y : C _⦋0⦌}
    (h : Retract (HomotopyCategory.mk x) (HomotopyCategory.mk y))
    (hy : IsKappaCompactObject.{u, v, w} κ y) : IsKappaCompactObject.{u, v, w} κ x := by
  let : C.Quasicategory := hy.1.quasicategory
  exact ⟨hy.1, fun hK c hc ↦ IsColimitDiagram.compactTestCone_of_retract h (hy.2 hK c hc)⟩

end HigherToposTheory
