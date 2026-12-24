module

import HigherToposTheory.Chapter7.ArrowsOverEdge

/-! Import test for arrows over an edge and pullbacks relative to the base. -/

open CategoryTheory HigherToposTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

/-- Two morphisms over `e` into a pullback along `e` with the same projection are equal. -/
example {C : SSet.{u}} [C.Quasicategory] {z₀ z₁ : C _⦋0⦌} {e : Edge z₀ z₁}
    (P : SlicePullback (SSet.const z₀) (SSet.const z₁) (SSet.yonedaEquiv.symm e.edge))
    {u : (simplicialOvercategory (SSet.const z₀ : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {v : (simplicialOvercategory (SSet.const z₁ : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {φ ψ : HomotopyCategory.mk ((ArrowsOver.ofSource e).app (op ⦋0⦌) u) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofSource e).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) v))}
    (h : φ ≫ homMk (P.overEdge v) = ψ ≫ homMk (P.overEdge v)) : φ = ψ :=
  (P.existsUnique_comp_overEdge _).unique h rfl

example : List Lean.Name := [
  ``homMk_eq_of_isCartesianEdge,
  ``bijective_comp_homMk_of_isCartesianEdge,
  ``ArrowsOver.bijective_comp,
  ``IsSquareWithSides.isCartesianEdge_overEdge,
  ``SlicePullback.homMk_overEdge_naturality]
