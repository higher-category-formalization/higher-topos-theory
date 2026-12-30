module

import HigherToposTheory.Chapter7.SheafPullbackSections

/-!
Import and exposure check for `HigherToposTheory.Chapter6.SlicePullbackSquares` and
`HigherToposTheory.Chapter7.SheafPullbackSections`.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``fixedSquarePullback,
  ``nonempty_slicePullback,
  ``SlicePullback.isPullbackSquare_morphismSquare,
  ``SlicePullback.isPullbackSquare_objectSquare,
  ``SlicePullback.isLimitDiagram_comp_functor,
  ``SlicePullback.isLimitDiagram_comp_functor_projection,
  ``SlicePullback.constantSection_comp_functor,
  ``SlicePullback.exists_hom,
  ``SlicePullback.exists_hom_object,
  ``SlicePullback.exists_π₀_sheafSections,
  ``SlicePullback.exists_π₀_sheafSections_object,
  ``IsPullbackSquare.exists_hom,
  ``IsPullbackSquare.exists_π₀_spaces,
  ``IsPullbackSquare.exists_π₀_sheafSections,
  ``overVertexEdgeStruct_overcategoryVertex,
  ``arrowVertexEdge_overcategoryArrow]

-- A section of the projection `t ×_z b ⟶ b` and a section of `σ : a ⟶ b` that agree on `b` give a
-- section of `t ×_z a ⟶ a` along the section of `σ`, seen from the narrow import.
example {C : SSet.{u}} [C.Quasicategory] {p₀ p₁ : (Δ[0] : SSet.{u}) ⟶ C}
    {e : (Δ[1] : SSet.{u}) ⟶ C} (P : SlicePullback p₀ p₁ e)
    {a b : (simplicialOvercategory p₁) _⦋0⦌} (σ : Edge a b)
    (r : HomotopyCategory.mk ((simplicialOvercategoryProjection p₁).app (op ⦋0⦌) b) ⟶
      HomotopyCategory.mk ((simplicialOvercategoryProjection p₁).app (op ⦋0⦌) a))
    (hr : r ≫ homMk (σ.map (simplicialOvercategoryProjection p₁)) = 𝟙 _)
    (r' : HomotopyCategory.mk ((simplicialOvercategoryProjection p₁).app (op ⦋0⦌) b) ⟶ _)
    (hr' : r' ≫ homMk (P.edge b) = 𝟙 _) :
    ∃ χ, χ ≫ homMk (P.edge a) = r := by
  obtain ⟨χ, h, -⟩ := P.exists_hom σ r r' (hr.trans hr'.symm)
  exact ⟨χ, h⟩
