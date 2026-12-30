import HigherToposTheory.Chapter5.SiftedSimplicialSets
import Examples.DiagonalCofinal
import Examples.FilteredContractible

/-!
Examples for HTT Definition 5.5.8.1, Example 5.5.8.3 and Proposition 5.5.8.7.
-/

open CategoryTheory Limits MonoidalCategory HigherToposTheory SSet
open CartesianMonoidalCategory (fst lift lift_fst)
open scoped Simplicial

universe u

namespace SiftedSimplicialSetsTests

/-! ### The point, checked by hand -/

-- `Δ⁰ × Δ⁰` is terminal, so the diagonal of `Δ⁰` is an isomorphism, hence cofinal.
theorem isSifted_point : HigherToposTheory.IsSifted (Δ[0] : SSet.{u}) where
  nonempty := ⟨stdSimplex.obj₀Equiv.symm 0⟩
  isCofinal_diag := by
    have : IsIso (lift (𝟙 _) (𝟙 _) : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[0]) :=
      ⟨fst _ _, lift_fst _ _, CartesianMonoidalCategory.hom_ext _ _
        (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
    exact isCofinal_of_isIso _

/-! ### Condition (1) is not redundant -/

private theorem isEmpty_boundary_zero (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((∂Δ[0] : SSet.{u}).obj n) :=
  ⟨fun z ↦ by simpa [boundary_zero] using z.2⟩

-- The empty simplicial set `∂Δ⁰` has a cofinal diagonal, since `∂Δ⁰ × ∂Δ⁰` is again empty
-- and the diagonal is an isomorphism. It has no vertex, so it is not sifted.
example : IsCofinal (lift (𝟙 _) (𝟙 _) : (∂Δ[0] : SSet.{u}) ⟶ ∂Δ[0] ⊗ ∂Δ[0]) ∧
    ¬ HigherToposTheory.IsSifted (∂Δ[0] : SSet.{u}) := by
  have : IsIso (lift (𝟙 _) (𝟙 _) : (∂Δ[0] : SSet.{u}) ⟶ ∂Δ[0] ⊗ ∂Δ[0]) := by
    refine ⟨fst _ _, lift_fst _ _, ?_⟩
    ext n x <;> exact (isEmpty_boundary_zero n).elim x.1
  exact ⟨isCofinal_of_isIso _, fun h ↦ (isEmpty_boundary_zero _).elim (Classical.choice h.1)⟩

/-! ### Filtered ∞-categories (Example 5.5.8.3) -/

-- The nerve of `ℕ` is filtered, hence sifted.
example : HigherToposTheory.IsSifted (nerve ℕ) :=
  DiagonalCofinalTests.isFiltered_nerve_nat.isSifted

-- Every standard simplex has a top vertex, so it is filtered, hence sifted.
theorem isSifted_stdSimplex (n : ℕ) : HigherToposTheory.IsSifted (Δ[n] : SSet.{u}) :=
  IsFiltered.isSifted <| (isKappaFiltered_iff_of_iso (stdSimplex.isoNerve.{u} n) _).2 <|
    (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun _ _ ↦ ⟨⊤, fun _ _ ↦ le_top⟩

/-! ### Two points (Proposition 5.5.8.7) -/

-- The discrete two-point simplicial set has a vertex but is not weakly contractible. By
-- Proposition 5.5.8.7 it is not sifted, so its diagonal is not cofinal.
example : ¬ IsCofinal (lift (𝟙 _) (𝟙 _) :
    nerve (ULift.{u} (Unit ⊕ Unit)) ⟶ nerve (ULift.{u} (Unit ⊕ Unit)) ⊗
      nerve (ULift.{u} (Unit ⊕ Unit))) := fun h ↦
  FilteredContractibleTests.not_isWeaklyContractible_twoPoints
    (IsSifted.isWeaklyContractible ⟨⟨nerveEquiv.symm (ULift.up (Sum.inl ()))⟩, h⟩)

end SiftedSimplicialSetsTests
