module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The two inclusions of the middle vertex of a 2-simplex, with arbitrary
source, agree as maps. -/
theorem const_middleVertex_eq (A : SSet.{u}) :
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : A ⟶ Δ[1]) ≫ stdSimplex.δ (0 : Fin 3) =
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : A ⟶ Δ[1]) ≫ stdSimplex.δ (2 : Fin 3) := by
  have h₀ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : A ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ (1 : Fin 2) := by
    rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
  have h₁ : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : A ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ (0 : Fin 2) := by
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
  rw [h₀, h₁, Category.assoc, Category.assoc]
  have hδ : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro k
    fin_cases k; rfl
  rw [hδ]

end HigherToposTheory
