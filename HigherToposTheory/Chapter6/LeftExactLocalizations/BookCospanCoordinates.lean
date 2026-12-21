module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.CenterComparisonCoordinates
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import all HigherToposTheory.Chapter6.ArrowPullbacks

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint ι₁_braiding_eq_leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory
open Chapter5.ArrowLimits

local notation "I" => Δ[1]
local notation "K" => Λ[2, 2]

noncomputable def bookCospanInSquare : (K : SSet.{u}) ⟶ I ⊗ I :=
  sJoinInr Δ[0] (K : SSet.{u}) ≫ horn22LeftConeIsoSquare.hom

set_option backward.isDefEq.respectTransparency false in
theorem bookCospanInSquare_first :
    SSet.horn₂₂.ι₀₂.{u} ≫ bookCospanInSquare = leftCylinderEndpoint 1 I := by
  dsimp only [bookCospanInSquare]
  rw [pullbackChart, productSquareCospan_eq_assoc, ← Category.assoc,
    productSquareCospan_first, ι₁_braiding_eq_leftCylinderEndpoint]

set_option backward.isDefEq.respectTransparency false in
theorem bookCospanInSquare_second :
    SSet.horn₂₂.ι₁₂.{u} ≫ bookCospanInSquare = SSet.ι₁ := by
  dsimp only [bookCospanInSquare]
  rw [pullbackChart, productSquareCospan_eq_assoc, ← Category.assoc,
    productSquareCospan_second]
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]

set_option backward.isDefEq.respectTransparency false in
theorem bookCospanApexInSquare :
    sJoinInl (Δ[0] : SSet.{u}) (K : SSet.{u}) ≫ horn22LeftConeIsoSquare.hom =
      SSet.yonedaEquiv.symm leafComparisonApex := by
  rw [pullbackChart, ← Category.assoc, cospanConeProductIso_apex]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k
  · fin_cases k; rfl
  · fin_cases k; rfl

end HigherToposTheory
