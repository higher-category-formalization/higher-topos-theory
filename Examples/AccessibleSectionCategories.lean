module

public import HigherToposTheory.Chapter5.AccessibleSectionCategories

/-! A moving instance of the proved part of HTT Corollary 5.4.7.17.

Condition (c) of HTT Proposition 5.4.7.11 for accessible functors
(`isAccessibleFunctor_arrow_iff`) is unconditional. Applied to the diagonal
`Y ⟶ Fun(Δ¹, Y)`, which sends an object to its identity arrow, it shows that the diagonal of
an accessible ∞-category is accessible, because both of its evaluations are the identity of
`Y`. We instantiate this at `Y = Ind_ℵ₀(Δ⁰)`, the ∞-category of ℵ₀-filtered (Ind-)objects
over the point. -/

public section

open CategoryTheory Limits SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.Examples.AccessibleSectionCategories

noncomputable section

universe u

open HigherToposTheory.AccessibleFunctorsDefinition

/-- The diagonal `Y ⟶ Fun(Δ¹, Y)`. -/
abbrev diagonal (Y : SSet.{u}) : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj Y :=
  curry (snd (Δ[1] : SSet.{u}) Y)

/-- Both evaluations of the diagonal are the identity. -/
theorem diagonal_comp_arrowEvaluation (Y : SSet.{u}) (v : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :
    diagonal Y ≫ arrowEvaluation v Y = 𝟙 Y := by
  rw [arrowEvaluation_eq_evalAtVertex, comp_evalAtVertex, uncurry_curry, lift_snd]

/-- The diagonal of an accessible ∞-category is an accessible functor. -/
theorem isAccessibleFunctor_diagonal {Y : SSet.{u + 1}} (hY : IsAccessible.{u} Y) :
    IsAccessibleFunctor.{u} (diagonal Y) := by
  refine (isAccessibleFunctor_arrow_iff hY hY (diagonal Y)).2 fun v ↦ ?_
  rw [diagonal_comp_arrowEvaluation]
  exact IsAccessibleFunctor.id hY

/-- The ∞-category of Ind-objects of the point is accessible. -/
theorem isAccessible_indPoint :
    IsAccessible.{u} (indObjects (Δ[0] : SSet.{u}) Cardinal.aleph0.{u} : SSet.{u + 1}) :=
  IsAccessible.indObjects _ Cardinal.isRegular_aleph0

/-- The diagonal of `Ind_ℵ₀(Δ⁰)` is accessible. -/
example : IsAccessibleFunctor.{u}
    (diagonal (indObjects (Δ[0] : SSet.{u}) Cardinal.aleph0.{u} : SSet.{u + 1})) :=
  isAccessibleFunctor_diagonal isAccessible_indPoint

end

end HigherToposTheory.Examples.AccessibleSectionCategories
