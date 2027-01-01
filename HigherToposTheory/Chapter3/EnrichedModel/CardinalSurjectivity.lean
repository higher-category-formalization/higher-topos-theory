module

import all HigherToposTheory.Chapter1.CardinalAccessibleSurjectivity
public import HigherToposTheory.Chapter1.AccessibleSurjectivitySubcategories
public import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.CategoryTheory.Limits.Types.Filtered

@[expose] public section

/-!
# Small generation by surjectivity tests at a regular cardinal

The regular-cardinal argument, including closure under μ-small tuples and
the construction of a small presentation, is shared with Chapter 1
(`CardinalAccessibleSurjectivity`). Keep the enriched model's μ parameter
for its callers.
-/

open CategoryTheory

universe u v w

namespace HigherToposTheory.EnrichedModel

variable {C : Type v} [Category.{w} C] {I : Type u}
  {μ : Cardinal.{u}} [Fact μ.IsRegular]
  (F G : I → C ⥤ Type u) (α : ∀ i, F i ⟶ G i)
  [hFμ : ∀ i, (F i).IsCardinalAccessible μ]
  [hGμ : ∀ i, (G i).IsCardinalAccessible μ]

include hFμ hGμ in
/-- A full subcategory of a μ-accessible category defined by a small
family of μ-accessible set-valued surjectivity tests is
accessible. -/
theorem isAccessibleSubcategory_of_cardinalFilteredColimitSurjectivity
    [IsCardinalAccessibleCategory C μ] :
    IsAccessibleSubcategory.{u} (fun X : C ↦ ∀ i, Function.Surjective ((α i).app X)) :=
  HigherToposTheory.isAccessibleSubcategory_of_cardinalFilteredColimitSurjectivity F G α (ρ := μ)

end HigherToposTheory.EnrichedModel
