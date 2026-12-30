module

public import HigherToposTheory.Chapter5.KappaRightExactSubcategoryColimits

import HigherToposTheory.Chapter4.CombinatorialModelNerveLimits

/-!
# `Cat_∞^{Rex(κ)}` has small `κ`-filtered colimits (HTT Proposition 5.5.7.11)

[HTT Proposition 5.5.7.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=522): for a regular
cardinal `κ`, the `∞`-category `Cat_∞^{Rex(κ)}` admits small `κ`-filtered colimits, and the
inclusion `Cat_∞^{Rex(κ)} ⊆ Cat_∞` preserves small `κ`-filtered colimits.

`KappaRightExactSubcategoryColimits` proves this from the existence of small `κ`-filtered
colimits in `Cat_∞`. That existence is a special case of HTT Corollary 4.2.4.8
(`exists_small_colimitDiagram_catInfinity`), so the proposition holds without hypotheses.
Regularity of `κ` is part of `IsKappaFiltered`, so it is not assumed separately.
-/

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- `Cat_∞` admits small `κ`-filtered colimits (a special case of HTT Corollary 4.2.4.8). -/
theorem catInfinityHasSmallKappaFilteredColimits (κ : Cardinal.{u}) :
    CatInfinityHasSmallKappaFilteredColimits.{u} κ :=
  fun _ p ↦ exists_small_colimitDiagram_catInfinity p

/-- **HTT Proposition 5.5.7.11.** The subcategory `Cat_∞^{Rex(κ)} ⊆ Cat_∞` admits small
`κ`-filtered colimits, and the inclusion preserves small `κ`-filtered colimits. -/
theorem catRexKappa_smallKappaFilteredColimits (κ : Cardinal.{u}) :
    (∀ {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
      ∀ p : K ⟶ (catRexKappa.{u, u} κ : SSet.{u + 1}),
        ∃ c : simplicialRightCone K ⟶ (catRexKappa.{u, u} κ : SSet.{u + 1}),
          simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c) ∧
    (∀ {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
      ∀ q : simplicialRightCone K ⟶ (catRexKappa.{u, u} κ : SSet.{u + 1}),
        IsColimitDiagram q → IsColimitDiagram (q ≫ (catRexKappa.{u, u} κ).ι)) :=
  catRexKappa_hasSmallKappaFilteredColimits_and_preserves
    (catInfinityHasSmallKappaFilteredColimits κ)

end HigherToposTheory
