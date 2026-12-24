module

import HigherToposTheory.Chapter5.SaturatedFactorizationSystems

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``IsSaturated.preimage, ``rightOrthogonal_saturatedClosure,
    ``isFactorizationSystem_saturatedClosure,
    ``IsPresentableQuasicategory.isFactorizationSystem_of_isSmallGeneratedSaturated,
    ``IsPresentableQuasicategory.mem_of_isSmallGeneratedSaturated,
    ``IsPresentableQuasicategory.exists_edge_mem_isLocal]

-- The universes unify for a large quasicategory with small colimits one level below, and the module
-- alone gives the description of the class by its right orthogonal.
example {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsPresentableQuasicategory.{u, u + 1} C)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)} (hS : IsSmallGeneratedSaturated.{u + 1, u} S) :
    S = leftOrthogonal (rightOrthogonal S) :=
  (IsPresentableQuasicategory.isFactorizationSystem_of_isSmallGeneratedSaturated.{u + 1, u}
    hC hS).left_eq_leftOrthogonal
