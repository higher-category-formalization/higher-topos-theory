module

import HigherToposTheory.Chapter6.LTopSlicesPreserveColimits

/-! The narrow import exposes HTT Proposition 6.3.5.14 and the fiber equivalences it uses. -/

open CategoryTheory SSet HigherToposTheory

universe u

example : List Lean.Name :=
  [ ``ClassifiesCartesianFibration.exists_fiberEquivalences
  , ``exists_lift_simplicialOvercategory
  , ``IsInfinityTopos.factorsThroughLTopOp
  , ``IsInfinityTopos.exists_isSliceFunctor_of_classifies
  , ``IsInfinityTopos.exists_isSliceFunctor
  , ``IsSliceFunctor.preservesSmallColimits
  ]

/-- The object of `LTopᵒᵖ` of an ∞-topos has the ∞-topos as its underlying ∞-category. -/
example {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    IsInfinityTopos.{u, u + 1} (LTopOpObject (toposVertex hX)) := by
  rwa [LTopOpObject_toposVertex]
