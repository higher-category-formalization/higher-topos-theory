module

import HigherToposTheory.Chapter6.MonomorphismClassLocalization

/-!
Import check for `HigherToposTheory.Chapter6.MonomorphismClassLocalization` and
`HigherToposTheory.Chapter6.InfinityToposSmallSetLocalization`.
-/

open HigherToposTheory

example : List Lean.Name := [
  ``localObjectsFor,
  ``IsInfinityTopos.exists_smallSetLocalization,
  ``IsInfinityTopos.exists_small_generators_of_isPullbackStable,
  ``IsInfinityTopos.isPullbackStableArrowClass_stronglySaturatedClosure,
  ``IsInfinityTopos.stronglySaturatedClosure_eq_saturatedClosure,
  ``IsInfinityTopos.isTopologicalStronglySaturated_stronglySaturatedClosure,
  ``IsInfinityTopos.localObjectsFor_stronglySaturatedClosure,
  ``IsInfinityTopos.exists_topologicalLocalization_localObjectsFor]
