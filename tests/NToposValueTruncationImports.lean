module

import HigherToposTheory.Chapter6.NToposValueTruncation

/-! The module `HigherToposTheory.Chapter6.NToposValueTruncation` alone exposes its results,
together with the Čech-induction and efficiency API that their statements use. -/

open HigherToposTheory

example : List Lean.Name :=
  [``isTruncatedObject_of_forall_isNEfficientGroupoid,
    ``isTruncatedObject_rightAdjoint_of_forall_isNEfficientGroupoid,
    ``SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff,
    ``SiteSheaves.essentialImageProperty_of_isTruncatedObject, ``IsEffectiveGroupoid,
    ``IsNEfficientGroupoid]
