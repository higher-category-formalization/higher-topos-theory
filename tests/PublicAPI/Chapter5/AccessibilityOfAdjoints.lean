module

import HigherToposTheory

/-! Public import checks for the accessibility of adjoint functors (HTT 5.4.7.7). -/

open HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.exists_isSmallKappaContinuous_of_hasAdjoint,
   ``HigherToposTheory.IsQuasicategoryLeftAdjoint.exists_isSmallKappaContinuous_rightAdjoint,
   ``HigherToposTheory.IsQuasicategoryLeftAdjoint.isSmallKappaContinuous_of_accessibleSource]
