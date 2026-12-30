module

import HigherToposTheory.Chapter5.LeftAdjointUniqueness

/-! `Chapter5/LeftAdjointUniqueness.lean` provides both of its former theorems. -/

example : List Lean.Name :=
  [``HigherToposTheory.areHomotopic_of_opFunctor_map
  , ``HigherToposTheory.IsQuasicategoryLeftAdjoint.areHomotopic_leftAdjoint]
