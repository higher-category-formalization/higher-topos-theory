module

import HigherToposTheory.Chapter5.CompactFilteredLifts

/-! The module on lifts out of compact objects gives its public names. -/

open HigherToposTheory

example : List Lean.Name :=
  [``IsKappaCompactObject.exists_fixedSourceArrows_lift, ``simplicialRightConeLeg]
