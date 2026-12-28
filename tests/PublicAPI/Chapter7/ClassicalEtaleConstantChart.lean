import HigherToposTheory

open HigherToposTheory.HoyoisTestSpaceNaturality

example : List Lean.Name :=
  [``completedConstantTest,
   ``completedConstantTestUnit,
   ``completedConstantTestUnit_isIso]
