module

import HigherToposTheory

open HigherToposTheory

-- SmallColimitDescent (HTT 6.1.3.9: the descent condition is HasColimitDescent)
example : List Lean.Name :=
  [``SmallColimitDescent.universal_and_cartesianArrowPushouts_iff_hasColimitDescent]
