module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- SimplexReduction
example : List Lean.Name := [
  ``simplicialSet_induction_of_finite,
  ``simplicialSet_induction_of_boundaryPushouts]
