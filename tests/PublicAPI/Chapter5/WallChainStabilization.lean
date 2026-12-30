module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``wallEulerChar_succ,
   ``wallEulerChar_eq_zero_of_free_below,
   ``exists_bounded_free_homotopyEquiv_of_wallEulerChar_eq_zero]
