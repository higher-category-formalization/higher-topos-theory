module

import HigherToposTheory.Chapter7.SmallProObjects

/-! The narrow import exposes both assertions of HTT 7.1.6.2 in their corrected forms. -/

open HigherToposTheory

example : List Lean.Name :=
  [ ``presheafOpOfFunctor
  , ``exists_presheafOpOfFunctor_eq
  , ``isIndObject_op_iff_isKappaLeftExact
  , ``preimage_indObjects_op_eq_leftExactFunctorsToSpaces
  , ``isIndObject_op_iff_isLeftExact
  , ``isIndObject_op_iff_preservesFiniteLimits
  , ``exists_regular_forall_isColimitDiagram_comp_of_small
  , ``exists_isSmallKappaContinuous_iff_isIdempotentComplete
  , ``exists_isSmallKappaContinuous_spaces_iff_isIdempotentComplete
  ]
