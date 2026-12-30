module

public import HigherToposTheory

/-!
# Public API check for `HigherToposTheory.Chapter7.RealSignTable`
-/

public section

example : List Lean.Name :=
  [ ``HigherToposTheory.RealSemialgebraic.RealSign
  , ``HigherToposTheory.RealSemialgebraic.realSign
  , ``HigherToposTheory.RealSemialgebraic.realSign_mul
  , ``HigherToposTheory.RealSemialgebraic.realSign_eq_of_mul_eq
  , ``HigherToposTheory.RealSemialgebraic.realSign_pow_eq
  , ``HigherToposTheory.RealSemialgebraic.realSign_eval_eq_of_no_roots
  , ``HigherToposTheory.RealSemialgebraic.allRoots
  , ``HigherToposTheory.RealSemialgebraic.sortedList
  , ``HigherToposTheory.RealSemialgebraic.evalSigns
  , ``HigherToposTheory.RealSemialgebraic.signTableAt
  , ``HigherToposTheory.RealSemialgebraic.signTable
  , ``HigherToposTheory.RealSemialgebraic.mem_signTable_iff
  , ``HigherToposTheory.RealSemialgebraic.signTable_length_le
  , ``HigherToposTheory.RealSemialgebraic.compressTable
  , ``HigherToposTheory.RealSemialgebraic.compressTable_signTableAt
  , ``HigherToposTheory.RealSemialgebraic.pseudoModWithExp
  , ``HigherToposTheory.RealSemialgebraic.pseudoModWithExp_spec
  , ``HigherToposTheory.RealSemialgebraic.signTable_eq_of_deriv_and_root_signs_eq
  ]
