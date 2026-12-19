module

import HigherToposTheory.Chapter2.SimplicialSetInduction

/-! The induction principle of HTT Lemma 2.2.3.5 is exported by its narrow module. -/

example : List Lean.Name := [
  ``HigherToposTheory.simplicialSet_induction_skeleton,
  ``HigherToposTheory.simplicialSet_induction_of_hasDimensionLT,
  ``HigherToposTheory.simplicialSet_induction]
