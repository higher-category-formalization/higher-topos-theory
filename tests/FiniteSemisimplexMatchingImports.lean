module

import HigherToposTheory.Chapter6.FiniteSemisimplexMatching

/-! The finite-index facts and the coskeletality consumer are exposed by the chapter module. -/

open HigherToposTheory.SemiSimplexCoskeletal

example : List Lean.Name :=
  [``finite_nerve_semiSlice, ``finite_nerve_raisedSemiSlice_op, ``isCoskeletal_postcomp_of_isLeftExact]
