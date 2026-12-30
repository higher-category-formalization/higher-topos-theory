module

import HigherToposTheory

open HigherToposTheory

/-- The Book root exports HTT Lemma 5.5.6.17, its variant without a lower bound on
`k`, its trivial-fibration forms and the restriction and evaluation equations of the
diagonal. -/
example : List Lean.Name := [
  ``functorDiagonal,
  ``uncurry_functorDiagonal,
  ``functorDiagonal_pre,
  ``functorDiagonal_evaluation,
  ``isHomotopyTruncated_iff_rlp_monomorphisms_pre_boundary,
  ``isHomotopyTruncated_sub_two_iff_functorDiagonal,
  ``isHomotopyTruncated_iff_functorDiagonal,
  ``isHomotopyTruncated_iff_functorDiagonal_of_any,
  ``isHomotopyTruncated_sub_two_iff_rlp_monomorphisms_evaluation
]
