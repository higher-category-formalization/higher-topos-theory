module

import HigherToposTheory

open HigherToposTheory

-- Truncated colimit descent under the hypotheses of HTT Proposition 6.4.4.9 (Hub #4244)
example : List Lean.Name :=
  [``NToposGiraud.truncatedArrows_coe_eq_truncatedMorphismClass,
    ``NToposGiraud.hasSmallTruncatedDescentIff_of_htt6449]
