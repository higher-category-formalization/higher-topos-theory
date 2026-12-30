module

import HigherToposTheory

open HigherToposTheory

-- The shift argument for HTT Proposition 6.4.4.9 (iv) and HTT Theorem 6.4.1.5 (4) ⇒ (6)
-- (Hub #4244)
example : List Lean.Name :=
  [``htt6449, ``htt6415_four_imp_six, ``NToposGiraud.htt6449_iv,
    ``NToposGiraud.htt6449_iv_of_isFinal, ``NToposGiraud.htt6449_iv_top,
    ``NToposGiraud.hasDisjointCoproducts_of_isLocalMorphismClass,
    ``NToposGiraud.hasSmallTruncatedDescentIff_of_isLocalMorphismClass,
    ``NToposGiraud.exists_pairing, ``NToposGiraud.isTruncatedMorphism_of_isNEfficientGroupoid,
    ``AugmentedSimplicialObjectIn.decalageToZero]
