module

import HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.printedCompactPresheaves,
    ``HigherToposTheory.printedCompactYoneda,
    ``HigherToposTheory.printedCompactYoneda_ι,
    ``HigherToposTheory.printedCompactYoneda_isFullyFaithful,
    ``HigherToposTheory.exists_original_colimit_of_printedCompactYoneda_adjoint,
    ``HigherToposTheory.admits_original_kappa_small_colimits_iff_exists_leftAdjoint_printedCompactYoneda]
