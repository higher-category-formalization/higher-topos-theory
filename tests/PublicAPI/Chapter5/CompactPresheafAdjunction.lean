module

import HigherToposTheory

open HigherToposTheory

-- CompactPresheafAdjunction (HTT Proposition 5.3.4.18)
example : List Lean.Name :=
  [``printedCompactPresheaves,
    ``printedCompactYoneda,
    ``printedCompactYoneda_isFullyFaithful,
    ``admits_original_kappa_small_colimits,
    ``exists_original_colimit_of_printedCompactYoneda_adjoint,
    ``admits_original_kappa_small_colimits_iff_exists_leftAdjoint_printedCompactYoneda,
    ``IsQuasicategoryLeftAdjoint,
    ``IsColimitDiagram,
    ``hasSmallColimits_nerve_iff,
    ``isColimitDiagram_nerve_iff,
    ``rightConeApex,
    ``posetNerveEval]
