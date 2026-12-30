module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``isSmallKappaCompact_printedPresheaf_iff_exists_small_diagram,
    ``isSmallKappaCompact_printedPresheaf_iff, ``IsRetractOfSmallPrintedYonedaColimit,
    ``isSmallKappaCompact_printedYonedaVertex, ``isSmallKappaCompact_of_retract,
    ``exists_printedYonedaDensityStageRetract, ``exists_printedYonedaDensityStageColimit,
    ``exists_factor_identity_of_isSmallKappaCompact, ``rightConeLegEdge, ``rightConeLeg_edge_eq,
    ``HasSmallKappaFilteredColimits.printedPresheaves, ``isKappaCompactObject_printedPresheaf_iff,
    ``isKappaCompactObject_printedPresheaf_iff_exists_small_diagram]
