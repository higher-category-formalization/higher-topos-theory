module

import HigherToposTheory

open HigherToposTheory

-- Non-replete refutation of the printed HTT Proposition 5.4.7.11 (Hub #3700)
example : List Lean.Name :=
  [``LocallyCocartesianSectionsNonRepleteCounterexample.coskZero,
    ``LocallyCocartesianSectionsNonRepleteCounterexample.coskZero.ihomIso,
    ``LocallyCocartesianSectionsNonRepleteCounterexample.isFinal_largeCatInfinity_of_iso,
    ``LocallyCocartesianSectionsNonRepleteCounterexample.DoubleExponentialObj,
    ``LocallyCocartesianSectionsNonRepleteCounterexample.doubleExponentialSpec,
    ``LocallyCocartesianSectionsNonRepleteCounterexample.doubleExponentialSubcategory,
    ``LocallyCocartesianSectionsNonRepleteCounterexample.exists_isLimitDiagram_doubleExponentialSubcategory,
    ``LocallyCocartesianSectionsNonRepleteCounterexample.isLimitDiagram_comp_doubleExponentialSubcategory_ι,
    ``LocallyCocartesianSectionsNonRepleteCounterexample.doubleExponentialObj_ihom,
    ``LocallyCocartesianSectionsNonRepleteCounterexample.counterexampleProjection,
    ``LocallyCocartesianSectionsNonRepleteCounterexample.not_doubleExponentialObj_edgeCocartesianSections,
    ``PrintedLocallyCocartesianSectionsStatement,
    ``not_printedLocallyCocartesianSectionsStatement]
