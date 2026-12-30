module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- PadicOrdinaryFiniteCohomology
example : List Lean.Name :=
  [``WielandProfiniteSite.ordinaryFiniteRep,
    ``WielandProfiniteSite.ordinaryFiniteClassMap,
    ``WielandProfiniteSite.finiteStageComparison,
    ``WielandProfiniteSite.finiteStageComparison_natural,
    ``WielandProfiniteSite.ordinaryFiniteCohomologyDiagram,
    ``WielandProfiniteSite.ordinaryFiniteCohomologyDiagram_map,
    ``WielandProfiniteSite.finiteCohomologyDiagramComparison,
    ``WielandProfiniteSite.ordinaryFiniteInflation,
    ``WielandProfiniteSite.ordinaryFiniteCohomologyCocone,
    ``WielandProfiniteSite.ordinaryFiniteCohomologyCocone_ι_app,
    ``WielandProfiniteSite.isColimit_ordinaryFiniteCohomology,
    ``WielandProfiniteSite.exists_ordinaryFiniteInflation_class,
    ``WielandProfiniteSite.ordinaryFiniteInflation_eq_zero_iff,
    ``WielandProfiniteSite.continuousCohomology_subsingleton_iff_eventualOrdinary]
