module

import HigherToposTheory

open HigherToposTheory.FunctorAccessibility

example : List Lean.Name :=
  [``range_ihom_map_fullSubcategory, ``isFullyFaithful_ihom_map_fullSubcategory,
    ``categoricalEquivalences_joinCommaMap, ``isFilteredPresentation_reindex_joinCommaCone,
    ``hasSmallKappaFilteredColimits_lift_iff, ``isSmallKappaCompact_lift_iff,
    ``hasSmallKappaFilteredColimits_functor]
