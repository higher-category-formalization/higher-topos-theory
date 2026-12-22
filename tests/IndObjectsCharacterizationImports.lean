module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``HasFilteredYonedaPresentation,
    ``PreservesPrintedPresheafKappaSmallLimits,
    ``HasFilteredYonedaPresentation.isIndObject,
    ``HasFilteredYonedaPresentation.preservesKappaSmallLimits,
    ``isIndObject_of_preservesPrintedPresheafKappaSmallLimits,
    ``printedYonedaDensityProjection,
    ``smallOppositePrintedYonedaDensityProjection_lift,
    ``printedYonedaDensity_classification,
    ``printedYonedaDensity_comparison_of_areHomotopic,
    ``IndDensityClassifierComparison.printedYonedaDensity_classifierComparison,
    ``isKappaFiltered_printedYonedaDensityIndex_iff_isIndObject,
    ``IsIndObject.isKappaFiltered_printedYonedaDensityIndex,
    ``isIndObject_iff_hasFilteredYonedaPresentation,
    ``isIndObject_iff_preservesPrintedPresheafKappaSmallLimits,
    ``hasFilteredYonedaPresentation_of_densityIndex,
    ``isIndObject_iff_hasFilteredYonedaPresentation_of_classifierComparison,
    ``isIndObject_iff_preservesPrintedPresheafKappaSmallLimits_of_classifierComparison]
