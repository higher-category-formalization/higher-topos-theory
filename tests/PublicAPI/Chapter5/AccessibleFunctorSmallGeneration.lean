module

import HigherToposTheory

open HigherToposTheory HigherToposTheory.FunctorAccessibility

-- Small generation of functor quasicategories for HTT Proposition 5.4.4.3
example : List Lean.Name := [
  ``exists_smallFilteredPresentation_joinDiagramComma,
  ``exists_smallModel_compactGeneratorFunctors,
  ``exists_sharpCardinalForSmallShape,
  ``smallGeneration_of_sharpRank]
