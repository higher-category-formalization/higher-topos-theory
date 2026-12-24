module

import HigherToposTheory

open HigherToposTheory HigherToposTheory.FunctorAccessibility

example : List Lean.Name :=
  [``isAccessibleQuasicategory_functor_of_liftedIndPresentation,
    ``isAccessibleQuasicategory_functor, ``exists_sharpRank_indEquivalence_functor,
    ``smallGeneration_of_sharpRank, ``joinDiagramCommaEval,
    ``exists_smallFilteredPresentation_joinDiagramComma,
    ``exists_indExtension_of_smallModel_compactGeneratorFunctors,
    ``exists_filteredDensityCone_printedIndYoneda,
    ``IsKappaAccessibleQuasicategoryOfInd.sharpRank_compactModel_and_generates]
