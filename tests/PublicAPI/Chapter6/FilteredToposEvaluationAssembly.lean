module

import HigherToposTheory

open HigherToposTheory

-- FilteredToposEvaluationAssembly (HTT Proposition 6.3.3.5 over a filtered poset)
example : List Lean.Name :=
  [``IsInfinityTopos.cartesianSections_upperSet,
    ``exists_geometricMorphism_cartesianSectionsEvaluation_of_isInfinityTopos,
    ``isInfinityTopos_cartesianSections_filtered,
    ``exists_geometricMorphism_cartesianSectionsEvaluation_filtered]
