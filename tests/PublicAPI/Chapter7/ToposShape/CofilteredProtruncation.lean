module

import HigherToposTheory

open HigherToposTheory.ToposShape

example : List Lean.Name :=
  [``exists_filteredCorepresentableCocone, ``CofilteredProtruncationPresentation,
    ``CofilteredProtruncationPresentation.isLimitDiagram_pre,
    ``postnikovRefinementStages, ``CofilteredPostnikovRefinement,
    ``exists_cofilteredPostnikovRefinement, ``exists_cofilteredProtruncationPresentation]
