module

import HigherToposTheory

open HigherToposTheory.FunctorAccessibility

example : List Lean.Name :=
  [``presentationArrowCommaIsoStageFactors,
   ``presentationArrowCommaIsoStageFactors_stage,
   ``presentationArrowCommaIsoStageFactors_triangle,
   ``isWeaklyContractible_presentationArrowComma,
   ``isCofinal_joinCommaOfCone_of_smallCompact,
   ``canonicalSlice_of_smallCompactPresentation,
   ``isKappaFiltered_joinComma_of_diagramComparisons]
