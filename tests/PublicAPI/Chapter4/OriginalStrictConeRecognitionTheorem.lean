module

import HigherToposTheory

-- OriginalStrictConeRecognitionTheorem (HTT Theorem 4.2.4.1)
example : List Lean.Name :=
  [``HigherToposTheory.StrictEnrichedCocone.isColimitDiagram_nerve_iff_exhibitsHomotopyColimit,
    ``HigherToposTheory.StrictEnrichedCocone.isColimitDiagram_nerve_iff_conicalReplacementMate,
    ``HigherToposTheory.StrictEnrichedCocone.conicalReplacementMate_weakEquivalence_iff_of_replacements,
    ``HigherToposTheory.StrictEnrichedCone.isLimitDiagram_nerve_iff_exhibitsHomotopyLimit]
