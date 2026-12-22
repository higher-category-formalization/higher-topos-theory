module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``printedYonedaOvercategoryToClassifier_projection,
   ``categoricalEquivalences_printedYonedaOvercategoryToClassifier,
   ``printedIndYoneda, ``printedIndYoneda_ι, ``printedIndYoneda_isFullyFaithful,
   ``printedIndYoneda_evaluation, ``printedIndEvaluation_corepresentable,
   ``isColimitDiagram_indObjects_inclusion, ``isColimitDiagram_printedIndEvaluation,
   ``hasSmallKappaFilteredColimits_indObjects, ``isKappaCompactObject_printedIndYonedaVertex,
   ``printedIndCorepresentable_equivalent_evaluation, ``printedIndYoneda_isKappaCompact]
