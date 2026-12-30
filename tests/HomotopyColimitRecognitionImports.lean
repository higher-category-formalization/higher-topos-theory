module

import HigherToposTheory.Chapter4.HomotopyColimitRecognitionTheorem
import HigherToposTheory.Chapter4.OrdinaryEnrichedCoconeRecognition

open HigherToposTheory

example : List Lean.Name := [
  ``HomotopyColimitRecognition,
  ``homotopyColimitRecognition,
  ``StrictEnrichedCocone.isColimitDiagram_nerve_iff_exhibitsHomotopyColimit,
  ``StrictEnrichedCone.isLimitDiagram_nerve_iff_isColimitDiagram_opposite,
  ``StrictEnrichedCone.isLimitDiagram_nerve_iff_exhibitsHomotopyLimit,
  ``DiscreteIndex.raisedCocone,
  ``DiscreteIndex.raisedCocone_nerve,
  ``DiscreteIndex.isColimitDiagram_strictCoconeNerve_iff,
  ``DiscreteIndex.bifibrantCocone,
  ``DiscreteIndex.isColimitDiagram_bifibrantCoconeNerve_iff]
