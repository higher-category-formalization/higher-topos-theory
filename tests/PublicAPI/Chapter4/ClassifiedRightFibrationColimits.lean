module

import HigherToposTheory

-- ClassifiedRightFibrationColimits (used for HTT Lemma 6.1.3.5)
example : List Lean.Name :=
  [``HigherToposTheory.oppositeSpacesClassifier,
    ``HigherToposTheory.RightFibrationClassifiedBy,
    ``HigherToposTheory.oppositeCoconeDiagram_spacesClassifier,
    ``HigherToposTheory.isColimitDiagram_iff_classifiedRightSectionRestriction,
    ``HigherToposTheory.uliftRightConeDiagram,
    ``HigherToposTheory.uliftRightConeDiagram_restrict,
    ``HigherToposTheory.isColimitDiagram_iff_classifiedRightSectionRestriction_native]
