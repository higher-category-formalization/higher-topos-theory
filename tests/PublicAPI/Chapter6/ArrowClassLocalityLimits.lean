module

import HigherToposTheory

open HigherToposTheory

-- HTT Lemma 6.1.3.7 (2) ⇔ (3) and HTT Proposition 6.1.6.3 without hypotheses
example : List Lean.Name :=
  [``arrowClassRightClassifier,
    ``oppositeSpacesClassifier_arrowClassRightClassifier,
    ``arrowClassRightClassifier_classifies,
    ``isColimitDiagram_arrowClassRightClassifier_iff,
    ``preservesSmallLimits_arrowClassPresheaf_iff,
    ``arrowClassLocalityPreservesLimits,
    ``exists_classifyingObject_iff_local_and_essentiallySmall_of_universal,
    ``exists_classifyingObject_iff_rootLocal_and_essentiallySmall_of_universal]
