module

import HigherToposTheory

open HigherToposTheory

-- Corepresentability on a presentable quasicategory (HTT Proposition 5.5.2.7)
example : List Lean.Name := [
  ``PresentableCorepresentability.corepresentable_iff_accessible_and_preservesSmallLimits,
  ``PresentableCorepresentability.corepresentable_iff_accessible_and_preservesSmallLimits_inAmbient,
  ``PresentableCorepresentability.initial_classifier_iff,
  ``PresentableCorepresentability.initial_ambientClassifier_iff,
  ``PresentableCorepresentability.ambientClassifierPullback,
  ``PresentableCorepresentability.ambientCorepresentingMap]
