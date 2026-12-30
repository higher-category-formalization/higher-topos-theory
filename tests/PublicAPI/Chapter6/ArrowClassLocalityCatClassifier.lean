module

import HigherToposTheory

open HigherToposTheory

-- HTT Lemma 6.1.3.7 (clause (1) and full three-way equivalence (1) ⇔ (2) ⇔ (3))
example : List Lean.Name :=
  [``classifiesAsCartesian_iff_cartesianFibrationClassifiedBy,
    ``exists_classifiesAsCartesian,
    ``oppositeCatClassifier,
    ``catClassifierOfOpposite,
    ``oppositeCatClassifier_catClassifierOfOpposite,
    ``catClassifierOfOpposite_oppositeCatClassifier,
    ``preservesSmallColimits_iff_preservesSmallLimits_opposite,
    ``preservesSmallColimits_uliftDomain_iff,
    ``preservesSmallColimits_arrowClassCatClassifier_iff_isLocal,
    ``preservesSmallColimits_ambientCatClassifier_iff_isLocal,
    ``preservesSmallLimits_oppositeCatClassifier_iff_isLocal,
    ``preservesSmallColimits_arrowClassRightClassifier_iff_isLocal,
    ``arrowClassLocality_tfae_of_classifiers,
    ``arrowClassLocality_tfae,
    ``arrowClassLocality_limit_tfae,
    ``arrowClassLocality_ambient_tfae,
    ``arrowClassLocality_tfae_of_isPresentable]
