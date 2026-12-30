module

import HigherToposTheory

-- ArrowClassCategoricalSectionLimit (used for HTT Lemma 6.1.3.5)
example : List Lean.Name :=
  [``HigherToposTheory.ArrowClassColimitDescent.liftedMarkedArrowClassOnCone,
    ``HigherToposTheory.ArrowClassColimitDescent.arrowClassSectionLiftComparison,
    ``HigherToposTheory.ArrowClassColimitDescent.cartesianClassifierSectionCriterion_of_provider,
    ``HigherToposTheory.ArrowClassColimitDescent.tfae_of_original_classifier_comparisons]
