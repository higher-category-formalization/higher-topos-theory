module

import HigherToposTheory

open HigherToposTheory.ProjectiveYoneda

example : List Lean.Name :=
  [``largerNerveMap,
    ``weightedLiftIso,
    ``liftedWeightedAdjunction,
    ``ambientWeightedTransition,
    ``ambientWeightedSourceLocalization,
    ``ambientWeightedTargetLocalization,
    ``nonempty_ambientWeightedLeftDerivedIso,
    ``ambientPresentationAdjunct_isCategoricalEquivalence,
    ``ambientPresentationAdjunct_geometric_iff,
    ``ambientProjectiveYoneda_comp_strictification,
    ``ambientProjectiveStrictification_categoricalEquivalences,
    ``ambientWeightedTargetEquivalence,
    ``nonempty_ambientWeightedDerivedComparison,
    ``nonempty_ambientWeightedDerivedComparison_of_generators,
    ``liftedWeightedCoefficientDiagram,
    ``liftedWeightedYoneda_areHomotopic,
    ``ambientWeightedCoefficientDiagram,
    ``ambientWeightedYoneda_areHomotopic,
    ``nonempty_ambientWeightedDerivedComparison_of_coefficients,
    ``exists_ambientCommonWeightedLocalization,
    ``forgetEnrichmentLocalizationEquivalence,
    ``weightedLeftDerivedForgetIso,
    ``originalWeightedTargetEquivalence,
    ``nonempty_originalWeightedDerivedComparison]
