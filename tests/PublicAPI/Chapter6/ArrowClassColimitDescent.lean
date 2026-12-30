module

import HigherToposTheory

-- ArrowClassColimitDescent (used for HTT Lemma 6.1.3.5)
example : List Lean.Name :=
  [``HigherToposTheory.ArrowClassColimitDescent.Descends,
    ``HigherToposTheory.ArrowClassColimitDescent.transformationsOvercategoryIso,
    ``HigherToposTheory.ArrowClassColimitDescent.overcategoryToTransformations,
    ``HigherToposTheory.ArrowClassColimitDescent.cartesianRestriction_ι,
    ``HigherToposTheory.ArrowClassColimitDescent.colimitSourceRestriction_ι,
    ``HigherToposTheory.ArrowClassColimitDescent.trivialKanFibrations_colimitSourceRestriction,
    ``HigherToposTheory.ArrowClassColimitDescent.descends_iff_subcomplex_eq,
    ``HigherToposTheory.ArrowClassColimitDescent.cartesianSectionsIso_restriction,
    ``HigherToposTheory.ArrowClassColimitDescent.pullbackSectionsCoreIso_restriction,
    ``HigherToposTheory.ArrowClassColimitDescent.isColimitDiagram_rightClassifier_iff_descends,
    ``HigherToposTheory.ArrowClassColimitDescent.categoricalClassifierPullback_coneIso,
    ``HigherToposTheory.ArrowClassColimitDescent.tfae_of_cartesianClassifierSectionCriterion]
