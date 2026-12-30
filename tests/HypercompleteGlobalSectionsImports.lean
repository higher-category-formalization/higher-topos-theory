module

import HigherToposTheory.Chapter1.SubquotientChains
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.HypercompleteGlobalSections
import HigherToposTheory.Chapter7.LocalizedColimitCones
import HigherToposTheory.Chapter7.SmallestNeighborhoodsHypercomplete
import HigherToposTheory.Chapter7.StrictSheafDiagrams

open HigherToposTheory

example : List Lean.Name := [
  ``SequenceChains.chainDiagram,
  ``SequenceChains.IsChainFamily.of_inter,
  ``SequenceChains.kanComplex_chainDiagram,
  ``SequenceChains.fibration_chainDiagram_map,
  ``SequenceChains.isPullback_chainDiagram,
  ``SequenceChains.nonempty_isColimit_chainDiagram,
  ``mem_hypercompletion_of_iso,
  ``mem_hypercompletion_of_isFinal,
  ``IsNConnective.isLocalizationMorphism_hypercompletion,
  ``GeometricMorphism.mem_hypercompletion_pushforward,
  ``exists_inverseImage_sheavesOfSpace,
  ``exists_leftAdjoint_sheafEvaluation_top,
  ``geometricMorphismOfContinuousMap,
  ``mem_hypercompletion_sheafDirectImage,
  ``hypercompletion_eq_top_of_smallest_nhds,
  ``exists_isColimitDiagram_fullSubcategory_of_isLocalizationMorphism,
  ``exists_sheavesOfSpace_diagram_of_strict,
  ``exists_isColimitDiagram_sheavesOfSpace_of_strict,
  ``exists_isColimitDiagram_hypercompletion_sequences,
  ``not_isSmallKappaContinuous_hypercompletion_sequences,
  ``exists_not_isColimitDiagram_compactTestCone_hypercompletion_sequences,
  ``not_isCompactObject_hypercompletion_sequences]
