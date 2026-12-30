module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- ColimitCompletion (HTT Lemma 6.3.4.2)
example : List Lean.Name :=
  [``HigherToposTheory.SmallColimitCompletionStatement,
    ``HigherToposTheory.ColimitCompletion.smallColimitCompletionStatement,
    ``HigherToposTheory.ColimitCompletion.colimitCompletion_completionFunctor,
    ``HigherToposTheory.ColimitCompletion.completionFunctor,
    ``HigherToposTheory.ColimitCompletion.smallModel,
    ``HigherToposTheory.ColimitCompletion.isKappaClosed_smallModel,
    ``HigherToposTheory.ColimitCompletion.isColimitDiagram_completionFunctor,
    ``HigherToposTheory.ColimitCompletion.mem_essImage_colimitRestriction_completionFunctor_iff,
    ``HigherToposTheory.ColimitCompletion.isFullyFaithful_colimitRestriction,
    ``HigherToposTheory.ColimitCompletion.isFullyFaithful_colimitRestriction_of_admitsSmallColimits,
    ``HigherToposTheory.ColimitCompletion.exists_isCategoricalEquivalence_ind,
    ``HigherToposTheory.ColimitCompletion.preservesSmallColimits_of_generators,
    ``HigherToposTheory.ColimitCompletion.AmbientInd.categoricalEquivalences_continuousRestriction,
    ``HigherToposTheory.ColimitCompletion.AmbientInd.isKappaCompactObject_uliftFunctor]

example : SmallColimitCompletionStatement.{0, 0} :=
  ColimitCompletion.smallColimitCompletionStatement
