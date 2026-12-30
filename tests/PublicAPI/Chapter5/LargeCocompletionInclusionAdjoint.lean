module

import HigherToposTheory

open HigherToposTheory

-- Free cocompletions of large ∞-categories (HTT Proposition 5.3.6.2 and Corollary 5.3.6.10)
example : List Lean.Name := [
  ``preservesColimitsIndexedBy_universeLift_iff,
  ``carriesToColimits_universeLift_iff,
  ``IsFreeCocompletion.of_universeLift,
  ``IsFreeCocompletion.of_carriesToColimits_iff,
  ``IsColimitGenerated.isEssentiallySmallQuasicategory,
  ``IsFreeCocompletion.exists_universeDescent,
  ``exists_isFreeCocompletion_colimitDiagramsIndexedBy,
  ``exists_isFreeCocompletion_colimitDiagramsIndexedBy_of_small,
  ``CocompletionInclusionAdjoint.exists_isFreeCocompletion_colimitQuasicategory,
  ``CocompletionInclusionAdjoint.exists_leftAdjoint_catInfinityColimitInclusion_of_bounded,
  ``CocompletionInclusionAdjoint.exists_leftAdjoint_catInfinityColimitInclusion_of_small]
