module

import HigherToposTheory

-- Induction along cell attachments (proof of HTT Lemma 2.2.3.5)
example : List Lean.Name :=
  [``HigherToposTheory.skeletonOfMono_eq_top_of_hasDimensionLT,
    ``HigherToposTheory.skeletonOfMonoIsoOfHasDimensionLT,
    ``HigherToposTheory.skeletonOfMonoIsoOfHasDimensionLT_hom,
    ``HigherToposTheory.skeletonOfMono_bot_ι,
    ``HigherToposTheory.isInitialSkeletonOfMonoBotZero,
    ``HigherToposTheory.simplicialSet_induction_over_skeletonOfMono,
    ``HigherToposTheory.simplicialSet_induction_over_of_hasDimensionLT,
    ``HigherToposTheory.simplicialSet_induction_skeletonOfMono,
    ``HigherToposTheory.simplicialSet_induction_cellAttachment_of_hasDimensionLT]
