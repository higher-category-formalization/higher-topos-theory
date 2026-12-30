module

import HigherToposTheory

/-! Public import checks for HTT Remark 5.5.6.25, Proposition 5.5.6.26, and Lemma 7.2.1.11
in presentable ∞-categories and ∞-topoi. -/

open HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.IsPresentableQuasicategory.isReflectiveSubcategory_truncated,
   ``HigherToposTheory.IsPresentableQuasicategory.trivialKanFibrations_postnikovEvalTop,
   ``HigherToposTheory.IsPresentableQuasicategory.isCategoricalEquivalence_postnikovEvalTop,
   ``HigherToposTheory.IsPresentableQuasicategory.exists_postnikovTower_of_vertex,
   ``HigherToposTheory.PostnikovTowers.isLimitTower_of_hasConvergentPostnikovTowers,
   ``HigherToposTheory.IsPresentableQuasicategory.isLimitDiagram_of_hasConvergentPostnikovTowers,
   ``HigherToposTheory.IsPresentableQuasicategory.isLimitTower_of_hasConvergentPostnikovTowers,
   ``HigherToposTheory.PostnikovTowers.small_pretowerIndex,
   ``HigherToposTheory.IsPresentableQuasicategory.exists_isLimitDiagram_pretower,
   ``HigherToposTheory.PostnikovTowers.HasConvergentPostnikovTowers.postnikovCriterion,
   ``HigherToposTheory.PostnikovTowers.hasConvergentPostnikovTowers_iff_postnikovCriterion,
   ``HigherToposTheory.IsPresentableQuasicategory.postnikovCriterion_of_hasConvergentPostnikovTowers,
   ``HigherToposTheory.IsPresentableQuasicategory.hasConvergentPostnikovTowers_of_postnikovCriterion,
   ``HigherToposTheory.IsPresentableQuasicategory.hasConvergentPostnikovTowers_iff_postnikovCriterion,
   ``HigherToposTheory.IsInfinityTopos.postnikovCriterion_of_hasConvergentPostnikovTowers,
   ``HigherToposTheory.IsInfinityTopos.hasConvergentPostnikovTowers_iff_postnikovCriterion]
