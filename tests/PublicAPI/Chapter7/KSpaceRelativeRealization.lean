module

import HigherToposTheory

/-!
Public API check for `HigherToposTheory.Chapter7.KSpaceRelativeRealization` (HTT Remark 7.1.5.4).
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.KSpaceRelativeRealization.uCompactlyGeneratedSpace_of_isQuotientMap,
    ``HigherToposTheory.KSpaceRelativeRealization.uCompactlyGeneratedSpace_sigma,
    ``HigherToposTheory.KSpaceRelativeRealization.uCompactlyGeneratedSpace_prod_stdSimplex,
    ``HigherToposTheory.KSpaceRelativeRealization.uCompactlyGeneratedSpace_overTensor,
    ``HigherToposTheory.KSpaceRelativeRealization.uCompactlyGeneratedSpace_relativeRealization,
    ``HigherToposTheory.KSpaceRelativeRealization.uCompactlyGeneratedSpace_toTop,
    ``HigherToposTheory.KSpaceRelativeRealization.kTensorProdIso,
    ``HigherToposTheory.KSpaceRelativeRealization.kTensorProdHomeo,
    ``HigherToposTheory.KSpaceRelativeRealization.kRelativeRealization,
    ``HigherToposTheory.KSpaceRelativeRealization.kRelativeSingular,
    ``HigherToposTheory.KSpaceRelativeRealization.kRelativeRealizationAdj,
    ``HigherToposTheory.KSpaceRelativeRealization.kRelativeSingularPiIso,
    ``HigherToposTheory.KSpaceRelativeRealization.kBaseChangeRealizationIso,
    ``HigherToposTheory.KSpaceRelativeRealization.kBaseChangeRealizationPullbackIso,
    ``HigherToposTheory.KSpaceRelativeRealization.kPullbackToTopPullback_isIso_relativeSingularPostcomp,
    ``HigherToposTheory.KSpaceRelativeRealization.kBaseChangeRealizationIso_comp_kPullbackToTopPullback_eq,
    ``HigherToposTheory.KSpaceRelativeRealization.isIso_relativeSingularPostcomp_baseChangeComparison_of_compactlyGenerated,
    ``HigherToposTheory.KSpaceRelativeRealization.isWeakEquivalence_baseChangeComparison_of_compactlyGenerated,
    ``HigherToposTheory.KSpaceRelativeRealization.globalSectionsProdRealizationIso,
    ``HigherToposTheory.KSpaceRelativeRealization.ArensFort,
    ``HigherToposTheory.KSpaceRelativeRealization.ArensFort.not_uCompactlyGeneratedSpace,
    ``HigherToposTheory.KSpaceRelativeRealization.exists_paracompact_t2_not_uCompactlyGeneratedSpace ]
