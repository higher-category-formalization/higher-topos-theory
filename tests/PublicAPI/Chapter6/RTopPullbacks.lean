module

import HigherToposTheory

-- RTopPullbacks (HTT Proposition 6.3.4.6)
example : List Lean.Name := [
  -- CoherentNerve
  ``HigherToposTheory.RTopPullbacks.isGeometricMorphism_id,
  ``HigherToposTheory.RTopPullbacks.isGeometricMorphism_comp,
  ``HigherToposTheory.RTopPullbacks.isGeometricMorphism_iff_of_areHomotopic,
  ``HigherToposTheory.RTopPullbacks.isGeometricMorphism_of_geometricMorphism,
  ``HigherToposTheory.RTopPullbacks.rTopSubcategory,
  ``HigherToposTheory.RTopPullbacks.rTopSimplicial,
  ``HigherToposTheory.RTopPullbacks.rTopNerveIso,
  ``HigherToposTheory.RTopPullbacks.kanComplex_rTopSimplicial_hom,
  ``HigherToposTheory.RTopPullbacks.RTopStrict,
  ``HigherToposTheory.RTopPullbacks.RTopStrict.of,
  -- LocalizationReduction
  ``HigherToposTheory.RTopPullbacks.exists_isPullbackSquare_of_monomorphism_target,
  ``HigherToposTheory.RTopPullbacks.admitsPullbacks_of_forall_exists_isPullbackSquare,
  ``HigherToposTheory.RTopPullbacks.isMonomorphism_rTopSide_of_isFullyFaithful,
  ``HigherToposTheory.RTopPullbacks.exists_isPullbackSquare_rTop_of_target_localization,
  ``HigherToposTheory.RTopPullbacks.exists_isPullbackSquare_rTop_of_source_localization_one,
  ``HigherToposTheory.RTopPullbacks.exists_isPullbackSquare_rTop_of_source_localizations,
  -- PresheafFunctor
  ``HigherToposTheory.RTopPullbacks.catInfinityRex,
  ``HigherToposTheory.RTopPullbacks.catInfinityRexSimplicial,
  ``HigherToposTheory.RTopPullbacks.covPresheaves,
  ``HigherToposTheory.RTopPullbacks.covPresheafRestriction,
  ``HigherToposTheory.RTopPullbacks.covPresheafRestrictionGeometricMorphism,
  ``HigherToposTheory.RTopPullbacks.covPresheafEnrichedFunctor,
  ``HigherToposTheory.RTopPullbacks.covPresheafNerveFunctor,
  ``HigherToposTheory.RTopPullbacks.corepTopos,
  ``HigherToposTheory.RTopPullbacks.expSwap,
  -- SmallRexClosure
  ``HigherToposTheory.RTopPullbacks.ClosedSmallRexSubcat,
  ``HigherToposTheory.RTopPullbacks.exists_closedSmallRexSubcat_superset,
  -- PresheafPullback
  ``HigherToposTheory.RTopPullbacks.rexOpSimplicial,
  ``HigherToposTheory.RTopPullbacks.rexCoreEnrichedFunctor,
  ``HigherToposTheory.RTopPullbacks.areHomotopic_covPresheaf_representable,
  ``HigherToposTheory.RTopPullbacks.isPullbackSquare_covPresheafNerveFunctor,
  ``HigherToposTheory.RTopPullbacks.exists_isPullbackSquare_covPresheafRestriction,
  -- RTopPullbacks (HTT Proposition 6.3.4.6)
  ``HigherToposTheory.RTopPullbacks.exists_finiteLimit_presheafGeometricMorphism,
  ``HigherToposTheory.RTopPullbacks.CatInfinityLexAdmitsSmallColimitsHypothesis,
  ``HigherToposTheory.RTopPullbacks.GeometricPresheafFactorizationHypothesis,
  ``HigherToposTheory.RTopPullbacks.exists_isPullbackSquare_rTop,
  ``HigherToposTheory.RTopPullbacks.admitsPullbacks_rTop]
