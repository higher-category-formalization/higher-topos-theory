module

import HigherToposTheory

-- RTopPullbacks.PresheafFactorizationAdapter (HTT 6.3.4.5 -> 6.3.4.6 adapter)
example : List Lean.Name := [
  ``HigherToposTheory.RTopPullbacks.presheavesSelfIso,
  ``HigherToposTheory.RTopPullbacks.isInfinityTopos_presheavesSelf,
  ``HigherToposTheory.RTopPullbacks.presheavesSelfIsoGeometricMorphism,
  ``HigherToposTheory.RTopPullbacks.presheavesSelfIsoSymmGeometricMorphism,
  ``HigherToposTheory.RTopPullbacks.presheavesSelfIsoGeometricMorphism_pushforward,
  ``HigherToposTheory.RTopPullbacks.presheavesSelfIsoGeometricMorphism_inverseImage,
  ``HigherToposTheory.RTopPullbacks.presheavesSelfIsoSymmGeometricMorphism_pushforward,
  ``HigherToposTheory.RTopPullbacks.presheavesSelfIsoSymmGeometricMorphism_inverseImage,
  ``HigherToposTheory.RTopPullbacks.exists_isInfinityLimit_of_admitsFiniteColimits_op,
  ``HigherToposTheory.RTopPullbacks.geometricMorphism_of_compactSitePresentation,
  ``HigherToposTheory.RTopPullbacks.geometricMorphism_of_compactSitePresentation_pushforward,
  ``HigherToposTheory.RTopPullbacks.isFullyFaithful_geometricMorphism_of_compactSitePresentation,
  ``HigherToposTheory.RTopPullbacks.restrict_comp_presheavesSelfIso_hom,
  ``HigherToposTheory.RTopPullbacks.presheavesSelfIso_inv_comp_restrict,
  ``HigherToposTheory.RTopPullbacks.geometricPresheafFactorizationHypothesis_of_pr1752,
  ``HigherToposTheory.RTopPullbacks.exists_isPullbackSquare_rTop_of_catInfinityLexAdmitsSmallColimits,
  ``HigherToposTheory.RTopPullbacks.admitsPullbacks_rTop_of_catInfinityLexAdmitsSmallColimits]
