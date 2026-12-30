module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Independence of `F₀` from the Grothendieck topology (HTT Remark 6.2.2.15)
example : List Lean.Name := [
  ``homotopyTopology_mono,
  ``covCatInclusion,
  ``covInclusion,
  ``covInclusion_covForget,
  ``covInclusion_snd,
  ``chosenCover_covInclusion,
  ``arrowPullbackInclusion,
  ``arrowPullbackInclusion_fst,
  ``arrowPullbackInclusion_snd,
  ``arrowInCover_arrowPullbackInclusion_iff,
  ``plusSiteInclusion,
  ``plusSiteInclusion_ι,
  ``plusSiteInclusion_projection,
  ``plusSiteInclusion_source,
  ``isPullback_plusSiteInclusion,
  ``sievePullbackSection_covInclusion,
  ``isIsomorphic_restrict_projectionRightExtension,
  ``isIsomorphic_sieveLimitPresheaf_of_le,
  ``isIsomorphic_sieveLimitPresheaf_sieveLimitPresheafOfSieve
]
