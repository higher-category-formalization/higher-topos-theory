module

import HigherToposTheory

open HigherToposTheory

-- HTT Lemma 7.2.2.25 summand equivalence assembly and parallel-worker boundary interface
example : List Lean.Name := [
  ``BandedGerbeLemma72225.gerbeBandingCastGrp,
  ``BandedGerbeLemma72225.arrowIdentityBandPred,
  ``BandedGerbeLemma72225.arrowIdentityBandPred_postcompCartSquare_iff,
  ``BandedGerbeLemma72225.hasSimplicialHomotopyInverse_arrowMappingBaseToSourceMapping,
  ``BandedGerbeLemma72225.hasSimplicialHomotopyInverse_bandedGerbeMappingSummand,
  ``BandedGerbeLemma72225.exists_bandedGerbeMappingSummandEquivalence_lemma_7_2_2_25,
  ``BandedGerbeLemma72225.exists_simplicialHomotopyEquiv_of_bandedMappingSpaceComparison
]
