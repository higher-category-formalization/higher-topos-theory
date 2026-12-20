module

import HigherToposTheory.Chapter4.CoequalizerCoproductColimits

/-! Public declarations available from the dedicated Chapter 4 module. -/

open HigherToposTheory HigherToposTheory.CoequalizerCoproductColimits

example : List Lean.Name :=
  [ ``coequalizerShape
  , ``AdmitsCoequalizers
  , ``sourceInclusion
  , ``disjoint_sources
  , ``hornQuotientIso
  , ``ι_quotientπ_hornQuotientIso
  , ``join_ι_quotientπ_hornQuotientIso
  , ``exists_pushoutConeComparison
  , ``admitsPushouts_of_admitsCoequalizers
  , ``hasCardinalLT_coequalizerShape
  , ``isKappaClosed_iff_admitsCoequalizers_and_admitsKappaSmallCoproducts
  ]
