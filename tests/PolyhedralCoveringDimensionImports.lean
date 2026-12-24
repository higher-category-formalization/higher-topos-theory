module

import HigherToposTheory.Chapter7.PolyhedralCoveringDimension

namespace HigherToposTheory.Tests.PolyhedralCoveringDimensionImports

example : List Lean.Name :=
  [ ``HigherToposTheory.hasCoveringDimLE_of_isCompact_fin_real
  , ``HigherToposTheory.hasCoveringDimLE_Icc_fin_real
  , ``HigherToposTheory.hasCoveringDimLE_of_pairwise_disjoint_open_cover
  , ``HigherToposTheory.hasCoveringDimLE_fin_real
  , ``HigherToposTheory.coveringDim_fin_real_le
  , ``HigherToposTheory.hasCoveringDimLE_of_isClosed_fin_real
  , ``HigherToposTheory.stdSimplexFace
  , ``HigherToposTheory.stdSimplexComplex
  , ``HigherToposTheory.stdSimplexComplex_eq_biUnion
  , ``HigherToposTheory.isClosed_stdSimplexFace
  , ``HigherToposTheory.isClosed_stdSimplexComplex
  , ``HigherToposTheory.isCompact_univ_stdSimplex_fin
  , ``HigherToposTheory.isCompact_stdSimplexFace
  , ``HigherToposTheory.isCompact_stdSimplexComplex
  , ``HigherToposTheory.compactSpace_stdSimplexComplex
  , ``HigherToposTheory.t2Space_stdSimplexComplex
  , ``HigherToposTheory.hasCoveringDimLE_stdSimplexFace
  , ``HigherToposTheory.hasCoveringDimLE_stdSimplexComplex
  , ``HigherToposTheory.coveringDim_stdSimplexComplex_le
  , ``HigherToposTheory.hasCoveringDimLE_of_homeomorph_stdSimplexComplex
  , ``HigherToposTheory.hasCoveringDimLE_of_isCofilteredLimit_polyhedral
  ]

end HigherToposTheory.Tests.PolyhedralCoveringDimensionImports
