module

import HigherToposTheory

open HigherToposTheory

-- HTT Theorem 6.4.1.5, (2) ⇒ (4) along an equivalence (Hub #4244)
example : List Lean.Name :=
  [``TruncatedLocalityTransport.arrowCoherentSquare_postcomp,
    ``TruncatedLocalityTransport.isCartesianTransformation_postcomp_iff,
    ``TruncatedLocalityTransport.isLocalMorphismClass_preimage,
    ``TruncatedLocalityTransport.isTruncatedMorphism_map_iff,
    ``TruncatedLocalityTransport.truncatedEdges_eq_preimage,
    ``TruncatedLocalityTransport.isLocalMorphismClass_truncatedEdges_of_categoricalEquivalences,
    ``TruncatedLocalityTransport.isLocalMorphismClass_truncatedEdges_iff,
    ``IsNTopos.isLocalMorphismClass_iff,
    ``htt6415_two_imp_four]
