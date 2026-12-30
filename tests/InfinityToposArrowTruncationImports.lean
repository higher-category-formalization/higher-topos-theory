module

import HigherToposTheory.Chapter6.InvertedArrowsSmallGeneration
import HigherToposTheory.Chapter7.InfinityToposArrowTruncation

/-!
Import checks for `HigherToposTheory.Chapter7.InfinityToposArrowTruncation` and for the criterion of
small generation for families of functors on arrows.
-/

open HigherToposTheory

example : List Lean.Name := [
  ``FunctorFilteredColimits.LeftExactColimit.colimitConeApex_mem_truncatedEdges,
  ``IsInfinityTopos.colimitConeApex_mem_truncatedEdges,
  ``IsInfinityTopos.exists_truncatedArrowReflector,
  ``isSmallGeneratedStronglySaturated_of_mem_iff_forall_isEquivalenceEdge,
  ``isSmallGeneratedStronglySaturated_of_mem_iff_isEquivalenceEdge_comp]
