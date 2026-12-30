module

import HigherToposTheory

open HigherToposTheory

-- Giraud axioms (i)-(iii) for n-topoi (toward HTT 6.4.4.9)
example : List Lean.Name :=
  [``HigherToposTheory.htt6449_giraud_i_ii_iii,
    ``HigherToposTheory.NToposGiraud.IsExtendedNCategory,
    ``HigherToposTheory.NToposGiraud.mem_truncatedArrows_of,
    ``HigherToposTheory.NToposGiraud.arrowSquare,
    ``HigherToposTheory.NToposGiraud.isPushoutSquare_arrowSquare,
    ``HigherToposTheory.NToposGiraud.arrowVertexEquiv_comp_arrowSquare,
    ``HigherToposTheory.NToposGiraud.hasDisjointCoproducts_of_isCartesianPushoutStableArrowClass,
    ``HigherToposTheory.NToposGiraud.const_mem_truncatedEdges]
