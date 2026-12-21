module

import HigherToposTheory

/-! The universal property of HTT Proposition 6.2.3.4 is available through the Book root. -/

open HigherToposTheory

example : List Lean.Name :=
  [``nonempty_rightMappingSpace_iff_nonempty_edge,
    ``nonempty_rightMappingSpace_apex_of_isColimitDiagram,
    ``CechTruncation.overDiagram,
    ``CechTruncation.simplicialOvercategoryHomEquiv_overDiagram,
    ``CechTruncation.simplicialOvercategoryHomEquiv_base,
    ``CechTruncation.base_augmented,
    ``CechTruncation.const_degreeVertex_zero_comp_forget,
    ``CechTruncation.exists_of_isColimitDiagram,
    ``CechTruncation.isColimitDiagram_overDiagram,
    ``CechTruncation.nonempty_edge_base_apex,
    ``CechTruncation.nonempty_edge_apex_of_forall,
    ``CechTruncation.nonempty_edge_degreeVertex_zero,
    ``CechTruncation.nonempty_edge_apex_iff,
    ``CechTruncation.nonempty_edge_apex_overcategoryVertex_iff]
