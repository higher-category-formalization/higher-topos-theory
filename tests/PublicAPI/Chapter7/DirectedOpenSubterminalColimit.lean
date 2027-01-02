module

import HigherToposTheory

-- DirectedOpenSubterminalColimit (shared by GeometricCompactGlobalSections and
-- GeometricProperConverse, Hub #6242)
example : List Lean.Name :=
  [``HigherToposTheory.DirectedOpenSubterminalColimit.nonempty_iso_openSubterminal_of_forall_nonempty_iff,
   ``HigherToposTheory.DirectedOpenSubterminalColimit.nonempty_edge_of_nonempty_iso,
   ``HigherToposTheory.DirectedOpenSubterminalColimit.nonempty_edge_trans,
   ``HigherToposTheory.DirectedOpenSubterminalColimit.openSubterminalDiagram,
   ``HigherToposTheory.DirectedOpenSubterminalColimit.isTruncatedObject_openSubterminalDiagram,
   ``HigherToposTheory.DirectedOpenSubterminalColimit.nonempty_sheafSections_openSubterminalDiagram_iff,
   ``HigherToposTheory.DirectedOpenSubterminalColimit.nonempty_iso_openSubterminalDiagram,
   ``HigherToposTheory.DirectedOpenSubterminalColimit.openSubterminalDiagram_comp_sheafEvaluation,
   ``HigherToposTheory.DirectedOpenSubterminalColimit.small_nerve_ulift,
   ``HigherToposTheory.DirectedOpenSubterminalColimit.isKappaFiltered_nerve_ulift,
   ``HigherToposTheory.DirectedOpenSubterminalColimit.nonempty_iso_colimitConeApex_openSubterminalDiagram,
   ``HigherToposTheory.DirectedOpenSubterminalColimit.exists_isColimitDiagram_openSubterminal_iSup]
