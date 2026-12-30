module

import HigherToposTheory

/-!
Root exposure check for `HigherToposTheory.Chapter6.HypercompleteModelPresentation`
(abstract argument of HTT Proposition 6.5.2.14).
-/

example : List Lean.Name := [
  ``HigherToposTheory.HypercompletePresentation.isEquivalenceEdge_representedEdge_comp_iff,
  ``HigherToposTheory.HypercompletePresentation.isEquivalenceEdge_representedEdge_iff_of_commSq,
  ``HigherToposTheory.HypercompletePresentation.isEquivalenceEdge_representedEdge_iff_of_iso,
  ``HigherToposTheory.HypercompletePresentation.vertexEdge,
  ``HigherToposTheory.HypercompletePresentation.arrowOf,
  ``HigherToposTheory.HypercompletePresentation.isEquivalenceEdge_representedEdge_iff_of_arrowIso,
  ``HigherToposTheory.HypercompletePresentation.mem_infinityConnectiveEdges_iff_of_arrowIso,
  ``HigherToposTheory.HypercompletePresentation.isLocal_iff,
  ``HigherToposTheory.HypercompletePresentation.isLocal_empty,
  ``HigherToposTheory.HypercompletePresentation.isLocal_of_iso,
  ``HigherToposTheory.HypercompletePresentation.localObjects,
  ``HigherToposTheory.HypercompletePresentation.localSubcategory,
  ``HigherToposTheory.HypercompletePresentation.isLocal_iff_mem_hypercompletion,
  ``HigherToposTheory.HypercompletePresentation.exists_categoricalEquivalence_hypercompletion]
