module

import HigherToposTheory.Chapter5.CompactDiagramInterleaving
import HigherToposTheory.Chapter5.SequentialDiagramComparison

/-! Narrow-import access to HTT Lemma 5.5.4.13 and to the tools on sequential diagrams. -/

example : List Lean.Name := [
  ``HigherToposTheory.exists_small_filtered_subsets_of_iso_colimitConeApex,
  ``HigherToposTheory.areHomotopic_of_natSpine_homMk_eq,
  ``HigherToposTheory.nonempty_iso_colimitConeApex_of_cofinal_natSpine,
  ``HigherToposTheory.isCofinal_nerveMap_of_isDirected,
  ``HigherToposTheory.isCofinal_natSpine_natSequenceFunctor,
  ``HigherToposTheory.exists_sequentialDiagram_of_edges,
  ``HigherToposTheory.exists_interleaving_diagram]
