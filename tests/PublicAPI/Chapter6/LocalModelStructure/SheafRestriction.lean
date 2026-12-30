module

import HigherToposTheory

/-!
Root exposure check for `HigherToposTheory.Chapter6.LocalModelStructure.SheafRestriction`.
-/

example : List Lean.Name := [
  ``HigherToposTheory.LocalModelStructure.weakEquivalence_of_homotopyEquiv,
  ``HigherToposTheory.LocalModelStructure.localEquivalence_of_forall_fibrant_mapping,
  ``HigherToposTheory.LocalModelStructure.mem_localEquivalenceEdges_iff_mem_arrowsInvertedBy,
  ``HigherToposTheory.LocalModelStructure.isLocal_of_isLocal_over_sheavesOnSite,
  ``HigherToposTheory.LocalModelStructure.exists_categoricalEquivalence_hypercompletion_localModel_injective_of_hconn]
