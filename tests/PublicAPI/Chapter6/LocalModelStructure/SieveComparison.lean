module

import HigherToposTheory

/-!
Root exposure check for `HigherToposTheory.Chapter6.LocalModelStructure.SieveComparison`.
-/

example : List Lean.Name := [
  ``HigherToposTheory.LocalModelStructure.nerveObj,
  ``HigherToposTheory.LocalModelStructure.nerveArrowEdge,
  ``HigherToposTheory.LocalModelStructure.bifibrantVertex,
  ``HigherToposTheory.LocalModelStructure.vertexPresheaf_bifibrantVertex,
  ``HigherToposTheory.LocalModelStructure.vertexPresheaf_edgeSource,
  ``HigherToposTheory.LocalModelStructure.vertexPresheaf_edgeTarget,
  ``HigherToposTheory.LocalModelStructure.kanValue_injectivePresheafComparison_obj,
  ``HigherToposTheory.LocalModelStructure.kanValueMap_injectivePresheafComparison_hom,
  ``HigherToposTheory.LocalModelStructure.kanRestriction_injectivePresheafComparison_hom,
  ``HigherToposTheory.LocalModelStructure.isHomotopyTruncated_zero_kanValue_printedYonedaVertex_nerve,
  ``HigherToposTheory.LocalModelStructure.isTruncatedKanMap_neg_one_const_of_injective,
  ``HigherToposTheory.LocalModelStructure.representableVertex,
  ``HigherToposTheory.LocalModelStructure.kanValue_representable_obj,
  ``HigherToposTheory.LocalModelStructure.exists_iso_printedYonedaVertex_representable,
  ``HigherToposTheory.LocalModelStructure.isMonomorphism_sieveEdge_comp_injectivePresheafComparison,
  ``HigherToposTheory.LocalModelStructure.exists_arrowIso_sieveEdge_injectivePresheafComparison,
  ``HigherToposTheory.LocalModelStructure.exists_categoricalEquivalence_hypercompletion_localModel_injective_of_hrestrict_hconn]
