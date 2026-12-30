module

import HigherToposTheory

/-!
Root exposure check for `HigherToposTheory.Chapter6.LocalModelStructure.ConnectivityComparison`.
-/

example : List Lean.Name := [
  ``HigherToposTheory.LocalModelStructure.strictBifibrantFunctor,
  ``HigherToposTheory.LocalModelStructure.strictBifibrantOrdinaryNerve,
  ``HigherToposTheory.LocalModelStructure.strictBifibrantNerve,
  ``HigherToposTheory.LocalModelStructure.strictBifibrantNerve_restrict,
  ``HigherToposTheory.LocalModelStructure.strictBifibrantVertex,
  ``HigherToposTheory.LocalModelStructure.strictBifibrantNerve_vertex,
  ``HigherToposTheory.LocalModelStructure.arrPresheafFunctor,
  ``HigherToposTheory.LocalModelStructure.arrPresheafFunctor_bifibrant,
  ``HigherToposTheory.LocalModelStructure.uliftFin2NerveLift,
  ``HigherToposTheory.LocalModelStructure.strictBifibrantArrow,
  ``HigherToposTheory.LocalModelStructure.strictBifibrantArrow_source,
  ``HigherToposTheory.LocalModelStructure.strictBifibrantArrow_target,
  ``HigherToposTheory.LocalModelStructure.edgePresheafMap_strictBifibrantArrow,
  ``HigherToposTheory.LocalModelStructure.strictBifibrantArrow_edgePresheafMap,
  ``HigherToposTheory.LocalModelStructure.strictBifibrantEdge,
  ``HigherToposTheory.LocalModelStructure.homMk_strictBifibrantEdge_comp,
  ``HigherToposTheory.LocalModelStructure.isEquivalenceEdge_strictBifibrantArrow_comp_theta,
  ``HigherToposTheory.LocalModelStructure.strictBifibrantNerve_comp_theta_evalAtVertex,
  ``HigherToposTheory.LocalModelStructure.exists_sheafEdge_fibrantDiagonal,
  ``HigherToposTheory.LocalModelStructure.mem_localEquivalenceEdges_iff_mem_infinityConnectiveEdges,
  ``HigherToposTheory.LocalModelStructure.hypercompletion_eq_top_of_categoricalEquivalences,
  ``HigherToposTheory.LocalModelStructure.exists_categoricalEquivalence_hypercompletion_localModel_unconditional,
  ``HigherToposTheory.LocalModelStructure.bifibrantNerve_localModel_quasicategory,
  ``HigherToposTheory.LocalModelStructure.exists_categoricalEquivalence_hypercompletion_localModel_of_site,
  ``HigherToposTheory.LocalModelStructure.isInfinityTopos_bifibrantNerve_localModel,
  ``HigherToposTheory.LocalModelStructure.hypercompletion_bifibrantNerve_localModel_eq_top,
  ``HigherToposTheory.LocalModelStructure.exists_localModelStructure_hypercompletion]
