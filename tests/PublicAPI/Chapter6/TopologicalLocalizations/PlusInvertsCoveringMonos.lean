module

import HigherToposTheory

/-!
Root exposure check for `HigherToposTheory.Chapter6.TopologicalLocalizations.PlusInvertsCoveringMonos`
(the plus construction inverts covering monomorphisms, used in HTT Proposition 6.2.2.7).
-/

open HigherToposTheory.CoveringSievePlus

example : List Lean.Name := [
  ``fiberEdge,
  ``fiberEdge_map_covForget,
  ``exists_eq_coverVertex,
  ``exists_plusSiteVertex,
  ``exists_plusSiteEdge',
  ``plusPointYoneda,
  ``yonedaClass_plusPointYoneda,
  ``yonedaEdge_comp_plusPointYoneda,
  ``plusPointYoneda_comp_map,
  ``sieveMonoEdge,
  ``exists_comp_of_yonedaClass,
  ``plusArrowHom,
  ``arrow_mk_plusArrowHom_id,
  ``exists_plusVertex_over,
  ``refinedSieve,
  ``refinedSieve_mem,
  ``exists_refinement,
  ``exists_lift_kanRestriction,
  ``isIso_plus_map_of_lift,
  ``plusInvertsCoveringMonos]
