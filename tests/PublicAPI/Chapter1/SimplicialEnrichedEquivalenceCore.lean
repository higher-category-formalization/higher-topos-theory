module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Simplicial-enriched equivalence core
example : List Lean.Name := [
  ``SimplicialEnrichedEquivalenceCore.Core,
  ``SimplicialEnrichedEquivalenceCore.selected,
  ``SimplicialEnrichedEquivalenceCore.inclusion,
  ``SimplicialEnrichedEquivalenceCore.inclusion_map_fibration,
  ``SimplicialEnrichedEquivalenceCore.hom_kanComplex,
  ``SimplicialEnrichedEquivalenceCore.componentHomIsoEquiv,
  ``SimplicialEnrichedEquivalenceCore.componentHomIsoEquiv_val,
  ``SimplicialEnrichedEquivalenceCore.componentGroupoid,
  ``SimplicialEnrichedEquivalenceCore.lift,
  ``SimplicialEnrichedEquivalenceCore.factors_iff,
  ``SimplicialEnrichedEquivalenceCore.inclusion_comp_injective,
  ``SimplicialEnrichedEquivalenceCore.liftEquiv,
  ``SimplicialEnrichedEquivalenceCore.coreMap,
  ``SimplicialEnrichedEquivalenceCore.coreMap_comp,
  ``SimplicialEnrichedEquivalenceCore.edge_mem_equivalenceCore_iff_isIso,
  ``SimplicialEnrichedEquivalenceCore.isIso_homMk_of_mem_equivalenceCore,
  ``SimplicialEnrichedEquivalenceCore.nerveToEquivalenceCore,
  ``SimplicialEnrichedEquivalenceCore.isIso_nerveToEquivalenceCore,
  ``SimplicialEnrichedEquivalenceCore.nerveIsoEquivalenceCore,
  ``SimplicialEnrichedEquivalenceCore.nerveIsoEquivalenceCore_hom_ι]

-- The core is available through the root with its enrichment and component groupoid.
example (C : Type) [EnrichedCategory SSet.{0} C] :
    IsGroupoid (LeanFormalizations.Quasicategories.SimplicialComponents.ComponentCategory.{0}
      (SimplicialEnrichedEquivalenceCore.Core C)) := inferInstance
