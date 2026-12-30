module

import HigherToposTheory

-- The root publicly exports both the internal colimit and its finite-probe universal property.
example : List Lean.Name := [
  ``HigherToposTheory.FiniteInvariantStages.hull,
  ``HigherToposTheory.FiniteInvariantStages.subset_hull,
  ``HigherToposTheory.FiniteInvariantStages.continuous_restriction,
  ``HigherToposTheory.FiniteInvariantStages.isColimit_stages,
  ``HigherToposTheory.FiniteInvariantStages.isColimit_continuous,
  ``HigherToposTheory.FiniteInvariantStages.finite_map_factors,
  ``HigherToposTheory.FiniteInvariantStages.finite_of_preserves_own_presentation,
  ``HigherToposTheory.FiniteInvariantStages.extractedCocone,
  ``HigherToposTheory.FiniteInvariantStages.probe_recover,
  ``HigherToposTheory.FiniteInvariantStages.fullyFaithful_probes]
