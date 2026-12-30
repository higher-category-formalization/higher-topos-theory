module

import HigherToposTheory

open HigherToposTheory.EnrichedModel

-- Transfer of the invertibility hypothesis for supplied enriched models (HTT Lemma A.3.2.20)
example : List Lean.Name := [
  ``weakEquivalence_inversion_of_changeBase_fibrant,
  ``enrichedInvertibility_of_changeBase,
  ``invertibilityHypothesis_of_changeBase]
