module

import HigherToposTheory

open HigherToposTheory.EnrichedModel HigherToposTheory.SquareZeroCofibrancy

-- HTT Lemma A.3.2.20 for excellent model categories, and the counterexample to the printed form
example : List Lean.Name := [
  ``SatisfiesAxiomsOneToFour,
  ``IsExcellentModelCategory.satisfiesAxiomsOneToFour,
  ``SatisfiesAxiomsOneToFour.weakEquivalences_isMonoidal,
  ``SatisfiesAxiomsOneToFour.preservesColimit_empty_tensorLeft,
  ``SatisfiesAxiomsOneToFour.preservesColimit_empty_tensorRight,
  ``isExcellentModelCategory_of_monoidal_isQuillenAdjunction,
  ``isExcellentModelCategory_iff_allCofibrant_of_monoidal_isQuillenAdjunction,
  ``invertibilityHypothesis_of_weakEquivalences_eq_top,
  ``satisfiesAxiomsOneToFour_type,
  ``type_allCofibrant,
  ``type_weakEquivalences_isMonoidal,
  ``invertibilityHypothesis_type,
  ``isExcellentModelCategory_type,
  ``satisfiesAxiomsOneToFour_counterexample,
  ``counterexample_weakEquivalences_isMonoidal,
  ``invertibilityHypothesis_counterexample,
  ``copowerUnit,
  ``copowerUnitAdjunction,
  ``copowerUnitMonoidal,
  ``copowerUnitAdjunction_isQuillenAdjunction,
  ``not_isExcellentModelCategory_of_monoidal_isQuillenAdjunction]
