module

import HigherToposTheory

open HigherToposTheory

-- Reflectivity of idempotent-complete ∞-categories (HTT Proposition 5.4.2.16)
example : List Lean.Name := [
  ``idempotentCompleteProperty,
  ``idempotentCompleteProperty_mk,
  ``catInfinityIdempotentComplete,
  ``IsIdempotentComplete.of_categoricalEquivalence,
  ``isIdempotentComplete_iff_of_categoricalEquivalence,
  ``exists_small_idempotentCompletion,
  ``catInfinity_edge_vertex_zero,
  ``catInfinity_edge_vertex_one,
  ``isIso_eHomWhiskerRight_catInfinity_of_pre_categoricalEquivalence,
  ``isLocalizationMorphism_idempotentCompletion,
  ``isReflectiveSubcategory_catInfinityIdempotentComplete,
  ``exists_idempotentCompletionFunctor]
