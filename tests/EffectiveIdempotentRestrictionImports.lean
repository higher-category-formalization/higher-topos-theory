module

import HigherToposTheory.Chapter4.EffectiveIdempotentRestriction

/-! Narrow public import for HTT Corollary 4.4.5.16. -/

open HigherToposTheory

example : List Lean.Name :=
  [ ``Idempotent.IsEffective,
    ``IsIdempotentComplete,
    ``effectiveIdempotentCategory,
    ``mem_effectiveIdempotentCategory_vertex,
    ``strongRetractionToEffectiveIdempotent,
    ``strongRetractionToEffectiveIdempotent_ι,
    ``trivialKanFibrations_strongRetractionToEffectiveIdempotent,
    ``trivialKanFibrations_strongRetractionRestrictions]
