module

import HigherToposTheory.Chapter4.FatJoinFibres

/-!
Narrow-import witnesses for the homotopy pushouts defining the fat join, invariance with the
printed hypotheses, the fibres of the fat join over `Δ¹` and the uniqueness of its comparison
with the join (HTT Definition 4.2.1.1, the remark after it and the paragraph on p. 240).

The module alone exposes these results, and instance search finds that both inclusions into the
fat join are monomorphisms. This file is itself a module, so it sees only what the module
exports.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

universe u

namespace FatJoinFibresImportTests

-- Both inclusions into the fat join are monomorphisms.
example (X Y : SSet.{u}) : Mono (fatJoinInl X Y) ∧ Mono (fatJoinInr X Y) :=
  ⟨inferInstance, inferInstance⟩

end FatJoinFibresImportTests

/-! Resolve the names to check that the module exports them. -/
example : List Lean.Name := [
  ``HigherToposTheory.categoricalEquivalences_pushout_map_fatJoinLower,
  ``HigherToposTheory.categoricalEquivalences_pushout_map_fatJoin,
  ``HigherToposTheory.categoricalEquivalences_pushout_map_fatJoinLower_of_factorization,
  ``HigherToposTheory.categoricalEquivalences_pushout_map_fatJoin_of_factorization,
  ``HigherToposTheory.isCategoricalEquivalence_fatJoin_map_of_isCategoricalEquivalence,
  ``HigherToposTheory.mono_fatJoinInl,
  ``HigherToposTheory.mono_fatJoinInr,
  ``HigherToposTheory.isPullback_fatJoinInl_projection,
  ``HigherToposTheory.isPullback_fatJoinInr_projection,
  ``HigherToposTheory.eq_fatJoinComparison,
  ``HigherToposTheory.eq_fatJoinComparison_of_inl_inr]
