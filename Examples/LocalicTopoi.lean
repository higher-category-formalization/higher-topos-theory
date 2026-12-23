module

import HigherToposTheory.Chapter6.LocalicTopoi
import HigherToposTheory.Chapter6.NTopoi
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations

/-!
# Examples for HTT §6.4.5

1. For every `n`, the `n`-topos `𝒫_{≤n-1}(C)` of truncated presheaves on a small ∞-category `C`
   satisfies Proposition 6.4.5.7 with `m = n`.
2. Restriction to `k`-truncated objects sends the identity geometric morphism of an ∞-topos `Y` to
   the identity geometric morphism of `τ≤k Y`, for every `k`.
-/

open CategoryTheory Limits HigherToposTheory Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheoryExamples.LocalicTopoi

noncomputable section

/-- Proposition 6.4.5.7 for `m = n`, for the `n`-topoi of truncated presheaves. -/
theorem hasLocalicEnvelope_truncatedPresheaves (C : SSet.{u}) [C.Quasicategory] (n : ℕ) :
    let hY := isNTopos_truncatedPresheaves.{u, v} C n
    let : (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet.Quasicategory :=
      hY.quasicategory
    HasLocalicEnvelope.{u, v} n n
      (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet :=
  (isNTopos_truncatedPresheaves.{u, v} C n).hasLocalicEnvelope_self

/-- Restriction of the identity geometric morphism of an ∞-topos to `k`-truncated objects. -/
theorem truncationRestriction_id {Y : SSet.{max (u + 1) v}} (hY : IsInfinityTopos.{u, v} Y)
    (k : ℤ) :
    let : Y.Quasicategory := hY.quasicategory
    let : (truncatedObjects k Y).toSSet.Quasicategory := fullSubcategory_quasicategory _
    (truncationRestriction hY.admitsFiniteColimits_op hY.admitsFiniteColimits_op k).app (op ⦋0⦌)
        (geometricVertex (𝟙 Y)
          (isGeometricPushforward_of_categoricalEquivalences (categoricalEquivalences.of_isIso _))) =
      geometricVertex (𝟙 (truncatedObjects k Y).toSSet)
        (isGeometricPushforward_of_categoricalEquivalences (categoricalEquivalences.of_isIso _)) := by
  intro _ _
  rw [truncationRestriction_vertex]
  congr 1
  apply (cancel_mono (truncatedObjects k Y).ι).1
  simp

end

end HigherToposTheoryExamples.LocalicTopoi
