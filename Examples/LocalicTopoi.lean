module

import HigherToposTheory.Chapter6.LocalicTopoi
import HigherToposTheory.Chapter6.NTopoi
import HigherToposTheory.Chapter6.ProductInfinityTopos
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations

/-!
# Examples for HTT §6.4.5

1. For every `n`, the `n`-topos `𝒫_{≤n-1}(C)` of truncated presheaves on a small ∞-category `C`
   satisfies Proposition 6.4.5.7 with `m = n`.
2. Restriction to `k`-truncated objects sends the identity geometric morphism of an ∞-topos `Y` to
   the identity geometric morphism of `τ≤k Y`, for every `k`.
3. A non-identity geometric morphism: for a small family of ∞-topoi `Xⱼ` with final objects `tⱼ`,
   the pushforward `Xᵢ ⟶ ∏ Xⱼ` of HTT Proposition 6.3.2.1 (an object goes to the family with it in
   place `i` and `tⱼ` elsewhere) is a vertex of `Fun_*(Xᵢ, ∏ Xⱼ)`. Restriction to `k`-truncated
   objects sends it to the functor `τ≤k Xᵢ ⟶ τ≤k (∏ Xⱼ)` that acts the same way on objects.
-/

open CategoryTheory Limits HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u v

namespace HigherToposTheoryExamples.LocalicTopoi

noncomputable section

/-- Proposition 6.4.5.7 for `m = n`, for the `n`-topoi of truncated presheaves. -/
theorem hasLocalicEnvelope_truncatedPresheaves (C : SSet.{u}) [C.Quasicategory] (n : ℕ) :
    let hY := isNTopos_truncatedPresheaves.{u, v} C n
    let : (truncatedObjects ((n : ℤ) - 1)
        (PresheafAmbient.presheaves.{u, v} C)).toSSet.Quasicategory := hY.quasicategory
    HasLocalicEnvelope.{u, v} n n
      (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet :=
  (isNTopos_truncatedPresheaves.{u, v} C n).hasLocalicEnvelope_self

/-- Restriction of the identity geometric morphism of an ∞-topos to `k`-truncated objects. -/
theorem truncationRestriction_id {Y : SSet.{max (u + 1) v}} (hY : IsInfinityTopos.{u, v} Y)
    (k : ℤ) :
    let : Y.Quasicategory := hY.quasicategory
    let : (truncatedObjects k Y).toSSet.Quasicategory := fullSubcategory_quasicategory _
    (truncationRestriction hY.admitsFiniteColimits_op hY.admitsFiniteColimits_op k).app (op ⦋0⦌)
        (geometricVertex (𝟙 Y) (isGeometricPushforward_of_categoricalEquivalences
          (categoricalEquivalences.of_isIso _))) =
      geometricVertex (𝟙 (truncatedObjects k Y).toSSet)
        (isGeometricPushforward_of_categoricalEquivalences
          (categoricalEquivalences.of_isIso _)) := by
  intro _ _
  rw [truncationRestriction_vertex]
  congr 1
  apply (cancel_mono (truncatedObjects k Y).ι).1
  simp

/-- The product projection `Xᵢ ⟶ ∏ Xⱼ` of HTT Proposition 6.3.2.1 is a geometric pushforward. -/
theorem isGeometricPushforward_factorInclusion {ι : Type (u + 1)} [Small.{u} ι]
    {X : ι → SSet.{u + 1}} (hX : ∀ i, IsInfinityTopos.{u, u + 1} (X i))
    {t : ∀ j, X j _⦋0⦌} (ht : ∀ j, IsFinal (X j) (t j)) (i : ι) :
    IsGeometricPushforward (factorInclusion t i) :=
  (isGeometricPushforward_iff_exists_geometricMorphism (hX i) (isInfinityTopos_pi hX) _).2
    ⟨productGeometricMorphism hX ht i, rfl⟩

/-- Restriction to `k`-truncated objects of the product projection `Xᵢ ⟶ ∏ Xⱼ`: the resulting
vertex of `Fun_*(τ≤k Xᵢ, τ≤k (∏ Xⱼ))` is the functor `x ↦ factorInclusion t i x`. -/
theorem truncationRestriction_factorInclusion {ι : Type (u + 1)} [Small.{u} ι]
    {X : ι → SSet.{u + 1}} (hX : ∀ i, IsInfinityTopos.{u, u + 1} (X i))
    {t : ∀ j, X j _⦋0⦌} (ht : ∀ j, IsFinal (X j) (t j)) (i : ι) (k : ℤ) :
    ClosedComplementSubtopos.functorOfVertex
        ((truncationRestriction (hX i).admitsFiniteColimits_op
          (isInfinityTopos_pi hX).admitsFiniteColimits_op k).app (op ⦋0⦌)
          (geometricVertex _ (isGeometricPushforward_factorInclusion hX ht i))).val ≫
        (truncatedObjects k (∏ᶜ X)).ι =
      (truncatedObjects k (X i)).ι ≫ factorInclusion t i := by
  rw [truncationRestriction_vertex, functorOfVertex_geometricVertex, truncatedObjectsMap_ι]

end

end HigherToposTheoryExamples.LocalicTopoi
