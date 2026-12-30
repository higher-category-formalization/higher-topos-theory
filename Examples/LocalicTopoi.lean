module

import HigherToposTheory.Chapter5.AbelianGroupLocalization
import HigherToposTheory.Chapter6.LocalicTopoi
import HigherToposTheory.Chapter6.LocalicLeftRestriction
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter6.LocalicTopologicalLocalizations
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
4. For every `n` and every small ∞-category `C`, the `n`-topos `𝒫_{≤n-1}(C)` is `n`-localic
   (Definition 6.4.5.8).
5. Proposition 6.4.5.9 for `n = 0` (the form used for locales of closed subtopoi), from the
   presheaf characterization and the inverted-arrow part of composing topological localizations.
6. On nerves of abelian groups, an edge is inverted by `M ↦ M ⊗ ℤ[1/p]` followed by the inclusion
   of uniquely `p`-divisible groups exactly when its image under the localization is inverted by
   the inclusion; the localization followed by any localization functor out of uniquely
   `p`-divisible groups is again a localization functor.
7. The two-out-of-three argument of the proof of Lemma 6.4.5.5, applied to the inclusion of the full
   subcategory on all objects of an ∞-category, and Lemma 6.4.5.5 for `n = 0` from its three named
   inputs.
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

/-- The `n`-topos of `(n-1)`-truncated presheaves on any small ∞-category is `n`-localic. -/
theorem isNLocalic_truncatedPresheaves (C : SSet.{u}) [C.Quasicategory] (n : ℕ) :
    IsNLocalic.{u, v} n n
      (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).toSSet :=
  (isNTopos_truncatedPresheaves.{u, v} C n).isNLocalic_self

/-- Proposition 6.4.5.9 for `n = 0`, relative to its two named inputs. -/
theorem zeroLocalic_stable_under_topologicalLocalization
    (hchar : LocalicPresheafCharacterization.{u, v} 0)
    (hcomp : PresheafTopologicalInvertedArrowsCompose.{u, v}) :
    LocalicStableUnderTopologicalLocalization.{u, v} 0 :=
  localicStableUnderTopologicalLocalization_of_characterization hchar hcomp

open AbelianGroupLocalization in
/-- Inverted edges of a composite, for the `p`-localization of abelian groups followed by the
inclusion of uniquely `p`-divisible groups. -/
theorem mem_invertedArrows_localization_comp_ι (p : ℕ)
    (f : (Δ[1] : SSet.{u + 1}) ⟶ nerve AddCommGrpCat.{u}) :
    f ∈ invertedArrows (nerveMap (localizationReflector.{u} p) ≫
        nerveMap (uniquelyDivisible.{u} p).ι) ↔
      f ≫ nerveMap (localizationReflector.{u} p) ∈
        invertedArrows (nerveMap (uniquelyDivisible.{u} p).ι) :=
  mem_invertedArrows_comp_iff _ _ f

open AbelianGroupLocalization in
/-- The `p`-localization of abelian groups, composed with a second localization functor out of
uniquely `p`-divisible groups, is a localization functor. -/
theorem isLocalizationFunctor_localization_comp (p : ℕ) {D : SSet.{u + 1}}
    {L : nerve (uniquelyDivisible.{u} p).FullSubcategory ⟶ D} (hL : IsLocalizationFunctor L) :
    IsLocalizationFunctor (nerveMap (localizationReflector.{u} p) ≫ L) :=
  (isLocalizationFunctor_nerveMap_localizationReflector p).comp hL

/-- The triangle argument of the proof of Lemma 6.4.5.5, for `θ` the inclusion of the full
subcategory on all objects of an ∞-category `X`, `ψ = θ` and `ψ' = 𝟙`. -/
theorem categoricalEquivalences_fullSubcategory_top_ι (X : SSet.{u}) [X.Quasicategory] :
    categoricalEquivalences (fullSubcategory X ⊤).ι :=
  categoricalEquivalences_of_fullyFaithful_comp (Category.comp_id _)
    (isFullyFaithful_fullSubcategory_ι _)
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences.of_isIso (𝟙 X)))).1
    fun b ↦ ⟨⟨b, (mem_fullSubcategory_obj_zero _ _).2 trivial⟩, ⟨Iso.refl _⟩⟩

/-- Lemma 6.4.5.5 for `n = 0`, from its three named inputs. -/
theorem localicRestrictionEquivalence_zero (h₁ : PresheafYonedaLeftExact.{u, v})
    (h₂ : PresheafLeftExactCriterion.{u, v})
    (h₃ : LocalicTruncatedYonedaFullyFaithful.{u, v} 0) :
    LocalicRestrictionEquivalence.{u, v} 0 :=
  localicRestrictionEquivalence_of h₁ h₂ h₃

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
