module

import HigherToposTheory.Chapter6.GeneralizedHypercoverings

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

-- HTT Remark 6.5.3.14
example : List Lean.Name :=
  [``augmentedSimplicialObjectSliceEquiv,
   ``augmentedSimplicialObjectSliceEquiv_projection,
   ``exists_augmentedRealizationArrows_eq,
   ``invertedArrows_subset_effectiveHypercoveringArrows,
   ``IsQuasicategoryLeftAdjoint.effectiveHypercoveringArrows_eq_invertedArrows,
   ``IsQuasicategoryLeftAdjoint.isLocal_effectiveHypercoveringArrows_iff,
   ``IsQuasicategoryLeftAdjoint.isCategoricalEquivalence_localObjects_comp,
   ``IsQuasicategoryLeftAdjoint.isLocalizationAt_effectiveHypercoveringArrows,
   ``GeometricMorphism.effectiveHypercoveringArrows_eq_invertedArrows,
   ``GeometricMorphism.isLocal_effectiveHypercoveringArrows_iff,
   ``GeometricMorphism.isCategoricalEquivalence_localObjects_comp,
   ``GeometricMorphism.isLocalizationAt_effectiveHypercoveringArrows,
   ``IsInfinityTopos.exists_localization_augmentedRealizationArrows]

-- The class `S` unfolds to the printed one outside the defining module.
example {X Y : SSet.{u}} (L : X ⟶ Y) {a x : X _⦋0⦌} (e : Edge a x)
    {U : SimplicialObjectIn (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))}
    {V : AugmentedSimplicialObjectIn _} (hV : IsGeometricRealization U V)
    (hVe : V.app (Opposite.op ⦋0⦌) augmentedEmptyVertex = overcategoryVertex e)
    (hU : IsEffectiveHypercovering (U ≫ pointSliceMap L x)) :
    SSet.yonedaEquiv.symm e.edge ∈ effectiveHypercoveringArrows L :=
  ⟨a, x, e, Equiv.apply_symm_apply _ _, U, hU, V, hV, hVe⟩

-- The morphisms given by a union of two collections contain those given by each of them.
example {X : SSet.{u}} (𝒲 𝒲' : Set (AugmentedSimplicialObjectIn X)) :
    augmentedRealizationArrows 𝒲 ⊆ augmentedRealizationArrows (𝒲 ∪ 𝒲') :=
  fun _ ⟨a, x, e, he, U, hU, h⟩ ↦ ⟨a, x, e, he, U, Or.inl hU, h⟩
