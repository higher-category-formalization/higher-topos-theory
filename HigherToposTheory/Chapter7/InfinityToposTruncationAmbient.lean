module

public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.TruncatedObjects
public import HigherToposTheory.Chapter6.GeometricMorphismComposition

import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter5.Presheaves
import HigherToposTheory.Chapter5.UniverseLiftAdjunction
import HigherToposTheory.Chapter6.SheafPushforwardCriterion
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import HigherToposTheory.Chapter6.TruncatedPresheafColimits
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity

/-!
# Truncations in an ∞-topos in every ambient universe

[HTT Proposition 5.5.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=515) (printed
p. 497), for ∞-topoi: for `n ≥ -2`, the `n`-truncated objects of an ∞-topos form a reflective
subcategory. `IsInfinityTopos.isReflectiveSubcategory_truncated` proves this for an ∞-topos
`X : SSet.{u + 1}`. Here `X : SSet.{max (u + 1) v}` is an ∞-topos `IsInfinityTopos.{u, v} X` in an
arbitrary ambient universe, as used by `GeometricMorphism.{u, v}`.

The proof has three steps.

1. The presheaf ∞-topos `PresheafAmbient.presheaves.{u, u + 1} C` has `n`-truncation reflections,
   and so has the original presheaf ∞-category `printedPresheaves C`, which is isomorphic to it.
2. The ambient presheaves `PresheafAmbient.presheaves.{u, v} C` are the universe lift of
   `printedPresheaves C`. A universe lift preserves adjunctions
   (`IsQuasicategoryLeftAdjoint.uliftFunctor_map`) and `n`-truncated objects
   (`isTruncatedObject_uliftFunctor_iff`), so it preserves `n`-truncation reflections.
3. `X` is a left exact localization `L ⊣ R` of the ambient presheaves. The functors `L` and `R`
   restrict to an adjunction `τ≤n L ⊣ τ≤n R` of truncated objects
   (`IsQuasicategoryLeftAdjoint.restrict_truncatedObjects`). Then `τ≤n L ∘ τ≤n ∘ R` is left
   adjoint to the inclusion `τ≤n X ⊆ X`, because `R` is fully faithful.

## Main results

- `isReflectiveSubcategory_truncated_of_iso`: truncation reflections transfer along isomorphisms.
- `isReflectiveSubcategory_truncated_uliftFunctor`: truncation reflections transfer along universe
  lifts.
- `IsInfinityTopos.isReflectiveSubcategory_truncated_anyUniverse`: HTT Proposition 5.5.6.18 for
  ∞-topoi in every ambient universe.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-- Truncation reflections transfer along isomorphisms of ∞-categories. -/
theorem isReflectiveSubcategory_truncated_of_iso {A B : SSet.{v}} [A.Quasicategory]
    [B.Quasicategory] (e : A ≅ B) {k : ℤ}
    (h : IsReflectiveSubcategory (truncatedObjectProperty k A)) :
    IsReflectiveSubcategory (truncatedObjectProperty k B) := by
  obtain ⟨T, hT⟩ := h
  let : (truncatedObjects k A : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects k B : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  let t : (truncatedObjects k A : SSet.{v}) ≅ (truncatedObjects k B : SSet.{v}) :=
    { hom := truncatedObjectsMap e.hom k fun x hx ↦
        (isTruncatedObject_iff_of_categoricalEquivalence
          (categoricalEquivalences.of_isIso _) x).2 hx
      inv := truncatedObjectsMap e.inv k fun x hx ↦
        (isTruncatedObject_iff_of_categoricalEquivalence
          (categoricalEquivalences.of_isIso _) x).2 hx
      hom_inv_id := by
        apply (cancel_mono (truncatedObjects k A).ι).1
        simp
      inv_hom_id := by
        apply (cancel_mono (truncatedObjects k B).ι).1
        simp }
  have h₁ := isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso e.symm) hT
  have h₂ := isQuasicategoryLeftAdjoint_comp _ _ _ _ h₁ (isQuasicategoryLeftAdjoint_of_iso t)
  have hι : t.inv ≫ (truncatedObjects k A).ι ≫ e.symm.inv = (truncatedObjects k B).ι := by
    change truncatedObjectsMap e.inv k _ ≫ (truncatedObjects k A).ι ≫ e.hom = _
    rw [truncatedObjectsMap_ι_assoc, e.inv_hom_id, Category.comp_id]
  exact ⟨_, hι ▸ h₂⟩

/-- Truncation reflections transfer along universe lifts: if the `k`-truncated objects of `A` form
a reflective subcategory, then so do the `k`-truncated objects of its lift to a larger universe. -/
theorem isReflectiveSubcategory_truncated_uliftFunctor {A : SSet.{v}} [A.Quasicategory] {k : ℤ}
    (h : IsReflectiveSubcategory (truncatedObjectProperty k A)) :
    IsReflectiveSubcategory
      (truncatedObjectProperty k ((SSet.uliftFunctor.{w, v}).obj A)) := by
  obtain ⟨T, hT⟩ := h
  let U := SSet.uliftFunctor.{w, v}
  let : (U.obj A).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff A).2 inferInstance
  let : (truncatedObjects k A : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects k (U.obj A) : SSet.{max v w}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (U.obj (truncatedObjects k A : SSet.{v})).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  have hObj (d : SimplexCategoryᵒᵖ) (x : (U.obj A).obj d) :
      x.down ∈ (truncatedObjects k A).obj d ↔ x ∈ (truncatedObjects k (U.obj A)).obj d :=
    forall_congr' fun a ↦ (isTruncatedObject_uliftFunctor_iff (A.map a.op x.down)).symm
  let e : U.obj (truncatedObjects k A : SSet.{v}) ≅
      (truncatedObjects k (U.obj A) : SSet.{max v w}) :=
    NatIso.ofComponents (fun d ↦ Equiv.toIso
      { toFun := fun x ↦ ⟨ULift.up x.down.val, (hObj d (ULift.up x.down.val)).1 x.down.property⟩
        invFun := fun x ↦ ULift.up ⟨x.val.down, (hObj d x.val).2 x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)
  have he : e.inv ≫ U.map (truncatedObjects k A).ι = (truncatedObjects k (U.obj A)).ι := rfl
  have h := isQuasicategoryLeftAdjoint_comp _ _ _ _ hT.uliftFunctor_map
    (isQuasicategoryLeftAdjoint_of_iso e)
  exact ⟨_, he ▸ h⟩

/-- **HTT Proposition 5.5.6.18 for ∞-topoi, in every ambient universe.** For `n ≥ -2`, the
`n`-truncated objects of an ∞-topos `X : SSet.{max (u + 1) v}` form a reflective subcategory. -/
theorem IsInfinityTopos.isReflectiveSubcategory_truncated_anyUniverse
    {X : SSet.{max (u + 1) v}} (hX : IsInfinityTopos.{u, v} X) {n : ℤ} (hn : -2 ≤ n) :
    IsReflectiveSubcategory (truncatedObjectProperty n X) := by
  let : X.Quasicategory := hX.quasicategory_ambient
  have hXfin := hX.admitsFiniteColimits_op
  obtain ⟨C, hC, L, R, hLR, hR, hL, -⟩ := id hX
  let P := PresheafAmbient.presheaves.{u, v} C
  have hPfin := PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, v} C
  let : P.Quasicategory := hL.1
  -- Step 1: the presheaf ∞-topos in the universe `u + 1`.
  have h₀ :=
    (SheafPushforwardCriterion.isInfinityTopos_presheaves C).isReflectiveSubcategory_truncated hn
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory :=
    (SheafPushforwardCriterion.isInfinityTopos_presheaves C).quasicategory_ambient
  let : (printedPresheaves C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).1 inferInstance
  have h₁ :=
    isReflectiveSubcategory_truncated_of_iso (uliftFunctorSelfIso (printedPresheaves C)) h₀
  -- Step 2: the ambient presheaves.
  obtain ⟨T, hT⟩ := isReflectiveSubcategory_truncated_uliftFunctor.{u + 1, v} h₁
  -- Step 3: the left exact localization.
  obtain ⟨hLk, hRk, hLR', -, -⟩ := hLR.restrict_truncatedObjects hR hL hPfin hXfin n
  let : (truncatedObjects n X : SSet.{max (u + 1) v}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (truncatedObjects n P : SSet.{max (u + 1) v}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hG := isQuasicategoryLeftAdjoint_comp _ _ _ _ hT hLR'
  refine ⟨R ≫ T ≫ truncatedObjectsMap L n hLk,
    isQuasicategoryLeftAdjoint_of_fullyFaithful hR
      (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso (𝟙 _))) hG
      ?_ ?_⟩
  · rw [Category.comp_id]; exact .refl _
  · rw [Category.id_comp, truncatedObjectsMap_ι]; exact .refl _

end

end HigherToposTheory
