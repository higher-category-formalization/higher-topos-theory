module

public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives

/-!
# Mates between left adjoints of Quillen adjunctions

Let `L ⊣ R` and `L' ⊣ R'` be Quillen adjunctions between the same model categories, and let
`β : R' ⟶ R` be a natural transformation which is a weak equivalence at every fibrant object.
The right derived functors then agree, so one adjunction is a Quillen equivalence as soon as the
other is. In that case the mate `L X ⟶ L' X` of `β` is a weak equivalence at every cofibrant `X`.

This is the formal step which relates Lemma 3.2.5.17 and Corollary 3.2.5.20 of
[HTT](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=219). The book uses it in the other
direction, from the left adjoints to the right adjoints.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty

namespace HigherToposTheory.IsQuillenAdjunction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [ModelCategory C] [ModelCategory D] {L L' : C ⥤ D} {R R' : D ⥤ C}
  {adj : L ⊣ R} {adj' : L' ⊣ R'}

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

/-- A natural weak equivalence on fibrant objects between two right Quillen functors identifies
their right derived functors. -/
noncomputable def rightDerivedIsoOfFibrant (h : IsQuillenAdjunction adj)
    (h' : IsQuillenAdjunction adj') (β : R' ⟶ R)
    (hβ : ∀ (Y : D) [IsFibrant Y], WeakEquivalence (β.app Y)) :
    h.rightDerived ≅ h'.rightDerived := by
  let a : R' ⋙ Q[C] ⟶ Q[D] ⋙ h.rightDerived :=
    Functor.whiskerRight β Q[C] ≫ h.rightComparison
  have hD : (FibrantObject.localizerMorphism D).Derives (R' ⋙ Q[C]) := by
    intro X Y f hf
    change IsIso ((Q[C]).map (R'.map f.hom))
    have : WeakEquivalence f.hom := (weakEquivalence_iff f.hom).2 hf
    exact (weakEquivalence_iff_localization_isIso _).1 (h'.map_fibrant_weakEquivalence f.hom)
  letI : h.rightDerived.IsRightDerivedFunctor a (weakEquivalences D) :=
    hD.isRightDerivedFunctor_of_isIso _ (by
      intro Y
      have : IsIso ((Q[C]).map (β.app Y.obj)) :=
        (weakEquivalence_iff_localization_isIso _).1 (hβ Y.obj)
      change IsIso ((Q[C]).map (β.app Y.obj) ≫ h.rightComparison.app Y.obj)
      infer_instance)
  exact Functor.rightDerivedUnique _ _ a h'.rightComparison (weakEquivalences D)

/-- Two Quillen adjunctions whose right adjoints are naturally weakly equivalent at the fibrant
objects are Quillen equivalences simultaneously. -/
theorem weakEquivalenceCriterion_iff_of_fibrant (h : IsQuillenAdjunction adj)
    (h' : IsQuillenAdjunction adj') (β : R' ⟶ R)
    (hβ : ∀ (Y : D) [IsFibrant Y], WeakEquivalence (β.app Y)) :
    h.WeakEquivalenceCriterion ↔ h'.WeakEquivalenceCriterion := by
  rw [← h.right_isEquivalence_iff_criterion, ← h'.right_isEquivalence_iff_criterion]
  let e := rightDerivedIsoOfFibrant h h' β hβ
  exact ⟨fun _ ↦ Functor.isEquivalence_of_iso e, fun _ ↦ Functor.isEquivalence_of_iso e.symm⟩

/-- Let `β : R' ⟶ R` be a weak equivalence at every fibrant object, and let `L' ⊣ R'` be a
Quillen equivalence. A map `a : L X ⟶ L' X` whose transpose is the unit of `L' ⊣ R'` followed by
`β` is a weak equivalence when `X` is cofibrant. -/
theorem weakEquivalence_of_homEquiv_eq_unit_comp (h : IsQuillenAdjunction adj)
    (h' : IsQuillenAdjunction adj') (β : R' ⟶ R)
    (hβ : ∀ (Y : D) [IsFibrant Y], WeakEquivalence (β.app Y))
    (hc : h'.WeakEquivalenceCriterion) (X : C) [IsCofibrant X] (a : L.obj X ⟶ L'.obj X)
    (ha : adj.homEquiv X (L'.obj X) a = adj'.unit.app X ≫ β.app (L'.obj X)) :
    WeakEquivalence a := by
  let i := FibrantObject.HoCat.iResolutionObj (L'.obj X)
  let F := FibrantObject.HoCat.resolutionObj (L'.obj X)
  have hi : WeakEquivalence (adj'.homEquiv X F i) := (hc X F _).2 (by
    rw [Equiv.symm_apply_apply]
    infer_instance)
  have hm : adj.homEquiv X F (a ≫ i) = adj'.homEquiv X F i ≫ β.app F := by
    rw [Adjunction.homEquiv_naturality_right, ha, Category.assoc, ← β.naturality,
      Adjunction.homEquiv_unit, Category.assoc]
  have hw : WeakEquivalence (adj.homEquiv X F (a ≫ i)) := by
    have := hβ F
    rw [hm]
    infer_instance
  have hai : WeakEquivalence (a ≫ i) := by
    have hs := ((weakEquivalenceCriterion_iff_of_fibrant h h' β hβ).2 hc X F _).1 hw
    rwa [Equiv.symm_apply_apply] at hs
  exact weakEquivalence_of_postcomp a i

end HigherToposTheory.IsQuillenAdjunction
