module

public import HigherToposTheory.Chapter3.EnrichedModel.ImageClassifierReflection
public import HigherToposTheory.Chapter3.EnrichedModel.ImageInvertibleClassifiers
public import HigherToposTheory.Chapter3.EnrichedModel.TransportedLocalizationInterval

/-! # Derived inversion via the image of a source classifier -/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

universe w v u u'

noncomputable section

attribute [local instance] enrichedCategory

variable {S : Type u} {T : Type u'} [Category.{w} S] [Category.{max w v} T]
  [MonoidalCategory S] [MonoidalCategory T] [ModelCategory S] [ModelCategory T]
  [(weakEquivalences S).IsMonoidal] [(weakEquivalences T).IsMonoidal]
  [ModelCategory (Enr (V := S))] [ModelCategory (Enr (V := T))]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorLeft X)]
  [∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorRight X)]
  (J : S ⥤ T) [J.Monoidal] [PreservesColimit (Functor.empty.{0} S) J]

variable (hC : cofibrations (Enr (V := S)) ≤
    (cofibrations (Enr (V := T))).inverseImage (changeBaseLift.{w, v} J))
  (hW : weakEquivalences (Enr (V := S)) ≤
    (weakEquivalences (Enr (V := T))).inverseImage (changeBaseLift.{w, v} J))
  [PreservesColimitsOfShape WalkingSpan (changeBaseLift.{w, v} J)]

omit [(weakEquivalences T).IsMonoidal] in
include hC hW in
/-- The image of the source inversion unit is a trivial cofibration. The
target inversion unit is its actual pushout along the supplied factorization. -/
theorem weakEquivalence_derivedInversion_of_strictImageFactorization
    {E Y : Enr (V := S)} (i : walkingArrow (𝟙_ S) ⟶ E) [Cofibration i]
    (hInv : EnrichedDerivedInvertibility i) (g : walkingArrow (𝟙_ S) ⟶ Y)
    [IsIso (localizedClassifiedEdge g)] {C : Enr (V := T)} (q : (changeBaseLift.{w, v} J).obj Y ⟶ C) :
    WeakEquivalence (pushout.inr (liftLocalizationInterval.{w, v} J i)
      (liftLocalizationInterval.{w, v} J g ≫ q)) := by
  let i' := liftLocalizationInterval.{w, v} J i
  let g' := liftLocalizationInterval.{w, v} J g
  let F := changeBaseLift.{w, v} J
  have hw : WeakEquivalence (pushout.inr i g) := hInv g
  have hTriv : trivialCofibrations (Enr (V := T)) ((F).map (pushout.inr i g)) :=
    (mem_trivialCofibrations_iff _).2
      ⟨(cofibration_iff _).2 (hC _ ((cofibration_iff _).1 inferInstance)),
        (weakEquivalence_iff _).2 (hW _ ((weakEquivalence_iff _).1 hw))⟩
  have s₀ : IsPushout i' g' ((F).map (pushout.inl i g)) ((F).map (pushout.inr i g)) :=
    ((IsPushout.of_hasPushout i g).map F).of_iso' (walkingArrowUnitIso.{w, v} J)
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [F, i', liftLocalizationInterval])
      (by simp [F, g', liftLocalizationInterval]) (by simp) (by simp)
  have s := ((IsPushout.of_hasPushout i' (g' ≫ q)).flip).of_left' s₀.flip
  exact ((mem_trivialCofibrations_iff _).1 ((trivialCofibrations _).of_isPushout s hTriv)).2

section SharedCore

variable [IsLocallyPresentable.{w} S] [HasColimitsOfSize.{max w v, max w v} T]
  [∀ X : S, PreservesColimitsOfSize.{w, w} (tensorLeft X)]
  [∀ X : S, PreservesColimitsOfSize.{w, w} (tensorRight X)]
  [∀ X : T, PreservesColimitsOfSize.{max w v, max w v} (tensorLeft X)]
  [∀ X : T, PreservesColimitsOfSize.{max w v, max w v} (tensorRight X)]
  [HasColimitsOfSize.{max w v, max w v} (Enr (V := T))]

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
omit [PreservesColimitsOfShape WalkingSpan (changeBaseLift.{w, v} J)] in
include hC in
/-- Source invertibility transfers to the actual target enrichment at a
lifted rank for the strict classifier and localized-point tests, given the
two enriched model structures, their left properness, and the hom comparison
on original image objects. -/
theorem SharedSmallCore.enrichedInvertibility_of_imageHomComparison
    (h : SharedSmallCore J) (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : h.rank ≤ κ)
    [Fact (Cardinal.lift.{v, w} κ).IsRegular]
    [IsCardinalPresentable (𝟙_ T) (Cardinal.lift.{v, w} κ)]
    [(localizedPoints (𝟙_ T)).IsCardinalAccessible (Cardinal.lift.{v, w} κ)]
    (hBaseW : weakEquivalences S ≤ (weakEquivalences T).inverseImage J)
    (hHom : ∀ X Y : S,
      Function.Bijective (fun g : localizedHom X Y ↦ (modelLocalizationComparison J hBaseW).map g))
    (hSourceW : weakEquivalences (Enr (V := S)) = enrichedWeakEquivalences S)
    (hTargetW : weakEquivalences (Enr (V := T)) = enrichedWeakEquivalences T)
    (hSourceProper : IsLeftProper (Enr (V := S))) (hTargetProper : IsLeftProper (Enr (V := T)))
    (I : EnrichedLocalizationInterval S) (hInv : EnrichedInvertibility (V := S)) :
    EnrichedInvertibility (V := T) := by
  let F := changeBaseLift.{w, v} J
  let : PreservesColimitsOfSize.{w, w} J := h.preservesColimits
  let : PreservesColimitsOfSize.{w, w} F := preservesColimitsOfSize_changeBaseLift J
  let : PreservesColimitsOfSize.{0, 0} F := preservesSmallestColimits_of_preservesColimits F
  have hMapW : weakEquivalences (Enr (V := S)) ≤ (weakEquivalences (Enr (V := T))).inverseImage F := by
    intro _ _ f hf
    change weakEquivalences (Enr (V := T)) ((F).map f)
    rw [hTargetW]
    exact enrichedWeakEquivalences_changeBaseLift J
      (fun _ hf ↦ (weakEquivalence_iff _).2 (hBaseW _ ((weakEquivalence_iff _).1 hf))) (hSourceW ▸ hf)
  let I' := transportLocalizationInterval J I
    ((cofibration_iff _).2 (hC _ ((cofibration_iff _).1 I.cof)))
    ((weakEquivalence_iff _).2 (hMapW _ ((weakEquivalence_iff _).1 I.we)))
  let : Cofibration I.i := I.cof
  let : WeakEquivalence I.e := I.we
  let : Cofibration I'.i := I'.cof
  let : WeakEquivalence I'.e := I'.we
  have hDerived : EnrichedDerivedInvertibility I.i :=
    (enrichedInvertibility_iff_derived hSourceW hSourceProper I.i I.e I.fac).1 hInv
  apply (enrichedInvertibility_iff_derived hTargetW hTargetProper I'.i I'.e I'.fac).2
  intro C f _
  obtain ⟨Y, g, q, hq, hIso⟩ := h.exists_strict_image_factorization_of_invertibleClassifier κ hκ f
  change liftLocalizationInterval.{w, v} J g ≫ q = f at hq
  let : IsIso (localizedClassifiedEdge (liftLocalizationInterval.{w, v} J g)) := hIso
  obtain ⟨i, hi, _⟩ := exists_source_iso_of_imageClassifierIso J hBaseW hHom g
    (asIso (localizedClassifiedEdge (liftLocalizationInterval.{w, v} J g))) rfl
  let : IsIso (localizedClassifiedEdge g) := hi ▸ i.isIso_hom
  rw [← hq]
  exact weakEquivalence_derivedInversion_of_strictImageFactorization J hC hMapW I.i hDerived g q

end SharedCore

end

end HigherToposTheory.EnrichedModel
