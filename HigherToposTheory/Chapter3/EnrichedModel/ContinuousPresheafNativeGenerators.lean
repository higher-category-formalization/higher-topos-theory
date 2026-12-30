module

public import HigherToposTheory.Chapter3.EnrichedModel.ContinuousPresheafNativeWeakEquivalences
public import HigherToposTheory.Chapter3.EnrichedModel.NativeEnrichedFibrations
public import HigherToposTheory.Chapter3.EnrichedModel.NativeEnrichedTrivialCofibrationReflection

import HigherToposTheory.Chapter3.EnrichedModel.SharedCoreModelExcellence

/-! # Bounded native generators on the Cartesian continuous-presheaf enlargement -/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.PresentableUniverseCore HigherToposTheory.PresentableUniverseCartesian
  HigherToposTheory.PresentableUniverseCartesianColimits
open scoped HigherToposTheory.PresentableUniverseCartesian.EnlargedInstances

namespace HigherToposTheory.EnrichedModel

universe w u v

attribute [local instance] enrichedCategory

variable {S : Type u} [Category.{w} S] [CartesianMonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [(weakEquivalences S).IsMonoidal]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  (hS : IsExcellentModelCategory S)
  (ρ : Cardinal.{w}) [Fact ρ.IsRegular] [IsCardinalLocallyPresentable S ρ]

variable (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : ρ ≤ κ)
  (G : Bool → MorphismProperty S) (hG : ∀ b, Small.{w} (G b).toSet)
  (hleft : ∀ b (g : (G b).toSet), IsCardinalPresentable g.1.left κ)
  (hright : ∀ b (g : (G b).toSet), IsCardinalPresentable g.1.right κ)
  (hI : (G true).rlp = trivialFibrations S) (hJ : (G false).rlp = fibrations S)

/-- The literal images of the old enriched trivial-cofibration generators give
bounded native tests over the actual generated ordinary base. The supplied
enriched model must have the enriched cofibrations and the Dwyer–Kan weak
equivalences computed in that base. -/
theorem IsExcellentModelCategory.boundedNativeGenerators_continuousPresheaves :
    let V := (isContinuous.{w, max (w + 1) v} S ρ).FullSubcategory
    let F := toContinuousPresheaves.{w, max (w + 1) v} S ρ
    let M := EnrichedCat.{max (w + 1) v, (max (w + 1) v) + 1, max (w + 1) v} V
    let L := changeBaseLift.{w, max (w + 1) v} F
    letI := hS.isLocallyPresentable
    letI := hS.enrichedModel
    letI := isLocallyPresentable_continuousPresheaves.{w, v} S ρ
    letI := (sharedSmallCore.{w, v} S ρ).imageModelStructure κ hκ G hG hleft hright hI hJ
    letI := imageModelStructure_weakEquivalences_isMonoidal ρ
      hS.weakEquivalences_isStableUnderFilteredColimits hS.preservesColimits_tensorLeft
      κ hκ G hG hleft hright hI hJ
    letI := preservesColimit_empty_tensorLeft.{w, v} S ρ hS.preservesColimits_tensorLeft
    letI := preservesColimit_empty_tensorRight.{w, v} S ρ hS.preservesColimits_tensorLeft
    ∀ (native : ModelCategory M)
      (_hC : letI := native; cofibrations M = enrichedCofibrations V)
      (_hW : letI := native; weakEquivalences M = enrichedWeakEquivalences V)
      (μ : Cardinal.{w}) [Fact μ.IsRegular] (_hμ : ρ ≤ μ)
      (H : MorphismProperty (EnrichedCat.{w, u, w} S)) (_hH : Small.{w} H.toSet)
      (_hHrlp : H.rlp = fibrations (EnrichedCat.{w, u, w} S))
      (_hHpres : ∀ a : H.toSet, IsCardinalPresentable a.val.left μ ∧ IsCardinalPresentable a.val.right μ),
      letI := native
      let tests := SharedSmallCore.imageGenerators.{w, max (w + 1) v} L H
      ∃ (_ : IsSmall.{max (w + 1) v} tests),
        trivialCofibrations M = weakSaturation.{max (w + 1) v} tests ∧
        letI : Fact (Cardinal.lift.{max (w + 1) v, w} μ).IsRegular :=
          ⟨Cardinal.IsRegular.lift Fact.out⟩
        ∀ a : tests.toSet, IsCardinalPresentable a.val.left (Cardinal.lift.{max (w + 1) v, w} μ) ∧
          IsCardinalPresentable a.val.right (Cardinal.lift.{max (w + 1) v, w} μ) := by
  dsimp only
  intro native hC hW μ _ hμ H hH hHrlp hHpres
  let V := (isContinuous.{w, max (w + 1) v} S ρ).FullSubcategory
  let F := toContinuousPresheaves.{w, max (w + 1) v} S ρ
  let L := changeBaseLift.{w, max (w + 1) v} F
  let := hS.isLocallyPresentable
  let := hS.isLocallyPresentable_enrichedCat
  let := hS.enrichedModel
  let := isLocallyPresentable_continuousPresheaves.{w, v} S ρ
  let := isLocallyPresentable_enrichedContinuousPresheaves.{w, u, v} hS ρ
  let := (sharedSmallCore.{w, v} S ρ).imageModelStructure κ hκ G hG hleft hright hI hJ
  let : (weakEquivalences V).IsMonoidal :=
    imageModelStructure_weakEquivalences_isMonoidal ρ
      hS.weakEquivalences_isStableUnderFilteredColimits hS.preservesColimits_tensorLeft
      κ hκ G hG hleft hright hI hJ
  let (X : V) := preservesColimitsOfSize_tensorLeft.{w, v} S ρ hS.preservesColimits_tensorLeft X
  let (X : V) := preservesColimitsOfSize_tensorRight.{w, v} S ρ hS.preservesColimits_tensorLeft X
  let := preservesColimit_empty_tensorLeft.{w, v} S ρ hS.preservesColimits_tensorLeft
  let := preservesColimit_empty_tensorRight.{w, v} S ρ hS.preservesColimits_tensorLeft
  let : PreservesLimit (Functor.empty.{0} S) F :=
    preservesLimit_toContinuousPresheaves.{w, max (w + 1) v} S ρ _
  let base := sharedSmallCore.{w, v} S ρ
  let (b : Bool) : IsSmall.{w} (G b) := ⟨hG b⟩
  have hSourceC : cofibrations S = weakSaturation.{w} (G true) := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, hI, trivialFibrations_llp]
  obtain ⟨_, _, hBaseC, hBaseJ⟩ :=
    base.imageModelStructure_generators κ hκ G hG hleft hright hI hJ
  have hPreserve : weakEquivalences S ≤ (weakEquivalences V).inverseImage F :=
    base.imageModelStructure_preservesWeakEquivalences κ hκ G hG hleft hright hI hJ
  have hPreserve' {X Y : S} (f : X ⟶ Y) (hf : WeakEquivalence f) : WeakEquivalence (F.map f) :=
    (weakEquivalence_iff _).2 (hPreserve _ ((weakEquivalence_iff _).1 hf))
  have hReflect : (weakEquivalences V).inverseImage F ≤ weakEquivalences S :=
    fun _ _ f hf ↦ (base.imageModelStructure_map_iff κ hκ G hG hleft hright hI hJ f).1.1 hf
  have hCompare {X Y : EnrichedCat.{w, u, w} S} (f : X ⟶ Y) :
      enrichedWeakEquivalences V (L.map f) ↔ enrichedWeakEquivalences S f :=
    ⟨enrichedWeakEquivalences_of_changeBaseLift F hPreserve'
      (base.imageModelStructure_localization_map_bijective κ hκ G hG hleft hright hI hJ) hReflect,
      enrichedWeakEquivalences_changeBaseLift F hPreserve'⟩
  let : IsSmall.{w} H := ⟨hH⟩
  have hHSat : trivialCofibrations (EnrichedCat.{w, u, w} S) = weakSaturation.{w} H := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, hHrlp, fibrations_llp]
  obtain ⟨tests, hTests, rfl, hSat, hEndpoints⟩ :=
    base.exists_smallPresentable_trivialGenerators_enrichedCat_of_source_rank hS
      (G true) (G false) hSourceC hBaseC hBaseJ hPreserve hCompare native hC hW μ hμ H hHSat hHpres
  exact ⟨hTests, hSat, hEndpoints⟩

/-- For an original-small index, the generated homotopy-limit cone is a
homotopy-limit cone in the supplied native enriched model. The same injective
replacement works because the native tests descend at a lifted original rank. -/
theorem IsExcellentModelCategory.isHomotopyLimit_continuousPresheaves_of_nativeClasses
    {K : Type w} [SmallCategory K] :
    let V := (isContinuous.{w, max (w + 1) v} S ρ).FullSubcategory
    let F := toContinuousPresheaves.{w, max (w + 1) v} S ρ
    let M := EnrichedCat.{max (w + 1) v, (max (w + 1) v) + 1, max (w + 1) v} V
    let L := changeBaseLift.{w, max (w + 1) v} F
    letI := hS.isLocallyPresentable
    letI := hS.isLocallyPresentable_enrichedCat
    letI := hS.enrichedModel
    letI := isLocallyPresentable_continuousPresheaves.{w, v} S ρ
    letI := isLocallyPresentable_enrichedContinuousPresheaves.{w, u, v} hS ρ
    letI : HasLimitsOfSize.{max (w + 1) v, max (w + 1) v} M := hasLimitsOfSize_of_isLocallyPresentable
    letI : HasLimitsOfSize.{w, w} M := hasLimitsOfSizeShrink.{w, w, max (w + 1) v, max (w + 1) v} _
    letI := (sharedSmallCore.{w, v} S ρ).imageModelStructure κ hκ G hG hleft hright hI hJ
    letI := imageModelStructure_weakEquivalences_isMonoidal ρ
      hS.weakEquivalences_isStableUnderFilteredColimits hS.preservesColimits_tensorLeft
      κ hκ G hG hleft hright hI hJ
    letI := preservesColimit_empty_tensorLeft.{w, v} S ρ hS.preservesColimits_tensorLeft
    letI := preservesColimit_empty_tensorRight.{w, v} S ρ hS.preservesColimits_tensorLeft
    ∀ (native : ModelCategory M)
      (_ : letI := native; cofibrations M = enrichedCofibrations V)
      (_ : letI := native; weakEquivalences M = enrichedWeakEquivalences V)
      (core : SharedSmallCore.{w, max (w + 1) v} L)
      (μ : Cardinal.{w}) [Fact μ.IsRegular] (hμ : core.rank ≤ μ)
      (H : Bool → MorphismProperty (EnrichedCat.{w, u, w} S))
      (hH : ∀ b, Small.{w} (H b).toSet)
      (hL : ∀ b (g : (H b).toSet), IsCardinalPresentable g.val.left μ)
      (hR : ∀ b (g : (H b).toSet), IsCardinalPresentable g.val.right μ)
      (hI' : (H true).rlp = trivialFibrations (EnrichedCat.{w, u, w} S))
      (hJ' : (H false).rlp = fibrations (EnrichedCat.{w, u, w} S))
      {P : K ⥤ M} {c : Cone P},
      (letI := core.imageModelStructure μ hμ H hH hL hR hI' hJ'; IsHomotopyLimit c) →
        (letI := native; IsHomotopyLimit c) := by
  dsimp only
  intro native hC hW core μ _ hμ H hH hL hR hI' hJ' P c hc
  let V := (isContinuous.{w, max (w + 1) v} S ρ).FullSubcategory
  let F := toContinuousPresheaves.{w, max (w + 1) v} S ρ
  let M := EnrichedCat.{max (w + 1) v, (max (w + 1) v) + 1, max (w + 1) v} V
  let L := changeBaseLift.{w, max (w + 1) v} F
  let := hS.isLocallyPresentable
  let := hS.isLocallyPresentable_enrichedCat
  let := hS.enrichedModel
  let := isLocallyPresentable_continuousPresheaves.{w, v} S ρ
  let := isLocallyPresentable_enrichedContinuousPresheaves.{w, u, v} hS ρ
  let : HasLimitsOfSize.{max (w + 1) v, max (w + 1) v} M := hasLimitsOfSize_of_isLocallyPresentable
  let : HasLimitsOfSize.{w, w} M := hasLimitsOfSizeShrink.{w, w, max (w + 1) v, max (w + 1) v} _
  let generated := core.imageModelStructure μ hμ H hH hL hR hI' hJ'
  let ν := Order.succ (max (max ρ μ) Cardinal.aleph0.{w})
  let : Fact ν.IsRegular := ⟨Cardinal.isRegular_succ (le_max_right _ _)⟩
  have hρν : ρ ≤ ν := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (Order.le_succ _))
  have hμν : μ ≤ ν := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (Order.le_succ _))
  obtain ⟨hTests, hSat, hBound⟩ := hS.boundedNativeGenerators_continuousPresheaves.{w, u, v}
    ρ κ hκ G hG hleft hright hI hJ native hC hW ν hρν (H false) (hH false) hJ'
    (fun a ↦ ⟨isCardinalPresentable_monotone _ hμν _ (hL false a),
      isCardinalPresentable_monotone _ hμν _ (hR false a)⟩)
  have hReflect := hS.reflects_nativeEnrichedTrivialCofibrations_continuousPresheaves.{w, v, u}
    ρ κ hκ G hG hleft hright hI hJ native hC hW
  have hPreserve : trivialCofibrations (EnrichedCat.{w, u, w} S) ≤
      (letI := generated; (trivialCofibrations M).inverseImage L) :=
    fun _ _ f hf ↦ (core.imageModelStructure_map_iff μ hμ H hH hL hR hI' hJ' f).2.2.2.1.2 hf
  have hWeak : (letI := generated; weakEquivalences M) ≤ (letI := native; weakEquivalences M) := by
    intro X Y f hf
    rw [hW]
    exact hS.imageModelStructure_weakEquivalences_le_enrichedWeakEquivalences_continuousPresheaves.{w, u, v}
      ρ κ hκ G hG hleft hright hI hJ core μ hμ H hH hL hR hI' hJ' f hf
  exact isHomotopyLimit_of_injectiveFibrancyComparison generated native hWeak
    (fun hQ ↦ core.isInjectivelyFibrant_of_boundedNativeGenerators generated native ν
      (hμ.trans hμν) _ hSat hBound hReflect hPreserve hQ) hc

end HigherToposTheory.EnrichedModel
