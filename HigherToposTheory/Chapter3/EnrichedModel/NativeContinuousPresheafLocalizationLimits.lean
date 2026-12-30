module

public import HigherToposTheory.Chapter3.EnrichedModel.ContinuousPresheafNativeModel

/-! # The localized top cone in the native enlarged enriched model -/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.WeakExponentialLimit HigherToposTheory.EnrichedFunctorCategory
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

variable [IsMonoidalModelCategory S] [MonoidalClosed S]
  [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S]

/-- HTT Corollary A.3.6.18 on the Cartesian continuous-presheaf enlargement.
The model witnessing the homotopy limit is the same generated enriched model,
now with its native classes. -/
theorem IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit_nativeContinuousPresheaves
    (𝒜 : Type v) [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
    (hA : IsCombinatorialModelCategory.{w} 𝒜) (hAe : IsEnrichedModelCategory S 𝒜)
    {A : Type w} [PartialOrder A] [OrderTop A] (C : A ⥤ EnrichedCat.{w, u, w} S)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E) (e : E ⟶ walkingIsomorphism S)
    (he : i ≫ e = walkingArrowToIsomorphism S)
    (hi : letI := hS.enrichedModel; Cofibration i) (hwe : letI := hS.enrichedModel; WeakEquivalence e)
    (hb : letI := hS.enrichedModel; letI := hS.hasColimitsOfSize_enrichedCat
      IsHomotopyColimit (topCocone C)) :
    let V := (isContinuous.{w, max (w + 1) v} S ρ).FullSubcategory
    let J := toContinuousPresheaves.{w, max (w + 1) v} S ρ
    let M := EnrichedCat.{max (w + 1) v, (max (w + 1) v) + 1, max (w + 1) v} V
    letI := hS.enrichedModel
    letI := hS.isLocallyPresentable_enrichedCat
    letI := isLocallyPresentable_continuousPresheaves.{w, v} S ρ
    letI := isLocallyPresentable_enrichedContinuousPresheaves.{w, u, v} hS ρ
    letI : HasLimitsOfSize.{max (w + 1) v, max (w + 1) v} M := hasLimitsOfSize_of_isLocallyPresentable
    letI : HasLimitsOfSize.{w, w} M := hasLimitsOfSizeShrink.{w, w, max (w + 1) v, max (w + 1) v} _
    letI := preservesColimitsOfSize_toContinuousPresheaves.{w, max (w + 1) v} S ρ
    letI : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
    letI := preservesColimit_empty_tensorLeft.{w, v} S ρ hS.preservesColimits_tensorLeft
    letI := preservesColimit_empty_tensorRight.{w, v} S ρ hS.preservesColimits_tensorLeft
    letI := hS.isLocallyPresentable
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular) (hκ : ρ ≤ κ)
      (G : Bool → MorphismProperty S) (hG : ∀ b, Small.{w} (G b).toSet)
      (hleft : ∀ b (g : (G b).toSet), IsCardinalPresentable g.val.left κ)
      (hright : ∀ b (g : (G b).toSet), IsCardinalPresentable g.val.right κ)
      (hI : (G true).rlp = trivialFibrations S) (hJ : (G false).rlp = fibrations S),
      letI := (sharedSmallCore.{w, v} S ρ).imageModelStructure κ hκ G hG hleft hright hI hJ
      letI := imageModelStructure_weakEquivalences_isMonoidal ρ
        hS.weakEquivalences_isStableUnderFilteredColimits hS.preservesColimits_tensorLeft
        κ hκ G hG hleft hright hI hJ
      ∃ native : ModelCategory M, letI := native
        cofibrations M = enrichedCofibrations V ∧ weakEquivalences M = enrichedWeakEquivalences V ∧
          Cofibration (liftLocalizationInterval.{w, max (w + 1) v} J i) ∧
          WeakEquivalence (liftLocalizationEquivalence.{w, max (w + 1) v} J e) ∧
          IsHomotopyLimit (topCone (largeLocalizedDiagram.{w, max (w + 1) v} J hAe C hP
            (liftLocalizationInterval.{w, max (w + 1) v} J i))) := by
  let := hS.isLocallyPresentable
  let := hS.isLocallyPresentable_enrichedCat
  let := hS.enrichedModel
  let := isLocallyPresentable_enrichedContinuousPresheaves.{w, u, v} hS ρ
  obtain ⟨I, X, Y, g, J, _, _, hI, _, hJ⟩ := hS.exists_generators
  let G : Bool → MorphismProperty S := fun b ↦ if b then ofHoms g else J
  have hG (b : Bool) : Small.{w} (G b).toSet := by
    cases b <;> dsimp [G] <;> infer_instance
  let (b : Bool) := hG b
  let ep : (Σ b, (G b).toSet) × Bool → S := fun x ↦
    if x.2 then x.1.2.val.left else x.1.2.val.right
  obtain ⟨τ, _, hτ⟩ := (ObjectProperty.ofObj ep).le_isCardinalPresentable.{w}
  let κ := Order.succ (max (max ρ τ) Cardinal.aleph0)
  let : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ (le_max_right _ _)⟩
  have hκ : ρ ≤ κ := (le_max_left _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
  have hτκ : τ ≤ κ := (le_max_right _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
  have hBound (x : (Σ b, (G b).toSet) × Bool) : IsCardinalPresentable (ep x) κ :=
    isCardinalPresentable_monotone _ hτκ _ (hτ _ ⟨x⟩)
  have hleft b (x : (G b).toSet) : IsCardinalPresentable x.val.left κ := hBound (⟨b, x⟩, true)
  have hright b (x : (G b).toSet) : IsCardinalPresentable x.val.right κ := hBound (⟨b, x⟩, false)
  have hI' : (G true).rlp = trivialFibrations S := by simpa [G] using hI
  have hJ' : (G false).rlp = fibrations S := by simpa [G] using hJ
  refine ⟨κ, inferInstance, hκ, G, hG, hleft, hright, hI', hJ', ?_⟩
  obtain ⟨core, μ, _, hμ, H, hH, hL, hR, hI'', hJ'', hi', he', hc, _⟩ :=
    hS.largeLocalizedDiagram_isHomotopyLimit_continuousPresheaves
      ρ 𝒜 hA hAe C hP i e he hi hwe hb
  obtain ⟨hC, hW⟩ := hS.imageModelStructure_nativeClasses_continuousPresheaves.{w, u, v}
    ρ κ hκ G hG hleft hright hI' hJ' core μ hμ H hH hL hR hI'' hJ''
  exact ⟨core.imageModelStructure μ hμ H hH hL hR hI'' hJ'', hC, hW, hi', he', hc⟩

end HigherToposTheory.EnrichedModel
