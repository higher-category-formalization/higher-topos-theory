module

public import HigherToposTheory.Chapter3.EnrichedModel.EnlargedEnrichedModelIntervalIndependence
public import HigherToposTheory.Chapter3.EnrichedModel.PresentableUniverseCartesianColimits
public import HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementCoreConstruction

/-! # Localized limits in the continuous-presheaf enlargement

The actual Cartesian enlargement of the enriching category supplies the
ordinary change of base. The model on its enriched categories is generated
from the original model on enriched categories.
-/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.WeakExponentialLimit HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.PresentableUniverseCore
open HigherToposTheory.PresentableUniverseCartesian HigherToposTheory.PresentableUniverseCartesianColimits

universe w u a

namespace HigherToposTheory.EnrichedModel

attribute [local instance] enrichedCategory
open scoped HigherToposTheory.PresentableUniverseCartesian.EnlargedInstances

variable {S : Type u} [Category.{w} S] [CartesianMonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S]
  (hS : IsExcellentModelCategory S)
  (ρ : Cardinal.{w}) [Fact ρ.IsRegular] [IsCardinalLocallyPresentable S ρ]

include hS in
/-- The enriched categories over the continuous-presheaf enlargement are
locally presentable at the enlarged size. -/
theorem isLocallyPresentable_enrichedContinuousPresheaves :
    IsLocallyPresentable.{max (w + 1) a}
      (EnrichedCat.{max (w + 1) a, (max (w + 1) a) + 1, max (w + 1) a}
        (isContinuous.{w, max (w + 1) a} S ρ).FullSubcategory) := by
  let V := (isContinuous.{w, max (w + 1) a} S ρ).FullSubcategory
  let := isLocallyPresentable_continuousPresheaves.{w, a} S ρ
  let (X : V) := preservesColimitsOfSize_tensorLeft.{w, a} S ρ hS.preservesColimits_tensorLeft X
  let (X : V) := preservesColimitsOfSize_tensorRight.{w, a} S ρ hS.preservesColimits_tensorLeft X
  exact EnrichedCocompleteness.locallyPresentable

variable [IsMonoidalModelCategory S] [(weakEquivalences S).IsMonoidal] [MonoidalClosed S]
  [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]

/-- The literal localized diagram of the original projectively fibrant
objects has a homotopy limit in the generated enriched-category model on
the continuous-presheaf enlargement. Its transported interval is a
cofibration followed by a weak equivalence in that model. The conclusion
also holds for every other localization interval in the same model. -/
theorem IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit_continuousPresheaves
    (𝒜 : Type a) [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
    (hA : IsCombinatorialModelCategory.{w} 𝒜) (hAe : IsEnrichedModelCategory S 𝒜)
    {A : Type w} [PartialOrder A] [OrderTop A] (C : A ⥤ EnrichedCat.{w, u, w} S)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E) (e : E ⟶ walkingIsomorphism S)
    (he : i ≫ e = walkingArrowToIsomorphism S)
    (hi : letI := hS.enrichedModel; Cofibration i) (hwe : letI := hS.enrichedModel; WeakEquivalence e)
    (hb : letI := hS.enrichedModel; letI := hS.hasColimitsOfSize_enrichedCat
      IsHomotopyColimit (topCocone C)) :
    let V := (isContinuous.{w, max (w + 1) a} S ρ).FullSubcategory
    let J := toContinuousPresheaves.{w, max (w + 1) a} S ρ
    let M := EnrichedCat.{max (w + 1) a, (max (w + 1) a) + 1, max (w + 1) a} V
    let L := changeBaseLift.{w, max (w + 1) a} J
    letI := hS.enrichedModel
    letI := hS.isLocallyPresentable_enrichedCat
    letI := isLocallyPresentable_continuousPresheaves.{w, a} S ρ
    letI := isLocallyPresentable_enrichedContinuousPresheaves.{w, u, a} hS ρ
    letI : HasLimitsOfSize.{max (w + 1) a, max (w + 1) a} M := hasLimitsOfSize_of_isLocallyPresentable
    letI : HasLimitsOfSize.{w, w} M := hasLimitsOfSizeShrink.{w, w, max (w + 1) a, max (w + 1) a} _
    letI := preservesColimitsOfSize_toContinuousPresheaves.{w, max (w + 1) a} S ρ
    letI : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
    letI := preservesColimit_empty_tensorLeft.{w, a} S ρ hS.preservesColimits_tensorLeft
    letI := preservesColimit_empty_tensorRight.{w, a} S ρ hS.preservesColimits_tensorLeft
    ∃ (core : SharedSmallCore.{w, max (w + 1) a} L)
      (κ : Cardinal.{w}) (_ : Fact κ.IsRegular) (hκ : core.rank ≤ κ)
      (G : Bool → MorphismProperty (EnrichedCat.{w, u, w} S))
      (hG : ∀ b, Small.{w} (G b).toSet)
      (hleft : ∀ b (g : (G b).toSet), IsCardinalPresentable g.1.left κ)
      (hright : ∀ b (g : (G b).toSet), IsCardinalPresentable g.1.right κ)
      (hI : (G true).rlp = trivialFibrations (EnrichedCat.{w, u, w} S))
      (hJ : (G false).rlp = fibrations (EnrichedCat.{w, u, w} S)),
      letI := core.imageModelStructure κ hκ G hG hleft hright hI hJ
      Cofibration (liftLocalizationInterval.{w, max (w + 1) a} J i) ∧
        WeakEquivalence (liftLocalizationEquivalence.{w, max (w + 1) a} J e) ∧
        IsHomotopyLimit (topCone (largeLocalizedDiagram.{w, max (w + 1) a} J hAe C hP
          (liftLocalizationInterval.{w, max (w + 1) a} J i))) ∧
        ∀ I : EnrichedLocalizationInterval.{max (w + 1) a, (max (w + 1) a) + 1} V,
          IsHomotopyLimit (topCone (largeLocalizedDiagram.{w, max (w + 1) a} J hAe C hP I.i)) := by
  let V := (isContinuous.{w, max (w + 1) a} S ρ).FullSubcategory
  let J := toContinuousPresheaves.{w, max (w + 1) a} S ρ
  let M := EnrichedCat.{max (w + 1) a, (max (w + 1) a) + 1, max (w + 1) a} V
  let L := changeBaseLift.{w, max (w + 1) a} J
  let := hS.enrichedModel
  let := hS.isLocallyPresentable
  let := hS.isLocallyPresentable_enrichedCat
  let := hS.preservesColimits_tensorLeft
  let := hS.preservesColimits_tensorRight
  let := isLocallyPresentable_continuousPresheaves.{w, a} S ρ
  let := isLocallyPresentable_enrichedContinuousPresheaves.{w, u, a} hS ρ
  let : HasLimitsOfSize.{max (w + 1) a, max (w + 1) a} M := hasLimitsOfSize_of_isLocallyPresentable
  let : HasLimitsOfSize.{w, w} M := hasLimitsOfSizeShrink.{w, w, max (w + 1) a, max (w + 1) a} _
  let := hasLimitsOfSize_continuousPresheaves.{w, a} S ρ
  let := preservesColimitsOfSize_toContinuousPresheaves.{w, max (w + 1) a} S ρ
  let := preservesLimitsOfSize_toContinuousPresheaves.{w, a} S ρ
  let : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  let := preservesColimit_empty_tensorLeft.{w, a} S ρ hS.preservesColimits_tensorLeft
  let := preservesColimit_empty_tensorRight.{w, a} S ρ hS.preservesColimits_tensorLeft
  let := preservesColimitsOfSize_tensorLeft.{w, a} S ρ hS.preservesColimits_tensorLeft
  let := preservesColimitsOfSize_tensorRight.{w, a} S ρ hS.preservesColimits_tensorLeft
  let core : SharedSmallCore.{w, max (w + 1) a} L := (sharedSmallCore.{w, a} S ρ).liftEnriched
  obtain ⟨κ, _, hκ, G, hG, hleft, hright, hI, hJ, hi', hwe', hlim⟩ :=
    hS.largeLocalizedDiagram_isHomotopyLimit_imageModel J core
      (fullyFaithful_toContinuousPresheaves S ρ) 𝒜 hA hAe C hP i e he hi hwe hb
  refine ⟨core, κ, inferInstance, hκ, G, hG, hleft, hright, hI, hJ, hi', hwe', hlim, ?_⟩
  let := core.imageModelStructure κ hκ G hG hleft hright hI hJ
  obtain ⟨_, hSmall, hCof, hTriv⟩ := core.imageModelStructure_generators κ hκ G hG hleft hright hI hJ
  let G' := fun b ↦ SharedSmallCore.imageGenerators.{w, max (w + 1) a} L (G b)
  let (b : Bool) : IsSmall.{max (w + 1) a} (G' b) := by
    have := hSmall b
    exact ⟨small_max_of_small.{w, max (w + 1) a}⟩
  have hI' : (G' true).rlp = trivialFibrations M := by
    rw [← rlp_weakSaturation.{max (w + 1) a}, ← hCof, cofibrations_rlp]
  have hJ' : (G' false).rlp = fibrations M := by
    rw [← rlp_weakSaturation.{max (w + 1) a}, ← hTriv, trivialCofibrations_rlp]
  let I₀ : EnrichedLocalizationInterval.{max (w + 1) a, (max (w + 1) a) + 1} V :=
    ⟨_, _, _, liftLocalizationInterval_comp_liftLocalizationEquivalence.{w, max (w + 1) a} J i e he,
      hi', hwe'⟩
  intro I
  exact (largeLocalizedDiagram_isHomotopyLimit_iff_interval_of_model.{w, max (w + 1) a}
    J hAe C hP hI' hJ' I₀ I).1 hlim

end HigherToposTheory.EnrichedModel
