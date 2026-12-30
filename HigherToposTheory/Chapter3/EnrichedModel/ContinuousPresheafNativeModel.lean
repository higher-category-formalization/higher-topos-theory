module

public import HigherToposTheory.Chapter3.EnrichedModel.ContinuousPresheafNativeWeakEquivalences
public import HigherToposTheory.Chapter3.EnrichedModel.GeneratedEnrichedCofibrations

import HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementReflection
import HigherToposTheory.Chapter3.EnrichedModel.ImageModelLocalization
import HigherToposTheory.Chapter3.EnrichedModel.SharedCoreModelExcellence

/-! # The native enriched model on the Cartesian continuous-presheaf enlargement -/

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
  (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : ρ ≤ κ)
  (G : Bool → MorphismProperty S) (hG : ∀ b, Small.{w} (G b).toSet)
  (hleft : ∀ b (g : (G b).toSet), IsCardinalPresentable g.val.left κ)
  (hright : ∀ b (g : (G b).toSet), IsCardinalPresentable g.val.right κ)
  (hI : (G true).rlp = trivialFibrations S) (hJ : (G false).rlp = fibrations S)

/-- The actual generated enriched model has the native enriched cofibrations
and the Dwyer–Kan weak equivalences computed over the generated Cartesian base. -/
theorem IsExcellentModelCategory.imageModelStructure_nativeClasses_continuousPresheaves :
    let V := (isContinuous.{w, max (w + 1) v} S ρ).FullSubcategory
    let F := toContinuousPresheaves.{w, max (w + 1) v} S ρ
    let M := EnrichedCat.{max (w + 1) v, (max (w + 1) v) + 1, max (w + 1) v} V
    let L := changeBaseLift.{w, max (w + 1) v} F
    letI := hS.isLocallyPresentable
    letI := hS.isLocallyPresentable_enrichedCat
    letI := hS.enrichedModel
    letI := isLocallyPresentable_continuousPresheaves.{w, v} S ρ
    letI := isLocallyPresentable_enrichedContinuousPresheaves.{w, u, v} hS ρ
    letI := (sharedSmallCore.{w, v} S ρ).imageModelStructure κ hκ G hG hleft hright hI hJ
    letI := imageModelStructure_weakEquivalences_isMonoidal ρ
      hS.weakEquivalences_isStableUnderFilteredColimits hS.preservesColimits_tensorLeft
      κ hκ G hG hleft hright hI hJ
    letI := preservesColimit_empty_tensorLeft.{w, v} S ρ hS.preservesColimits_tensorLeft
    letI := preservesColimit_empty_tensorRight.{w, v} S ρ hS.preservesColimits_tensorLeft
    ∀ (core : SharedSmallCore.{w, max (w + 1) v} L)
      (μ : Cardinal.{w}) [Fact μ.IsRegular] (hμ : core.rank ≤ μ)
      (H : Bool → MorphismProperty (EnrichedCat.{w, u, w} S))
      (hH : ∀ b, Small.{w} (H b).toSet)
      (hL : ∀ b (g : (H b).toSet), IsCardinalPresentable g.val.left μ)
      (hR : ∀ b (g : (H b).toSet), IsCardinalPresentable g.val.right μ)
      (hI' : (H true).rlp = trivialFibrations (EnrichedCat.{w, u, w} S))
      (hJ' : (H false).rlp = fibrations (EnrichedCat.{w, u, w} S)),
      letI := core.imageModelStructure μ hμ H hH hL hR hI' hJ'
      cofibrations M = enrichedCofibrations V ∧ weakEquivalences M = enrichedWeakEquivalences V := by
  dsimp only
  intro core μ _ hμ H hH hL hR hI' hJ'
  let V := (isContinuous.{w, max (w + 1) v} S ρ).FullSubcategory
  let F := toContinuousPresheaves.{w, max (w + 1) v} S ρ
  let M := EnrichedCat.{max (w + 1) v, (max (w + 1) v) + 1, max (w + 1) v} V
  let L := changeBaseLift.{w, max (w + 1) v} F
  let := hS.isLocallyPresentable
  let := hS.isLocallyPresentable_enrichedCat
  let := hS.enrichedModel
  let := isLocallyPresentable_continuousPresheaves.{w, v} S ρ
  let := isLocallyPresentable_enrichedContinuousPresheaves.{w, u, v} hS ρ
  let base := sharedSmallCore.{w, v} S ρ
  let := base.imageModelStructure κ hκ G hG hleft hright hI hJ
  let := core.imageModelStructure μ hμ H hH hL hR hI' hJ'
  let : PreservesColimitsOfSize.{w, w} F := base.preservesColimits
  let : PreservesLimit (Functor.empty.{0} S) F :=
    preservesLimit_toContinuousPresheaves.{w, max (w + 1) v} S ρ _
  let := hS.preservesColimits_tensorLeft
  let := hS.preservesColimits_tensorRight
  let (X : V) := preservesColimitsOfSize_tensorLeft.{w, v} S ρ hS.preservesColimits_tensorLeft X
  let (X : V) := preservesColimitsOfSize_tensorRight.{w, v} S ρ hS.preservesColimits_tensorLeft X
  let := preservesColimit_empty_tensorLeft.{w, v} S ρ hS.preservesColimits_tensorLeft
  let := preservesColimit_empty_tensorRight.{w, v} S ρ hS.preservesColimits_tensorLeft
  let : (weakEquivalences V).IsMonoidal :=
    imageModelStructure_weakEquivalences_isMonoidal ρ
      hS.weakEquivalences_isStableUnderFilteredColimits hS.preservesColimits_tensorLeft
      κ hκ G hG hleft hright hI hJ
  let (b : Bool) : IsSmall.{w} (G b) := ⟨hG b⟩
  let : IsSmall.{w} (H true) := ⟨hH true⟩
  have hSourceC : cofibrations S = weakSaturation.{w} (G true) := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, hI, trivialFibrations_llp]
  obtain ⟨_, _, hBaseC, hBaseJ⟩ :=
    base.imageModelStructure_generators κ hκ G hG hleft hright hI hJ
  have hCofMap : cofibrations S ≤ (cofibrations V).inverseImage F :=
    fun _ _ f hf ↦ (base.imageModelStructure_map_iff κ hκ G hG hleft hright hI hJ f).2.1.2 hf
  constructor
  · obtain ⟨I, A, B, i, hi⟩ := (isSmall_iff_eq_ofHoms.{w} (G true)).1 inferInstance
    have hMap : ofHoms (fun k ↦ F.map (i k)) = SharedSmallCore.imageGenerators.{w, max (w + 1) v} F (G true) := by
      ext X Y f
      change ofHoms (fun k ↦ F.map (i k)) f ↔ ofHoms (fun a : (G true).toSet ↦ F.map a.val.hom) f
      rw [ofHoms_iff, ofHoms_iff]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨⟨Arrow.mk (i k), hi ▸ ofHoms.mk k⟩, hk⟩
      · rintro ⟨a, ha⟩
        obtain ⟨k, hk⟩ := (ofHoms_iff i a.val.hom).1 (hi ▸ a.2)
        exact ⟨k, ha.trans (congrArg F.mapArrow.obj hk)⟩
    have hHsat : weakSaturation.{w} (H true) = enrichedCofibrations S := by
      rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, hI', trivialFibrations_llp,
        hS.enrichedModel_cofibrations]
    have hTriv : (SharedSmallCore.imageGenerators.{w, max (w + 1) v} L (H true)).rlp = (enrichedCells V).rlp :=
      SharedSmallCore.imageGenerators_rlp_eq_enrichedCells_rlp.{w, max (w + 1) v} F i (hi ▸ hSourceC.symm)
        (by
          rw [hMap, ← cofibrations_rlp]
          change (SharedSmallCore.imageGenerators.{w, max (w + 1) v} F (G true)).rlp =
            (SharedSmallCore.imageGenerators.{w, max (w + 1) v} F (G true)).rlp.llp.rlp
          rw [rlp_llp_rlp]) hCofMap (H true) hHsat
    change (SharedSmallCore.imageGenerators.{w, max (w + 1) v} L (H true)).rlp.llp = enrichedCofibrations V
    rw [hTriv, enrichedCofibrations]
  · refine le_antisymm
      (hS.imageModelStructure_weakEquivalences_le_enrichedWeakEquivalences_continuousPresheaves.{w, u, v}
        ρ κ hκ G hG hleft hright hI hJ core μ hμ H hH hL hR hI' hJ') ?_
    have hPreserve : weakEquivalences S ≤ (weakEquivalences V).inverseImage F :=
      base.imageModelStructure_preservesWeakEquivalences κ hκ G hG hleft hright hI hJ
    have hPreserve' {X Y : S} (f : X ⟶ Y) (hf : WeakEquivalence f) : WeakEquivalence (F.map f) :=
      (weakEquivalence_iff _).2 (hPreserve _ ((weakEquivalence_iff _).1 hf))
    have hReflect : (weakEquivalences V).inverseImage F ≤ weakEquivalences S :=
      fun _ _ f hf ↦ (base.imageModelStructure_map_iff κ hκ G hG hleft hright hI hJ f).1.1 hf
    have hCompare {X Y : EnrichedCat.{w, u, w} S} (f : X ⟶ Y) :
        enrichedWeakEquivalences V (L.map f) ↔ enrichedWeakEquivalences S f :=
      ⟨enrichedWeakEquivalences_of_changeBaseLift.{w, max (w + 1) v} F hPreserve'
        (base.imageModelStructure_localization_map_bijective κ hκ G hG hleft hright hI hJ) hReflect,
        enrichedWeakEquivalences_changeBaseLift.{w, max (w + 1) v} F hPreserve'⟩
    obtain ⟨ν, _, hμν, hpresentation⟩ :=
      base.enrichedWeakEquivalences_imagePresentation.{w, max (w + 1) v} hS (G true) (G false)
        hSourceC hBaseC hBaseJ hPreserve hCompare μ
    intro X Y f hf
    obtain ⟨K, _, _, ⟨p⟩⟩ := hpresentation (Arrow.mk f) hf
    let : Fact (Cardinal.lift.{max (w + 1) v, w} ν).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    let : Fact (Cardinal.lift.{max (w + 1) v, w} μ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    let : IsCardinalFiltered K (Cardinal.lift.{max (w + 1) v, w} μ) :=
      IsCardinalFiltered.of_le K (Cardinal.lift_le.2 hμν)
    have hStage (a : K) : weakEquivalences M (p.diag.obj a).hom := by
      obtain ⟨g, hg, ⟨iso⟩⟩ := p.prop_diag_obj a
      exact ((weakEquivalences M).arrow_iso_iff iso).1
        ((core.imageModelStructure_map_iff μ hμ H hH hL hR hI' hJ' g.hom).1.2
          (hS.enrichedModel_weakEquivalences ▸ hg))
    let closed := core.imageModelStructure_weakEquivalences_cardinalFiltered
      μ hμ H hH hL hR hI' hJ' K
    exact closed.condition _ _
      (Arrow.leftFunc.mapCocone p.cocone) (Arrow.rightFunc.mapCocone p.cocone)
      (isColimitOfPreserves Arrow.leftFunc p.isColimit)
      (isColimitOfPreserves Arrow.rightFunc p.isColimit)
      (Functor.whiskerLeft p.diag Arrow.leftToRight) hStage _ (fun a ↦ (p.cocone.ι.app a).w)

end HigherToposTheory.EnrichedModel
