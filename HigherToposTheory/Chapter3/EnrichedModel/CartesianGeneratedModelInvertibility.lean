module

public import HigherToposTheory.Chapter3.EnrichedModel.GeneratedModelInvertibility
public import HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementCoreConstruction
public import HigherToposTheory.Chapter3.EnrichedModel.SharedCoreFilteredDiagramDescent
public import HigherToposTheory.Chapter3.EnrichedModel.ExcellentModelCategory
public import HigherToposTheory.Chapter3.EnrichedModel.ChangeBaseLiftCofibrations
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-! # A5 for the Cartesian continuous-presheaf enlargement -/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  MorphismProperty
open HigherToposTheory.EnrichedModel HigherToposTheory.PresentableUniverseCore

namespace HigherToposTheory.PresentableUniverseCore

universe w v u

noncomputable section

attribute [local instance] enrichedCategory

variable (C : Type u) [Category.{w} C] [CartesianMonoidalCategory C] [SymmetricCategory C]
  [ModelCategory C] (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable C κ]
  [CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
  [(toContinuousPresheaves.{w, max (w + 1) v} C κ).Monoidal]
  (ρ : Cardinal.{w}) [Fact ρ.IsRegular] (hρ : κ ≤ ρ)
  (G : Bool → MorphismProperty C) (hG : ∀ b, Small.{w} (G b).toSet)
  (hleft : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.left ρ)
  (hright : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.right ρ)
  (hI : (G true).rlp = trivialFibrations C) (hJ : (G false).rlp = fibrations C)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The actual Cartesian continuous-presheaf model, with its specified A4
law and all objects cofibrant, has the left proper enriched model of
Proposition A.3.2.4 and satisfies the invertibility hypothesis. The monoidal
unit comparison supplies the terminal comparison used in the Hom proof. -/
theorem exists_enrichedModel_imageModelStructure_of_cartesian
    (hC : IsExcellentModelCategory C)
    (hA4 : letI : IsLocallyPresentable.{w} C := ⟨⟨κ, inferInstance, inferInstance⟩⟩
      letI : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      letI := isCardinalLocallyPresentable_continuousPresheaves.{w, v} C κ
      letI := (sharedSmallCore.{w, v} C κ).imageModelStructure ρ hρ G hG hleft hright hI hJ
      IsLeftQuillenBifunctor (curriedTensor (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory))
    (hAll : letI : IsLocallyPresentable.{w} C := ⟨⟨κ, inferInstance, inferInstance⟩⟩
      letI : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      letI := isCardinalLocallyPresentable_continuousPresheaves.{w, v} C κ
      letI := (sharedSmallCore.{w, v} C κ).imageModelStructure ρ hρ G hG hleft hright hI hJ
      ∀ X : (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory, IsCofibrant X) :
    letI : IsLocallyPresentable.{w} C := ⟨⟨κ, inferInstance, inferInstance⟩⟩
    letI : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    letI := isCardinalLocallyPresentable_continuousPresheaves.{w, v} C κ
    letI := (sharedSmallCore.{w, v} C κ).imageModelStructure ρ hρ G hG hleft hright hI hJ
    let D := (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory
    letI : ∀ X : D, PreservesColimit (Functor.empty.{0} D) (tensorLeft X) := fun X ↦ by
      let := hA4.1 X
      let : PreservesColimitsOfSize.{0, 0} (tensorLeft X) := preservesSmallestColimits_of_preservesColimits _
      infer_instance
    letI : ∀ X : D, PreservesColimit (Functor.empty.{0} D) (tensorRight X) := fun X ↦ by
      let := hA4.2.1 X
      let : PreservesColimitsOfSize.{0, 0} (tensorRight X) := preservesSmallestColimits_of_preservesColimits _
      infer_instance
    ∃ (hMonoidal : (weakEquivalences D).IsMonoidal), letI := hMonoidal
      ∃ M : ModelCategory (Enr (V := D)), letI := M
        IsLeftProper (Enr (V := D)) ∧
          cofibrations (Enr (V := D)) = enrichedCofibrations D ∧
          weakEquivalences (Enr (V := D)) = enrichedWeakEquivalences D ∧ EnrichedInvertibility (V := D) := by
  let : IsLocallyPresentable.{w} C := ⟨⟨κ, inferInstance, inferInstance⟩⟩
  let : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let := isCardinalLocallyPresentable_continuousPresheaves.{w, v} C κ
  let H := sharedSmallCore.{w, v} C κ
  let D := (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory
  let F := toContinuousPresheaves.{w, max (w + 1) v} C κ
  let := H.imageModelStructure ρ hρ G hG hleft hright hI hJ
  let : ∀ X : C, PreservesColimitsOfSize.{w, w} (tensorLeft X) := hC.preservesColimits_tensorLeft
  let : ∀ X : C, PreservesColimitsOfSize.{w, w} (tensorRight X) := hC.preservesColimits_tensorRight
  let : ∀ X : D, PreservesColimitsOfSize.{max (w + 1) v, max (w + 1) v} (tensorLeft X) := hA4.1
  let : ∀ X : D, PreservesColimitsOfSize.{max (w + 1) v, max (w + 1) v} (tensorRight X) := hA4.2.1
  let : ∀ X : C, PreservesColimit (Functor.empty.{0} C) (tensorLeft X) := fun X ↦ by
    let : PreservesColimitsOfSize.{0, 0} (tensorLeft X) := preservesSmallestColimits_of_preservesColimits _
    infer_instance
  let : ∀ X : C, PreservesColimit (Functor.empty.{0} C) (tensorRight X) := fun X ↦ by
    let : PreservesColimitsOfSize.{0, 0} (tensorRight X) := preservesSmallestColimits_of_preservesColimits _
    infer_instance
  let : ∀ X : D, PreservesColimit (Functor.empty.{0} D) (tensorLeft X) := fun X ↦ by
    let : PreservesColimitsOfSize.{0, 0} (tensorLeft X) := preservesSmallestColimits_of_preservesColimits _
    infer_instance
  let : ∀ X : D, PreservesColimit (Functor.empty.{0} D) (tensorRight X) := fun X ↦ by
    let : PreservesColimitsOfSize.{0, 0} (tensorRight X) := preservesSmallestColimits_of_preservesColimits _
    infer_instance
  have hPP (P Q : Arrow D) (hP : Cofibration P.hom) (hQ : Cofibration Q.hom) : Cofibration (P □ Q).hom :=
    (hA4.2.2 P.hom Q.hom (.ofHasPushout _ _ _) hP hQ).1
  have hPPLeft (P Q : Arrow D) (hP : Cofibration P.hom) (hQ : Cofibration Q.hom)
      (hw : WeakEquivalence P.hom) : WeakEquivalence (P □ Q).hom :=
    (weakEquivalence_iff _).2 ((hA4.2.2 P.hom Q.hom (.ofHasPushout _ _ _) hP hQ).2 (.inl hw)).2
  have hPPRight (P Q : Arrow D) (hP : Cofibration P.hom) (hQ : Cofibration Q.hom)
      (hw : WeakEquivalence Q.hom) : WeakEquivalence (P □ Q).hom :=
    (weakEquivalence_iff _).2 ((hA4.2.2 P.hom Q.hom (.ofHasPushout _ _ _) hP hQ).2 (.inr hw)).2
  let hMonoidal := weakEquivalences_isMonoidal_of_pushoutProduct hAll hPPLeft hPPRight
  let := hMonoidal
  obtain ⟨hD, hSmall, hCof, _⟩ := H.imageModelStructure_generators ρ hρ G hG hleft hright hI hJ
  let : IsLocallyPresentable.{max (w + 1) v} D := hD
  let := H.imageModelStructure_weakEquivalences_filtered ρ hρ G hG hleft hright hI hJ
    hC.weakEquivalences_isStableUnderFilteredColimits
  let I' := SharedSmallCore.imageGenerators.{w, max (w + 1) v} F (G true)
  let J' := SharedSmallCore.imageGenerators.{w, max (w + 1) v} F (G false)
  have hIsmall : IsSmall.{max (w + 1) v} I' := by
    let := hSmall true
    exact ⟨small_max_of_small.{w, max (w + 1) v}⟩
  let : IsSmall.{max (w + 1) v} J' := by
    let := hSmall false
    exact ⟨small_max_of_small.{w, max (w + 1) v}⟩
  obtain ⟨A₀, A, B, i, hi⟩ := (isSmall_iff_eq_ofHoms.{max (w + 1) v} I').1 hIsmall
  have hi' : weakSaturation.{max (w + 1) v} (ofHoms i) = cofibrations D := hi ▸ hCof.symm
  have hJ' : J'.rlp = fibrations D := rfl
  obtain ⟨hLoc, _, M, hProper, hGen, hWeak, _, _⟩ :=
    exists_enrichedModelCategory i J' hi' hJ' hAll hPP hPPLeft hPPRight
  let : ModelCategory (Enr (V := D)) := M
  let : IsLocallyPresentable.{max (w + 1) v} (Enr (V := D)) := hLoc
  have hEnrCof : cofibrations (Enr (V := D)) = enrichedCofibrations D :=
    hGen.trans (weakSaturation_eq_enrichedCofibrations i hi')
  let := hC.weakEquivalences_isMonoidal
  let := hC.allCofibrant (𝟙_ C)
  let := hC.enrichedModel
  let : PreservesColimitsOfSize.{w, w} F := H.preservesColimits
  let eC : ⊤_ C ≅ 𝟙_ C := terminalIsTerminal.uniqueUpToIso isTerminalTensorUnit
  let eD : 𝟙_ D ≅ ⊤_ D := isTerminalTensorUnit.uniqueUpToIso terminalIsTerminal
  let : PreservesLimit (Functor.empty.{0} C) F :=
    preservesTerminal_of_iso F (F.mapIso eC ≪≫ (Functor.Monoidal.εIso F).symm ≪≫ eD)
  obtain ⟨I, X, Y, k, J₀, _, hk, _, _, _⟩ := hC.exists_generators
  have hMapC : cofibrations (Enr (V := C)) ≤
      (cofibrations (Enr (V := D))).inverseImage (changeBaseLift.{w, max (w + 1) v} F) := by
    intro _ _ f hf
    change cofibrations (Enr (V := D)) ((changeBaseLift.{w, max (w + 1) v} F).map f)
    rw [hEnrCof]
    refine enrichedCofibrations_changeBaseLift.{w, max (w + 1) v} F k hk
      (fun g hg ↦ ?_) (hC.enrichedModel_cofibrations ▸ hf)
    exact (cofibration_iff _).2
      ((H.imageModelStructure_map_iff ρ hρ G hG hleft hright hI hJ g).2.1.2 ((cofibration_iff _).1 hg))
  have hInv : EnrichedInvertibility (V := D) := by
    intro C' f _ _
    exact H.imageModelStructure_enrichedInvertibility ρ hρ G hG hleft hright hI hJ hMonoidal
      hC.enrichedModel_weakEquivalences hWeak hC.enrichedModel_isLeftProper hProper hMapC
      hC.enrichedModel_enrichedInvertibility f
  exact ⟨hMonoidal, M, hProper, hEnrCof, hWeak, hInv⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The two target A2 laws complete the compatible excellent enlargement of
the source. The A4 tensor law makes initial inclusions monic, so the target
monomorphism law also gives the cofibrancy required by A.3.2.4. -/
theorem exists_compatibleModelEnlargement_imageModelStructure_of_cartesian
    (hC : IsExcellentModelCategory C) :
    letI : IsLocallyPresentable.{w} C := ⟨⟨κ, inferInstance, inferInstance⟩⟩
    letI : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    letI := isCardinalLocallyPresentable_continuousPresheaves.{w, v} C κ
    letI := (sharedSmallCore.{w, v} C κ).imageModelStructure ρ hρ G hG hleft hright hI hJ
    let D := (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory
    let F : C ⥤ D := toContinuousPresheaves.{w, max (w + 1) v} C κ
    letI : BraidedCategory D := .ofCartesianMonoidalCategory
    letI : SymmetricCategory D := CartesianMonoidalCategory.toSymmetricCategory
    IsLeftQuillenBifunctor (curriedTensor D) →
      monomorphisms D ≤ cofibrations D →
      (∀ K : Type (max (w + 1) v), (cofibrations D).IsStableUnderProductsOfShape K) →
      ∃ hD : IsExcellentModelCategory D,
        Nonempty (CompatibleModelEnlargement.{w, max (w + 1) v} hC hD F) := by
  let : IsLocallyPresentable.{w} C := ⟨⟨κ, inferInstance, inferInstance⟩⟩
  let : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let := isCardinalLocallyPresentable_continuousPresheaves.{w, v} C κ
  let H := sharedSmallCore.{w, v} C κ
  let D := (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory
  let F := toContinuousPresheaves.{w, max (w + 1) v} C κ
  let : BraidedCategory D := .ofCartesianMonoidalCategory
  let : SymmetricCategory D := CartesianMonoidalCategory.toSymmetricCategory
  let := H.imageModelStructure ρ hρ G hG hleft hright hI hJ
  change IsLeftQuillenBifunctor (curriedTensor D) → _
  intro hA4 hMono hProd
  let hLeft (X : D) : PreservesColimit (Functor.empty.{0} D) (tensorLeft X) := by
    let := hA4.1 X
    let : PreservesColimitsOfSize.{0, 0} (tensorLeft X) := preservesSmallestColimits_of_preservesColimits _
    infer_instance
  let hRight (X : D) : PreservesColimit (Functor.empty.{0} D) (tensorRight X) := by
    let := hA4.2.1 X
    let : PreservesColimitsOfSize.{0, 0} (tensorRight X) := preservesSmallestColimits_of_preservesColimits _
    infer_instance
  let : ∀ X : D, PreservesColimit (Functor.empty.{0} D) (tensorLeft X) := hLeft
  let : ∀ X : D, PreservesColimit (Functor.empty.{0} D) (tensorRight X) := hRight
  have hAll (X : D) : IsCofibrant X := by
    refine (isCofibrant_iff X).2 ((cofibration_iff _).2 (hMono _ ?_))
    constructor
    intro Y a b _
    let s : Y ⟶ (⊥_ D) ⊗ Y := lift a (𝟙 Y)
    have hs : s ≫ snd (⊥_ D) Y = 𝟙 Y := lift_snd ..
    let hInitial : IsInitial ((⊥_ D) ⊗ Y) := initialIsInitial.isInitialObj (tensorRight Y) _
    have he : snd (⊥_ D) Y ≫ a = snd (⊥_ D) Y ≫ b := hInitial.hom_ext _ _
    simpa only [← Category.assoc, hs, Category.id_comp] using congrArg (s ≫ ·) he
  obtain ⟨hMonoidal, M, _, hMCof, hMWeak, hInv⟩ :=
    exists_enrichedModel_imageModelStructure_of_cartesian C κ ρ hρ G hG hleft hright hI hJ hC hA4 hAll
  let := hMonoidal
  let := M
  obtain ⟨hLP, hSmall, hCof, hTriv⟩ := H.imageModelStructure_generators ρ hρ G hG hleft hright hI hJ
  let I' := SharedSmallCore.imageGenerators.{w, max (w + 1) v} F (G true)
  let J' := SharedSmallCore.imageGenerators.{w, max (w + 1) v} F (G false)
  have hISmall : IsSmall.{max (w + 1) v} I' := by
    let := hSmall true
    exact ⟨small_max_of_small.{w, max (w + 1) v}⟩
  have hJSmall : IsSmall.{max (w + 1) v} J' := by
    let := hSmall false
    exact ⟨small_max_of_small.{w, max (w + 1) v}⟩
  have hCofSource : cofibrations C = weakSaturation.{w} (G true) := by
    let : IsSmall.{w} (G true) := ⟨hG true⟩
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, hI, trivialFibrations_llp]
  have hTrivSource : trivialCofibrations C = weakSaturation.{w} (G false) := by
    let : IsSmall.{w} (G false) := ⟨hG false⟩
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, hJ, fibrations_llp]
  let hD : IsExcellentModelCategory D :=
    { isLocallyPresentable := hLP
      exists_cofibrationGenerators := ⟨I', hISmall, hCof⟩
      exists_trivialCofibrationGenerators := ⟨J', hJSmall, hTriv⟩
      monomorphisms_le_cofibrations := hMono
      cofibrations_isStableUnderProducts := hProd
      weakEquivalences_isStableUnderFilteredColimits :=
        H.imageModelStructure_weakEquivalences_filtered ρ hρ G hG hleft hright hI hJ
          hC.weakEquivalences_isStableUnderFilteredColimits
      isLeftQuillenBifunctor_tensor := hA4
      allCofibrant := hAll
      invertibility := ⟨hMonoidal, hLeft, hRight,
        (enrichedInvertibility_iff_invertibilityHypothesis hMCof hMWeak).1 hInv⟩ }
  refine ⟨hD, ⟨?_⟩⟩
  exact { core := H
          I₀ := G true
          I₀_small := ⟨hG true⟩
          J₀ := G false
          J₀_small := ⟨hG false⟩
          cofibrations_source := hCofSource
          cofibrations_target := hCof
          trivialCofibrations_source := hTrivSource
          trivialCofibrations_target := hTriv }

end

end HigherToposTheory.PresentableUniverseCore
