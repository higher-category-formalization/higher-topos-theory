module

public import HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementReflection
public import HigherToposTheory.Chapter3.EnrichedModel.ContinuousPresheafWeakEquivalences
public import HigherToposTheory.Chapter3.EnrichedModel.ImageModelLocalization

/-! # Native enriched trivial cofibrations on old image arrows

For the universe comparison in HTT Corollary A.3.6.18, the generated ordinary
base model supplies both the preservation of trivial fibrations and the
localized Hom comparison. These give reflection for the native enriched left
classes on arrows in the image of the original enriched categories.
-/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel.SharedSmallCore

universe w v u u'

attribute [local instance] enrichedCategory

variable {S : Type u} {T : Type u'} [Category.{w} S] [Category.{max w v} T]
  [MonoidalCategory S] [MonoidalCategory T] [ModelCategory S]
  [(weakEquivalences S).IsMonoidal]
  [IsLocallyPresentable.{w} S] [HasColimitsOfSize.{max w v, max w v} T]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorLeft X)]
  [∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorRight X)]
  [ModelCategory (EnrichedCat.{w, u, w} S)]
  {J : S ⥤ T} [J.Monoidal] [PreservesLimit (Functor.empty.{0} S) J]

/-- With the generated ordinary target model, native enriched trivial cofibrations
reflect on original-image arrows. The two enriched models are specified by their
native cofibrations and weak equivalences. -/
theorem imageModelStructure_reflects_nativeEnrichedTrivialCofibrations
    (core : SharedSmallCore J) (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : core.rank ≤ κ)
    (G : Bool → MorphismProperty S) (hG : ∀ b, Small.{w} (G b).toSet)
    (hleft : ∀ b (g : (G b).toSet), IsCardinalPresentable g.1.left κ)
    (hright : ∀ b (g : (G b).toSet), IsCardinalPresentable g.1.right κ)
    (hI : (G true).rlp = trivialFibrations S) (hJ : (G false).rlp = fibrations S)
    (hMonoidal : letI := core.imageModelStructure κ hκ G hG hleft hright hI hJ
      (weakEquivalences T).IsMonoidal)
    (native : ModelCategory (EnrichedCat.{max w v, u', max w v} T))
    (hSourceC : cofibrations (EnrichedCat.{w, u, w} S) = enrichedCofibrations S)
    (hSourceW : weakEquivalences (EnrichedCat.{w, u, w} S) = enrichedWeakEquivalences S)
    (hTargetC : letI := core.imageModelStructure κ hκ G hG hleft hright hI hJ
      letI := native
      cofibrations (EnrichedCat.{max w v, u', max w v} T) = enrichedCofibrations T)
    (hTargetW : letI := core.imageModelStructure κ hκ G hG hleft hright hI hJ
      letI := hMonoidal
      letI := native
      weakEquivalences (EnrichedCat.{max w v, u', max w v} T) = enrichedWeakEquivalences T) :
    (letI := native;
      (trivialCofibrations (EnrichedCat.{max w v, u', max w v} T)).inverseImage
        (changeBaseLift.{w, v} J)) ≤ trivialCofibrations (EnrichedCat.{w, u, w} S) := by
  let := core.imageModelStructure κ hκ G hG hleft hright hI hJ
  let := hMonoidal
  have hPreserve {X Y : S} (g : X ⟶ Y) (hg : WeakEquivalence g) : WeakEquivalence (J.map g) :=
    (weakEquivalence_iff _).2 (core.imageModelStructure_preservesWeakEquivalences
      κ hκ G hG hleft hright hI hJ g ((weakEquivalence_iff _).1 hg))
  have hTriv : trivialFibrations S ≤ (trivialFibrations T).inverseImage J :=
    fun _ _ g hg ↦ (core.imageModelStructure_map_iff κ hκ G hG hleft hright hI hJ g).2.2.2.2.2 hg
  have hReflect : (weakEquivalences T).inverseImage J ≤ weakEquivalences S :=
    fun _ _ g hg ↦ (core.imageModelStructure_map_iff κ hκ G hG hleft hright hI hJ g).1.1 hg
  intro A B f hf
  refine ⟨hSourceC.symm ▸ enrichedCofibrations_of_changeBaseLift J
    (fullyFaithful_changeBaseLift J core.fullyFaithful) hTriv (hTargetC ▸ hf.1), ?_⟩
  rw [hSourceW]
  exact enrichedWeakEquivalences_of_changeBaseLift J hPreserve
    (core.imageModelStructure_localization_map_bijective κ hκ G hG hleft hright hI hJ)
    hReflect (hTargetW ▸ hf.2)

end HigherToposTheory.EnrichedModel.SharedSmallCore

namespace HigherToposTheory.EnrichedModel

universe w v u

open HigherToposTheory.PresentableUniverseCore HigherToposTheory.PresentableUniverseCartesian
  HigherToposTheory.PresentableUniverseCartesianColimits
open scoped HigherToposTheory.PresentableUniverseCartesian.EnlargedInstances
attribute [local instance] enrichedCategory

variable {S : Type u} [Category.{w} S] [CartesianMonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] (hS : IsExcellentModelCategory S)
  (ρ : Cardinal.{w}) [Fact ρ.IsRegular] [IsCardinalLocallyPresentable S ρ]

/-- The native trivial-cofibration reflection needed by the descended tests
holds for the canonical continuous-presheaf comparison. The target enriched
model enters through its two native classes. -/
theorem IsExcellentModelCategory.reflects_nativeEnrichedTrivialCofibrations_continuousPresheaves
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : ρ ≤ κ)
    (G : Bool → MorphismProperty S) (hG : ∀ b, Small.{w} (G b).toSet)
    (hleft : ∀ b (g : (G b).toSet), IsCardinalPresentable g.1.left κ)
    (hright : ∀ b (g : (G b).toSet), IsCardinalPresentable g.1.right κ)
    (hI : (G true).rlp = trivialFibrations S) (hJ : (G false).rlp = fibrations S)
    (native : ModelCategory (Enr (V := (isContinuous.{w, max (w + 1) v} S ρ).FullSubcategory)))
    (hTargetC : letI : IsLocallyPresentable.{w} S := ⟨ρ, inferInstance, inferInstance⟩
      letI := isLocallyPresentable_continuousPresheaves.{w, v} S ρ
      letI := (sharedSmallCore.{w, v} S ρ).imageModelStructure κ hκ G hG hleft hright hI hJ
      letI := preservesColimit_empty_tensorLeft.{w, v} S ρ hS.preservesColimits_tensorLeft
      letI := preservesColimit_empty_tensorRight.{w, v} S ρ hS.preservesColimits_tensorLeft
      letI := native
      let T := (isContinuous.{w, max (w + 1) v} S ρ).FullSubcategory
      cofibrations (Enr (V := T)) = enrichedCofibrations T)
    (hTargetW : letI : IsLocallyPresentable.{w} S := ⟨ρ, inferInstance, inferInstance⟩
      letI := isLocallyPresentable_continuousPresheaves.{w, v} S ρ
      letI := (sharedSmallCore.{w, v} S ρ).imageModelStructure κ hκ G hG hleft hright hI hJ
      letI := hS.weakEquivalences_isMonoidal
      letI := imageModelStructure_weakEquivalences_isMonoidal.{w, u, v} ρ
        hS.weakEquivalences_isStableUnderFilteredColimits hS.preservesColimits_tensorLeft
        κ hκ G hG hleft hright hI hJ
      letI := native
      let T := (isContinuous.{w, max (w + 1) v} S ρ).FullSubcategory
      weakEquivalences (Enr (V := T)) = enrichedWeakEquivalences T) :
    letI := hS.weakEquivalences_isMonoidal
    letI : ∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X) := fun X ↦ by
      let := hS.preservesColimits_tensorLeft X
      let := preservesSmallestColimits_of_preservesColimits (tensorLeft X)
      infer_instance
    letI : ∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X) := fun X ↦ by
      let := hS.preservesColimits_tensorRight X
      let := preservesSmallestColimits_of_preservesColimits (tensorRight X)
      infer_instance
    letI := hS.enrichedModel
    let T := (isContinuous.{w, max (w + 1) v} S ρ).FullSubcategory
    (letI := native; (trivialCofibrations (Enr (V := T))).inverseImage
      (changeBaseLift.{w, max (w + 1) v} (toContinuousPresheaves.{w, max (w + 1) v} S ρ))) ≤
      trivialCofibrations (EnrichedCat.{w, u, w} S) := by
  let : IsLocallyPresentable.{w} S := ⟨ρ, inferInstance, inferInstance⟩
  let := isLocallyPresentable_continuousPresheaves.{w, v} S ρ
  let := hS.weakEquivalences_isMonoidal
  let (X : S) : PreservesColimit (Functor.empty.{0} S) (tensorLeft X) := by
    let := hS.preservesColimits_tensorLeft X
    let := preservesSmallestColimits_of_preservesColimits (tensorLeft X)
    infer_instance
  let (X : S) : PreservesColimit (Functor.empty.{0} S) (tensorRight X) := by
    let := hS.preservesColimits_tensorRight X
    let := preservesSmallestColimits_of_preservesColimits (tensorRight X)
    infer_instance
  let := preservesColimit_empty_tensorLeft.{w, v} S ρ hS.preservesColimits_tensorLeft
  let := preservesColimit_empty_tensorRight.{w, v} S ρ hS.preservesColimits_tensorLeft
  let : PreservesLimit (Functor.empty.{0} S) (toContinuousPresheaves.{w, max (w + 1) v} S ρ) :=
    preservesLimit_toContinuousPresheaves.{w, max (w + 1) v} S ρ _
  let hMonoidal := imageModelStructure_weakEquivalences_isMonoidal.{w, u, v} ρ
    hS.weakEquivalences_isStableUnderFilteredColimits hS.preservesColimits_tensorLeft
    κ hκ G hG hleft hright hI hJ
  let := hS.enrichedModel
  exact (sharedSmallCore.{w, v} S ρ).imageModelStructure_reflects_nativeEnrichedTrivialCofibrations
    κ hκ G hG hleft hright hI hJ hMonoidal native
    hS.enrichedModel_cofibrations hS.enrichedModel_weakEquivalences hTargetC hTargetW

end HigherToposTheory.EnrichedModel
