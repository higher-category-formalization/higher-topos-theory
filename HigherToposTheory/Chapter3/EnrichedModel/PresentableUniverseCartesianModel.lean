module

public import HigherToposTheory.Chapter3.EnrichedModel.PresentableUniverseCartesianColimits
public import HigherToposTheory.Chapter3.EnrichedModel.SharedCoreModelExcellence

import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Constructions.WeaklyInitial

/-!
# The Cartesian pushout-product axiom for the generated enlargement

The ordinary comparison transports the source pushout-product to the pushout-product of
the two image arrows. The target tensor has right adjoints by its colimit preservation.
The pullback-hom lifting tests therefore extend the source tests through both weak
saturations of the image generators. This proves (A4) for the actual generated model
used in the universe enlargement for [HTT A.3.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=923).
-/

public section

open CategoryTheory CategoryTheory.Functor Limits MonoidalCategory HomotopicalAlgebra
open HigherToposTheory.PresentableUniverseCore
open HigherToposTheory.PresentableUniverseCartesian
open HigherToposTheory.PresentableUniverseCartesianColimits
open HigherToposTheory.EnrichedModel.SharedSmallCore

namespace HigherToposTheory.PresentableUniverseCartesianModel

universe w v u u'

noncomputable section

private def chosenPushoutProductIso {A B D : Type*} [Category* A] [Category* B]
    [Category* D] {F : A ⥤ B ⥤ D} {X Y : A} {K L : B} {i : X ⟶ Y} {j : K ⟶ L}
    (P Q : F.PushoutObjObj i j) : Arrow.mk P.ι ≅ Arrow.mk Q.ι := by
  refine Arrow.isoMk (P.isPushout.isoIsPushout _ _ Q.isPushout) (Iso.refl _) ?_
  apply P.hom_ext <;> simp

/-- A strong monoidal functor preserving pushouts takes each chosen tensor
pushout-product to a chosen tensor pushout-product of the image arrows. -/
def mapPushoutProductIso {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    [PreservesColimitsOfShape WalkingSpan F] {X Y K L : C} {i : X ⟶ Y} {j : K ⟶ L}
    (P : (curriedTensor C).PushoutObjObj i j)
    (Q : (curriedTensor D).PushoutObjObj (F.map i) (F.map j)) :
    Arrow.mk (F.map P.ι) ≅ Arrow.mk Q.ι := by
  let e := Functor.Monoidal.μIso F
  let Q' : (curriedTensor D).PushoutObjObj (F.map i) (F.map j) :=
    { pt := F.obj P.pt
      inl := (e Y K).hom ≫ F.map P.inl
      inr := (e X L).hom ≫ F.map P.inr
      isPushout := (F.map_isPushout P.isPushout).of_iso'
        (e X K) (e Y K) (e X L) (Iso.refl _)
        (Functor.LaxMonoidal.μ_natural_left F i K).symm
        (Functor.LaxMonoidal.μ_natural_right F X j).symm (by simp) (by simp)
      ι := F.map P.ι ≫ (e Y L).inv
      inl_ι := by
        rw [Category.assoc, ← F.map_comp_assoc, P.inl_ι]
        change Functor.LaxMonoidal.μ F Y K ≫ F.map (Y ◁ j) ≫ (e Y L).inv =
          F.obj Y ◁ F.map j
        rw [← Functor.LaxMonoidal.μ_natural_right_assoc]
        change (F.obj Y ◁ F.map j) ≫ (e Y L).hom ≫ (e Y L).inv = _
        rw [Iso.hom_inv_id, Category.comp_id]
      inr_ι := by
        rw [Category.assoc, ← F.map_comp_assoc, P.inr_ι]
        change Functor.LaxMonoidal.μ F X L ≫ F.map (i ▷ L) ≫ (e Y L).inv =
          F.map i ▷ F.obj L
        rw [← Functor.LaxMonoidal.μ_natural_left_assoc]
        change (F.map i ▷ F.obj L) ≫ (e Y L).hom ≫ (e Y L).inv = _
        rw [Iso.hom_inv_id, Category.comp_id] }
  have e' : Arrow.mk (F.map P.ι) ≅ Arrow.mk Q'.ι :=
    Arrow.isoMk' _ _ (Iso.refl _) (e Y L).symm (Category.id_comp _)
  exact e' ≪≫ chosenPushoutProductIso Q' Q

-- This is the weak-terminal comma-category argument used by the coend
-- adjunction in CoendQuillenBifunctor. It uses only the source presentation.
private theorem isLeftAdjoint_of_locallyPresentable {D : Type u'} [Category.{v} D]
    [IsLocallyPresentable.{v} D] (F : D ⥤ D) [PreservesColimitsOfSize.{v, v} F] :
    F.IsLeftAdjoint := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} D
  obtain ⟨S, _, hS⟩ := HasCardinalFilteredGenerator.exists_generator D κ
  apply +allowSynthFailures isLeftAdjoint_of_costructuredArrowTerminals
  intro Y
  let E := CostructuredArrow.pre S.ι F Y
  have : HasColimitsOfShape (CostructuredArrow (S.ι ⋙ F) Y) (CostructuredArrow F Y) :=
    hasColimitsOfShape_of_equivalence (equivSmallModel.{v} _).symm
  have hWeak (X : CostructuredArrow F Y) : Nonempty (X ⟶ colimit E) := by
    obtain ⟨I, _, _, ⟨p⟩⟩ := hS.exists_colimitsOfShape X.left
    let d := (p.toCostructuredArrow ⋙ CostructuredArrow.proj _ _).toCostructuredArrow
      (S.ι ⋙ F) Y (fun i ↦ F.map (p.ι.app i) ≫ X.hom) (by
        intro i j f
        change F.map (p.diag.map f) ≫ F.map (p.ι.app j) ≫ X.hom =
          F.map (p.ι.app i) ≫ X.hom
        rw [← Category.assoc, ← F.map_comp, p.cocone.w f])
    let c : Cocone (d ⋙ E) :=
      ⟨X, { app i := CostructuredArrow.homMk (p.ι.app i)
            naturality i j f := by
              ext
              exact (p.cocone.w f).trans (Category.comp_id _).symm }⟩
    have hc : IsColimit c := isColimitOfReflects (CostructuredArrow.proj F Y) p.isColimit
    exact ⟨hc.desc ((colimit.cocone E).whisker d)⟩
  let : LocallySmall.{v} (CostructuredArrow F Y)ᵒᵖ := CategoryTheory.locallySmall_self _
  have : HasInitial (CostructuredArrow F Y)ᵒᵖ :=
    hasInitial_of_weakly_initial_and_hasWideEqualizers.{v} (T := Opposite.op (colimit E))
      (fun X ↦ ⟨(hWeak X.unop).some.op⟩)
  exact hasTerminal_of_hasInitial_op

private theorem pushoutProduct_llp_of_weakSaturation
    {D : Type u'} [Category.{v} D] [HasPushouts D] [HasPullbacks D]
    [MonoidalCategory D] [MonoidalClosed D] [BraidedCategory D]
    (I J T : MorphismProperty D)
    (h : ∀ ⦃X Y K L : D⦄ (i : X ⟶ Y) (j : K ⟶ L), I i → J j → T.llp (i □ j).hom)
    {X Y K L : D} {i : X ⟶ Y} {j : K ⟶ L}
    (hi : weakSaturation.{v} I i) (hj : weakSaturation.{v} J j) :
    T.llp (i □ j).hom := by
  intro U V p hp
  apply MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_mk_iff'.2
  apply weakSaturation_le_llp_rlp I _ hi
  intro X' Y' i' hi'
  apply MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_mk_iff'.1
  apply MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_mk_iff.2
  apply weakSaturation_le_llp_rlp J _ hj
  intro K' L' j' hj'
  exact MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_mk_iff.1 (h i' j' hi' hj' p hp)

variable (C : Type u) [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [IsCardinalLocallyPresentable C κ] [ModelCategory C] [CartesianMonoidalCategory C]

private abbrev Target := (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory

variable [CartesianMonoidalCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
  [BraidedCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
  (ρ : Cardinal.{w}) [Fact ρ.IsRegular] (hρ : κ ≤ ρ)
  (G : Bool → MorphismProperty C) (hG : ∀ b, Small.{w} (G b).toSet)
  (hleft : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.left ρ)
  (hright : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.right ρ)
  (hI : (G true).rlp = trivialFibrations C) (hJ : (G false).rlp = fibrations C)

set_option maxHeartbeats 500000 in
/-- The shared core generates a model satisfying the pushout-product axiom
when the original Cartesian tensor is a left Quillen bifunctor. -/
theorem pushoutProductModelAxiom_imageModelStructure
    (hC : IsLeftQuillenBifunctor (curriedTensor C)) :
    letI : IsLocallyPresentable.{w} C := ⟨⟨κ, inferInstance, inferInstance⟩⟩
    letI : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    letI := isCardinalLocallyPresentable_continuousPresheaves.{w, v} C κ
    letI := (sharedSmallCore.{w, v} C κ).imageModelStructure ρ hρ G hG hleft hright hI hJ
    PushoutProductModelAxiom (curriedTensor (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory) := by
  let : IsLocallyPresentable.{w} C := ⟨⟨κ, inferInstance, inferInstance⟩⟩
  let : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let := isCardinalLocallyPresentable_continuousPresheaves.{w, v} C κ
  let D := Target.{w, v} C κ
  let F := toContinuousPresheaves.{w, max (w + 1) v} C κ
  let H := sharedSmallCore.{w, v} C κ
  let := H.imageModelStructure ρ hρ G hG hleft hright hI hJ
  obtain ⟨hD, _, hCof, hTriv⟩ := H.imageModelStructure_generators ρ hρ G hG hleft hright hI hJ
  let : IsLocallyPresentable.{max (w + 1) v} D := hD
  let : MonoidalClosed D := ⟨fun A ↦ by
    let := preservesColimits_curriedTensor_obj.{w, v} C κ hC.1 A
    let := isLeftAdjoint_of_locallyPresentable (tensorLeft A)
    exact Closed.mk _ (Adjunction.ofIsLeftAdjoint _)⟩
  let := H.preservesColimits
  let : PreservesColimitsOfShape WalkingSpan F :=
    preservesColimitsOfShape_of_equiv (AsSmall.equiv.{0, 0, w} (C := WalkingSpan)).symm F
  have hGenCof : G true ≤ cofibrations C := by
    rw [← trivialFibrations_llp, ← hI]
    exact MorphismProperty.le_llp_rlp _
  have hGenTriv : G false ≤ trivialCofibrations C := by
    rw [← fibrations_llp, ← hJ]
    exact MorphismProperty.le_llp_rlp _
  have hGen : ∀ b, G b ≤ cofibrations C := by
    intro b
    cases b
    · exact hGenTriv.trans inf_le_left
    · exact hGenCof
  have transfer (b c : Bool) {X Y K L : D} (i : X ⟶ Y) (j : K ⟶ L)
      (hi : imageGenerators.{w, max (w + 1) v} F (G b) i)
      (hj : imageGenerators.{w, max (w + 1) v} F (G c) j) :
      cofibrations D (i □ j).hom ∧
        ((b = false ∨ c = false) → trivialCofibrations D (i □ j).hom) := by
    rcases hi with ⟨a⟩
    rcases hj with ⟨d⟩
    let P := PushoutObjObj.ofHasPushout (curriedTensor C) a.1.hom d.1.hom
    let Q := PushoutObjObj.ofHasPushout (curriedTensor D) (F.map a.1.hom) (F.map d.1.hom)
    let e := mapPushoutProductIso F P Q
    obtain ⟨_, hc, _, ht, _⟩ := H.imageModelStructure_map_iff ρ hρ G hG hleft hright hI hJ P.ι
    obtain ⟨hP, hPt⟩ := hC.2.2 a.1.hom d.1.hom P
      ((cofibration_iff _).2 (hGen b _ a.2)) ((cofibration_iff _).2 (hGen c _ d.2))
    refine ⟨((cofibrations D).arrow_iso_iff e).1 (hc.2 ((cofibration_iff _).1 hP)), ?_⟩
    intro hb
    apply ((trivialCofibrations D).arrow_iso_iff e).1
    apply ht.2
    apply hPt
    rcases hb with rfl | rfl
    · exact Or.inl ((weakEquivalence_iff _).2 (hGenTriv _ a.2).2)
    · exact Or.inr ((weakEquivalence_iff _).2 (hGenTriv _ d.2).2)
  intro X Y K L i j P hi hj
  let Q := PushoutObjObj.ofHasPushout (curriedTensor D) i j
  let e := chosenPushoutProductIso Q P
  have hi' : weakSaturation.{max (w + 1) v} (imageGenerators.{w, max (w + 1) v} F (G true)) i :=
    hCof ▸ (cofibration_iff _).1 hi
  have hj' : weakSaturation.{max (w + 1) v} (imageGenerators.{w, max (w + 1) v} F (G true)) j :=
    hCof ▸ (cofibration_iff _).1 hj
  have hQ : cofibrations D Q.ι := by
    rw [← trivialFibrations_llp]
    exact pushoutProduct_llp_of_weakSaturation _ _ _
      (fun {_ _ _ _} f g hf hg ↦
        (trivialFibrations_llp (C := D)).symm ▸ (transfer true true f g hf hg).1)
      hi' hj'
  refine ⟨(cofibration_iff _).2 (((cofibrations D).arrow_iso_iff e).1 hQ), ?_⟩
  intro hw
  apply ((trivialCofibrations D).arrow_iso_iff e).1
  rw [← fibrations_llp]
  rcases hw with hw | hw
  · have hi'' : weakSaturation.{max (w + 1) v} (imageGenerators.{w, max (w + 1) v} F (G false)) i :=
      hTriv ▸ (mem_trivialCofibrations_iff _).2 ⟨hi, hw⟩
    exact pushoutProduct_llp_of_weakSaturation _ _ _
      (fun {_ _ _ _} f g hf hg ↦ (fibrations_llp (C := D)).symm ▸
        (transfer false true f g hf hg).2 (Or.inl rfl)) hi'' hj'
  · have hj'' : weakSaturation.{max (w + 1) v} (imageGenerators.{w, max (w + 1) v} F (G false)) j :=
      hTriv ▸ (mem_trivialCofibrations_iff _).2 ⟨hj, hw⟩
    exact pushoutProduct_llp_of_weakSaturation _ _ _
      (fun {_ _ _ _} f g hf hg ↦ (fibrations_llp (C := D)).symm ▸
        (transfer true false f g hf hg).2 (Or.inr rfl)) hi' hj''

/-- Axiom (A4) for the actual enlarged model on Cartesian continuous presheaves. -/
theorem isLeftQuillenBifunctor_imageModelStructure
    (hC : IsLeftQuillenBifunctor (curriedTensor C)) :
    letI : IsLocallyPresentable.{w} C := ⟨⟨κ, inferInstance, inferInstance⟩⟩
    letI : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    letI := isCardinalLocallyPresentable_continuousPresheaves.{w, v} C κ
    letI := (sharedSmallCore.{w, v} C κ).imageModelStructure ρ hρ G hG hleft hright hI hJ
    IsLeftQuillenBifunctor (curriedTensor (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory) := by
  let : IsLocallyPresentable.{w} C := ⟨⟨κ, inferInstance, inferInstance⟩⟩
  let : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let := isCardinalLocallyPresentable_continuousPresheaves.{w, v} C κ
  let := (sharedSmallCore.{w, v} C κ).imageModelStructure ρ hρ G hG hleft hright hI hJ
  exact isLeftQuillenBifunctor_curriedTensor_of_pushoutProduct.{w, v} C κ hC.1
    (pushoutProductModelAxiom_imageModelStructure.{w, v} C κ ρ hρ G hG hleft hright hI hJ hC)

end

end HigherToposTheory.PresentableUniverseCartesianModel
