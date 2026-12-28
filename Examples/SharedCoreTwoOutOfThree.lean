module

import HigherToposTheory.Chapter3.EnrichedModel.SharedCoreFilteredDiagramDescent
import HigherToposTheory.Chapter3.EnrichedModel.NativeEnrichedTrivialCofibrationReflection
import HigherToposTheory.Chapter3.EnrichedModel.TrivialExcellentModelCategory
import HigherToposTheory.Chapter3.EnrichedModel.SharedCoreCofibrationProducts
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.Presentable.Type

/-! Agreement on all image arrows leaves a genuine mixed composable pair unchecked. -/

open CategoryTheory Limits MorphismProperty

namespace HigherToposTheory.Examples.SharedCoreTwoOutOfThree

private abbrev J : Type 0 ⥤ Type 1 := uliftFunctor.{1, 0}

/-- This property agrees with isomorphisms on every image arrow, and imposes
a different test when the source has no small model. -/
private def imageAgreement : MorphismProperty (Type 1) :=
  fun X _ f ↦ IsIso f ∨ ¬ Small.{0} X

private theorem agrees_on_images {X Y : Type 0} (f : X ⟶ Y) :
    imageAgreement (J.map f) ↔ IsIso f := by
  have hSmall : Small.{0} (J.obj X) := small_of_injective ULift.down_injective
  exact ⟨fun h ↦ h.elim (fun h ↦ let := h; isIso_of_reflects_iso f J)
    (fun h ↦ (h hSmall).elim), fun h ↦ .inl (let := h; inferInstance)⟩

private abbrev largeToPoint : Cardinal.{0} ⟶ ULift.{1} Unit := ↾fun _ ↦ ⟨()⟩
private abbrev pointToBool : ULift.{1} Unit ⟶ ULift.{1} Bool := ↾fun _ ↦ ⟨false⟩

private theorem pointToBool_notIso : ¬ IsIso pointToBool := by
  intro h
  obtain ⟨x, hx⟩ := (isIso_iff_bijective pointToBool).1 h |>.2 (ULift.up true)
  have hbad := congrArg ULift.down hx
  change false = true at hbad
  exact Bool.noConfusion hbad

/-- The arbitrary extension still fails cancellation for a composable pair
with a large first vertex, even though the second edge is in the image. -/
example : (∀ {X Y : Type 0} (f : X ⟶ Y), imageAgreement (J.map f) ↔ IsIso f) ∧
    imageAgreement largeToPoint ∧ imageAgreement (largeToPoint ≫ pointToBool) ∧
      ¬ imageAgreement pointToBool := by
  refine ⟨agrees_on_images, .inr not_small_cardinal.{0, 0},
    .inr not_small_cardinal.{0, 0}, ?_⟩
  rintro (h | h)
  · exact pointToBool_notIso h
  · exact h (small_of_injective ULift.down_injective)

open HomotopicalAlgebra
open HigherToposTheory.EnrichedModel HigherToposTheory.PresentableUniverseCore

private abbrev κ := Cardinal.aleph0.{0}

local instance : Fact κ.IsRegular := Cardinal.fact_isRegular_aleph0
local instance : Fact (Cardinal.lift.{1} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩

private abbrev generatorSource : Bool → Type 0
  | false => PEmpty
  | true => Bool

private abbrev gen (b : Bool) : generatorSource b ⟶ Unit := ↾fun _ ↦ ()
private abbrev cofibrationsGen : MorphismProperty (Type 0) := MorphismProperty.ofHoms gen
private abbrev genPair (b : Bool) : MorphismProperty (Type 0) :=
  if b then cofibrationsGen else ⊥

private theorem gen_detects_isIso {X Y : Type 0} (f : X ⟶ Y) :
    cofibrationsGen.rlp f ↔ IsIso f := by
  refine ⟨fun hf ↦ (isIso_iff_bijective f).2 ⟨?_, ?_⟩, fun hf A B j hj ↦ by infer_instance⟩
  · intro x y h
    let into : Bool ⟶ X := ↾fun b ↦ if b then y else x
    let out : Unit ⟶ Y := ↾fun _ ↦ f x
    have sq : CommSq into (gen true) f out := ⟨by ext b; cases b <;> first | rfl | exact h.symm⟩
    have hl := hf (gen true) (MorphismProperty.ofHoms.mk true)
    obtain ⟨m⟩ := (hl.sq_hasLift sq).exists_lift
    have hx := congrArg (fun p : Bool ⟶ X ↦ p false) m.fac_left
    have hy := congrArg (fun p : Bool ⟶ X ↦ p true) m.fac_left
    exact hx.symm.trans hy
  · intro y
    let into : PEmpty ⟶ X := ↾PEmpty.elim
    let out : Unit ⟶ Y := ↾fun _ ↦ y
    have sq : CommSq into (gen false) f out := ⟨by ext b; exact b.elim⟩
    have hl := hf (gen false) (MorphismProperty.ofHoms.mk false)
    obtain ⟨m⟩ := (hl.sq_hasLift sq).exists_lift
    exact ⟨m.l (), congrArg (fun p : Unit ⟶ Y ↦ p ()) m.fac_right⟩

private theorem gen_small (b : Bool) : Small.{0} (genPair b).toSet := by
  cases b
  · exact small_of_injective (f := fun _ : (genPair false).toSet ↦ ()) (fun a _ _ ↦ a.2.elim)
  · exact small_of_surjective
      (f := fun b : Bool ↦ (⟨Arrow.mk (gen b), ⟨b⟩⟩ : (genPair true).toSet))
      (by rintro ⟨⟨_, _, _⟩, ⟨b⟩⟩; exact ⟨b, rfl⟩)

private theorem gen_left (b : Bool) (a : (genPair b).toSet) :
    IsCardinalPresentable a.1.left κ := by
  cases b
  · exact a.2.elim
  · rcases a with ⟨⟨_, _, _⟩, ⟨b⟩⟩
    cases b
    · exact (Types.isCardinalPresentable_iff _).2 (hasCardinalLT_of_finite PEmpty _ le_rfl)
    · exact (Types.isCardinalPresentable_iff _).2 (hasCardinalLT_of_finite Bool _ le_rfl)

private theorem gen_right (b : Bool) (a : (genPair b).toSet) :
    IsCardinalPresentable a.1.right κ := by
  cases b
  · exact a.2.elim
  · rcases a with ⟨⟨_, _, _⟩, ⟨_⟩⟩
    exact (Types.isCardinalPresentable_iff _).2 (hasCardinalLT_of_finite Unit _ le_rfl)

private abbrev Enlarged := (isContinuous.{0, 1} (Type 0) κ).FullSubcategory

local instance : IsCardinalLocallyPresentable Enlarged (Cardinal.lift.{1} κ) :=
  isCardinalLocallyPresentable_continuousPresheaves.{0, 0} (Type 0) κ

private noncomputable abbrev core := sharedSmallCore.{0, 0} (Type 0) κ

local instance : ModelCategory (Type 0) := trivialModelStructure (Type 0)

private theorem gen_trivialFibrations : (genPair true).rlp = trivialFibrations (Type 0) := by
  ext X Y f
  change cofibrationsGen.rlp f ↔ True ∧ IsIso f
  simpa only [true_and] using gen_detects_isIso f

private theorem gen_fibrations : (genPair false).rlp = fibrations (Type 0) := by
  ext X Y f
  exact ⟨fun _ ↦ trivial, fun _ _ _ _ h ↦ h.elim⟩

@[instance_reducible]
private noncomputable def actualModel : ModelCategory Enlarged :=
  core.imageModelStructure κ le_rfl genPair gen_small gen_left gen_right
    gen_trivialFibrations gen_fibrations

/-- The trivial model on small sets produces an actual model on the enlarged
continuous presheaves with the specified image lifting classes. -/
example :
    letI := actualModel
    weakEquivalences Enlarged = core.imageWeakEquivalences κ le_rfl (genPair true) (genPair false)
      (gen_small false) (gen_left false) ∧
      fibrations Enlarged = (SharedSmallCore.imageGenerators
        (toContinuousPresheaves.{0, 1} (Type 0) κ) (genPair false)).rlp ∧
      trivialFibrations Enlarged = (SharedSmallCore.imageGenerators
        (toContinuousPresheaves.{0, 1} (Type 0) κ) (genPair true)).rlp :=
  ⟨rfl, rfl, (core.imageWeakEquivalences_modelTests κ le_rfl genPair gen_small gen_left gen_right
    gen_trivialFibrations gen_fibrations).2.2⟩

private abbrev point : Unit ⟶ Bool := ↾fun _ ↦ false
private noncomputable abbrev J' : Type 0 ⥤ Enlarged := toContinuousPresheaves (Type 0) κ

/-- The image of a point in the two-element set is a cofibration and
fibration, while it fails the weak-equivalence and both trivial-class tests
in the actual generated enlargement. -/
example :
    letI := actualModel
    cofibrations Enlarged (J'.map point) ∧ fibrations Enlarged (J'.map point) ∧
      ¬ weakEquivalences Enlarged (J'.map point) ∧
      ¬ trivialCofibrations Enlarged (J'.map point) ∧
      ¬ trivialFibrations Enlarged (J'.map point) := by
  let := actualModel
  obtain ⟨hw, hc, hf, ha, ht⟩ := core.imageModelStructure_map_iff κ le_rfl
    genPair gen_small gen_left gen_right gen_trivialFibrations gen_fibrations point
  have hn : ¬ weakEquivalences (Type 0) point := by
    intro hp
    have hp' : IsIso point := hp
    obtain ⟨x, hx⟩ := (isIso_iff_bijective point).1 hp' |>.2 true
    exact Bool.noConfusion hx
  exact ⟨hc.2 trivial, hf.2 trivial, fun h ↦ hn (hw.1 h),
    fun h ↦ hn (ha.1 h).2, fun h ↦ hn (ht.1 h).2⟩

/-- The finite-generator model has ordinary filtered-colimit closure in the
full enlarged universe, even though its generators come from small sets. -/
example :
    letI := actualModel
    (weakEquivalences Enlarged).IsStableUnderFilteredColimits.{1, 1} :=
  core.imageModelStructure_weakEquivalences_filtered_of_aleph0 κ le_rfl
    genPair gen_small gen_left gen_right gen_trivialFibrations gen_fibrations rfl

private abbrev productSource : Bool → Type
  | false => Unit
  | true => Bool

private abbrev productMap (b : Bool) : productSource b ⟶ Bool :=
  match b with
  | false => point
  | true => ↾Bool.not

local instance : HasLimitsOfSize.{0, 0} Enlarged := by
  let : IsLocallyPresentable.{1} Enlarged :=
    ⟨⟨Cardinal.lift.{1} κ, inferInstance, inferInstance⟩⟩
  let : HasLimitsOfSize.{1, 1} Enlarged := hasLimitsOfSize_of_isLocallyPresentable
  exact hasLimitsOfSizeShrink.{0, 0, 1, 1} _

/-- The product of a point inclusion and the transposition of the two-element
set is a cofibration in the actual enlarged category of continuous presheaves. -/
example :
    letI := actualModel
    cofibrations Enlarged (Limits.Pi.map (fun b ↦ J'.map (productMap b))) := by
  let := actualModel
  exact core.imageModelStructure_pi_map_cofibration κ le_rfl
    genPair gen_small gen_left gen_right gen_trivialFibrations gen_fibrations
    ⟨fun _ _ _ _ _ _ _ _ _ _ ↦ trivial⟩ productMap (fun _ ↦ trivial)

/-- The all-cofibrations criterion gives product closure for an index that
has no representative in the original universe. -/
example :
    letI := actualModel
    (cofibrations Enlarged).IsStableUnderProductsOfShape Cardinal.{0} ∧
      ¬ Small.{0} Cardinal.{0} :=
  ⟨core.imageModelStructure_cofibrations_isStableUnderProducts_of_all κ le_rfl
    genPair gen_small gen_left gen_right gen_trivialFibrations gen_fibrations rfl _,
    not_small_cardinal.{0, 0}⟩

/-- Finite-coordinate partial products miss the everywhere-true element
of the full countable product of two-point sets. -/
example : ¬ ∃ n : ℕ, ∀ k ≥ n, (fun _ : ℕ ↦ true) k = false := by
  rintro ⟨n, hn⟩
  exact Bool.noConfusion (hn n le_rfl)

private noncomputable abbrev uncountableRank := Order.succ κ

local instance : Fact uncountableRank.IsRegular := ⟨Cardinal.isRegular_succ le_rfl⟩

private theorem gen_left_uncountable (b : Bool) (a : (genPair b).toSet) :
    IsCardinalPresentable a.1.left uncountableRank := by
  have := gen_left b a
  exact isCardinalPresentable_of_le _ (Order.le_succ κ)

private theorem gen_right_uncountable (b : Bool) (a : (genPair b).toSet) :
    IsCardinalPresentable a.1.right uncountableRank := by
  have := gen_right b a
  exact isCardinalPresentable_of_le _ (Order.le_succ κ)

private theorem source_filtered :
    (weakEquivalences (Type 0)).IsStableUnderFilteredColimits.{0, 0} := by
  change (MorphismProperty.isomorphisms (Type 0)).IsStableUnderFilteredColimits.{0, 0}
  infer_instance

/-- Ordinary filtered colimits in the full enlarged universe preserve weak
equivalences even when the actual model uses an uncountable iteration rank. -/
example :
    letI := core.imageModelStructure uncountableRank (Order.le_succ κ) genPair gen_small
      gen_left_uncountable gen_right_uncountable gen_trivialFibrations gen_fibrations
    (weakEquivalences Enlarged).IsStableUnderFilteredColimits.{1, 1} :=
  core.imageModelStructure_weakEquivalences_filtered uncountableRank (Order.le_succ κ)
    genPair gen_small gen_left_uncountable gen_right_uncountable gen_trivialFibrations
    gen_fibrations source_filtered

section NativeReflection

noncomputable section

open CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.PresentableUniverseCartesian
open HigherToposTheory.PresentableUniverseCartesianColimits

attribute [local instance] enrichedCategory

local instance : (weakEquivalences (Type 0)).IsMonoidal :=
  weakEquivalences_isMonoidal_trivial (Type 0)

local instance : CartesianMonoidalCategory Enlarged :=
  cartesianMonoidalCategory_continuousPresheaves.{0, 0} (Type 0) κ

local instance : BraidedCategory Enlarged :=
  braidedCategory_continuousPresheaves.{0, 0} (Type 0) κ

private abbrev sourceExcellent := isExcellentModelCategory_trivial (Type 0)

local instance (X : Type 0) : PreservesColimit (Functor.empty.{0} (Type 0)) (tensorLeft X) :=
  have := sourceExcellent.preservesColimits_tensorLeft X
  inferInstance

local instance (X : Type 0) : PreservesColimit (Functor.empty.{0} (Type 0)) (tensorRight X) :=
  have := sourceExcellent.preservesColimits_tensorRight X
  inferInstance

private abbrev NativeEnriched := EnrichedCat.{1, 2, 1} Enlarged
private noncomputable abbrev continuousComparison := toContinuousPresheaves.{0, 1} (Type 0) κ

private theorem actualMonoidal : letI := actualModel; (weakEquivalences Enlarged).IsMonoidal :=
  imageModelStructure_weakEquivalences_isMonoidal.{0, 1, 0} κ source_filtered
    sourceExcellent.preservesColimits_tensorLeft κ le_rfl genPair gen_small gen_left gen_right
    gen_trivialFibrations gen_fibrations

/-- The image of the empty-to-point arrow in the actual Type enlargement cannot be a
native trivial cofibration. In the original localized category there is no source object
to witness essential surjectivity. -/
example (native : ModelCategory NativeEnriched)
    (hCof : letI := actualModel
      letI := preservesColimit_empty_tensorLeft.{0, 0} (Type 0) κ sourceExcellent.preservesColimits_tensorLeft
      letI := preservesColimit_empty_tensorRight.{0, 0} (Type 0) κ sourceExcellent.preservesColimits_tensorLeft
      letI := native
      cofibrations NativeEnriched = enrichedCofibrations Enlarged)
    (hWeak : letI := actualModel; letI := actualMonoidal; letI := native
      weakEquivalences NativeEnriched = enrichedWeakEquivalences Enlarged) :
    letI := native
    ¬ trivialCofibrations NativeEnriched
      ((changeBaseLift.{0, 1} continuousComparison).map (addObject (Type 0))) := by
  intro hf
  have hold := sourceExcellent.reflects_nativeEnrichedTrivialCofibrations_continuousPresheaves.{0, 0, 1}
    κ κ le_rfl genPair gen_small gen_left gen_right gen_trivialFibrations gen_fibrations
    native hCof hWeak (addObject (Type 0)) hf
  have hWeakOld : enrichedWeakEquivalences (Type 0) (addObject (Type 0)) :=
    sourceExcellent.enrichedModel_weakEquivalences ▸ hold.2
  obtain ⟨x, _⟩ := hWeakOld.2.mem_essImage
    (homotopyObject (homotopyBase (Type 0)) (C := EnrichedModel.point (Type 0)) PUnit.unit)
  exact PEmpty.elim (show PEmpty from x)

end

end NativeReflection

end HigherToposTheory.Examples.SharedCoreTwoOutOfThree
