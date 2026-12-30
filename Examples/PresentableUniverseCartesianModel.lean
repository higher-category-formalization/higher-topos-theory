module

import HigherToposTheory.Chapter3.EnrichedModel.PresentableUniverseCartesianModel
import HigherToposTheory.Chapter3.EnrichedModel.TrivialExcellentModelCategory
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-! A moving pushout-product witness for the generated enlargement of the trivial
model on small sets. The finite generating family is the one checked in
`Examples/SharedCoreTwoOutOfThree.lean`. -/

open CategoryTheory Functor Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedModel HigherToposTheory.PresentableUniverseCore
open HigherToposTheory.PresentableUniverseCartesian
open HigherToposTheory.PresentableUniverseCartesianModel

namespace HigherToposTheory.Examples.PresentableUniverseCartesianModel

noncomputable section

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

local instance : CartesianMonoidalCategory Enlarged :=
  cartesianMonoidalCategory_continuousPresheaves.{0, 0} (Type 0) κ

local instance : BraidedCategory Enlarged :=
  braidedCategory_continuousPresheaves.{0, 0} (Type 0) κ

private def J : Type 0 ⥤ Enlarged := toContinuousPresheaves (Type 0) κ

private theorem sourceA4 : IsLeftQuillenBifunctor (curriedTensor (Type 0)) :=
  isLeftQuillenBifunctor_tensor_trivial (Type 0)

private abbrev point : Unit ⟶ Bool := ↾fun _ ↦ false

/-- The square of the point inclusion is a cofibration in the generated enlargement.
Tensoring that inclusion with the identity on the two-element set in the
pushout-product gives a trivial cofibration. The point inclusion itself is
noninvertible. -/
theorem bool_pushoutProduct_witness :
    letI := actualModel
    Cofibration (Arrow.mk (J.map point) □ Arrow.mk (J.map point)).hom ∧
      trivialCofibrations Enlarged (Arrow.mk (J.map point) □ Arrow.mk (J.map (𝟙 Bool))).hom ∧
      ¬ WeakEquivalence (J.map point) := by
  let := actualModel
  have pp := pushoutProductModelAxiom_imageModelStructure.{0, 0} (Type 0) κ κ le_rfl
    genPair gen_small gen_left gen_right gen_trivialFibrations gen_fibrations sourceA4
  have hp := core.imageModelStructure_map_iff κ le_rfl genPair gen_small gen_left gen_right
    gen_trivialFibrations gen_fibrations point
  have hc : Cofibration (J.map point) := (cofibration_iff _).2 (hp.2.1.2 trivial)
  have hId := core.imageModelStructure_map_iff κ le_rfl genPair gen_small gen_left gen_right
    gen_trivialFibrations gen_fibrations (𝟙 Bool)
  have hi : Cofibration (J.map (𝟙 Bool)) := (cofibration_iff _).2 (hId.2.1.2 trivial)
  have hw : WeakEquivalence (J.map (𝟙 Bool)) :=
    (weakEquivalence_iff _).2 (hId.1.2 (inferInstanceAs (IsIso (𝟙 Bool))))
  refine ⟨(pp _ _ (.ofHasPushout _ _ _) hc hc).1,
    (pp _ _ (.ofHasPushout _ _ _) hc hi).2 (Or.inr hw), ?_⟩
  intro he
  have hIso : IsIso point := hp.1.1 ((weakEquivalence_iff _).1 he)
  obtain ⟨x, hx⟩ := ((isIso_iff_bijective point).1 hIso).2 true
  exact Bool.noConfusion hx

end

end HigherToposTheory.Examples.PresentableUniverseCartesianModel
