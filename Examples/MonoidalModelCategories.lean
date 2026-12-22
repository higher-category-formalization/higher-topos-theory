module

import HigherToposTheory.Chapter1.EnrichedModelCategories
import HigherToposTheory.Chapter3.SquareZeroCofibrancyModel
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-! The Kan–Quillen model category as a monoidal model category enriched over itself, and a
model structure on sets with the weak unit condition whose unit is not cofibrant. -/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open scoped Simplicial MonoidalClosed

namespace HigherToposTheory.Examples.MonoidalModelCategories

section KanQuillen

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory
local instance : IsMonoidalModelCategory SSet.{0} := kanQuillen_isMonoidalModelCategory

/-- The product of the boundary of the interval with an inner horn, for the functor on the
product category. The source is the pushout of the two cylinders. -/
example :
    let F : SSet.{0} × SSet.{0} ⥤ SSet.{0} := Functor.uncurry.obj (curriedTensor SSet.{0})
    let m := pushoutProductMap F (SSet.boundary.{0} 1).ι (SSet.horn.{0} 2 1).ι
    (Cofibration m ∧ WeakEquivalence m) ∧
      pushout.inl _ _ ≫ m = (Δ[1] : SSet.{0}) ◁ (SSet.horn.{0} 2 1).ι := by
  intro F m
  have hF : IsLeftQuillenProductBifunctor.{0} F :=
    (isLeftQuillenBifunctor_iff_uncurry _).1 IsMonoidalModelCategory.tensor
  refine ⟨hF.trivialCofibration _ _ ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)
    ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)
    (.inr ((weakEquivalence_iff _).2
      ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
        (SSet.anodyneExtensions.horn_ι (1 : Fin 3))).2)), ?_⟩
  refine (inl_pushoutProductMap F _ _).trans ?_
  change (𝟙 (Δ[1] : SSet.{0}) ▷ _) ≫ _ = _
  rw [id_whiskerRight]
  exact Category.id_comp _

/-- Simplicial sets are a simplicial model category, with the internal homs as mapping
spaces. The model condition comes from the monoidal model structure. -/
example : IsSimplicialModelCategory.{0} SSet.{0} :=
  isEnrichedModelCategory_iff_isSimplicialModelCategory.1 isEnrichedModelCategory_self

end KanQuillen

section Unit

private instance :
    IsWeakFactorizationSystem (isomorphisms (Type 0)) (⊤ : MorphismProperty (Type 0)) :=
  have : HasFactorization (isomorphisms (Type 0)) (⊤ : MorphismProperty (Type 0)) :=
    ⟨fun {X _} f ↦ ⟨⟨X, 𝟙 X, f, Category.id_comp f, inferInstanceAs (IsIso (𝟙 X)), trivial⟩⟩⟩
  have : (⊤ : MorphismProperty (Type 0)).IsStableUnderRetracts := ⟨fun _ _ ↦ trivial⟩
  .mk' _ _ fun i _ (_ : IsIso i) _ ↦ inferInstance

/-- Sets with all maps as weak equivalences and fibrations, and isomorphisms as cofibrations. -/
local instance : ModelCategory (Type 0) :=
  SquareZeroCofibrancy.modelFromWFS (Type 0) (isomorphisms _) ⊤

private theorem cofibration_iff_isIso {X Y : Type 0} (f : X ⟶ Y) : Cofibration f ↔ IsIso f :=
  cofibration_iff f

private theorem weakEquivalence_all {X Y : Type 0} (f : X ⟶ Y) : WeakEquivalence f :=
  (weakEquivalence_iff f).2 trivial

private theorem pushoutProduct : PushoutProductModelAxiom (curriedTensor (Type 0)) := by
  intro X Y K L i j P hi _
  have : IsIso i := (cofibration_iff_isIso i).1 hi
  have : IsIso ((curriedTensor (Type 0)).map i |>.app K) := inferInstance
  have : IsIso P.inr := P.isPushout.isIso_inr_of_isIso
  have h : IsIso (P.inr ≫ P.ι) := by rw [P.inr_ι]; infer_instance
  have hP : Cofibration P.ι := (cofibration_iff_isIso _).2 ((isIso_comp_left_iff _ _).1 h)
  exact ⟨hP, fun _ ↦ (mem_trivialCofibrations_iff _).2 ⟨hP, weakEquivalence_all _⟩⟩

/-- The Cartesian product of sets satisfies conditions (i) and (iii) of a monoidal model
category and the weak unit condition for this model structure, but the unit is not cofibrant. So
the weak condition is strictly weaker than condition (ii). -/
example :
    IsLeftQuillenBifunctor (curriedTensor (Type 0)) ∧
      (∀ a : Type 0, (tensorLeft a).IsLeftAdjoint ∧ (tensorRight a).IsLeftAdjoint) ∧
      MonoidalUnitAxiom (Type 0) ∧ ¬ IsCofibrant (𝟙_ (Type 0)) := by
  have hl (a : Type 0) : (tensorLeft a).IsLeftAdjoint := (ihom.adjunction a).isLeftAdjoint
  have hr (a : Type 0) : (tensorRight a).IsLeftAdjoint :=
    ((ihom.adjunction a).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight a)).isLeftAdjoint
  refine ⟨⟨fun a ↦ ?_, fun a ↦ ?_, pushoutProduct⟩, fun a ↦ ⟨hl a, hr a⟩,
    fun _ _ _ _ _ _ ↦ ⟨weakEquivalence_all _, weakEquivalence_all _⟩, fun h ↦ ?_⟩
  · have := hl a
    exact (Adjunction.ofIsLeftAdjoint (tensorLeft a)).leftAdjoint_preservesColimits
  · have := hr a
    exact (Adjunction.ofIsLeftAdjoint (tensorRight a)).leftAdjoint_preservesColimits
  · have : IsIso (initial.to (𝟙_ (Type 0))) :=
      (cofibration_iff_isIso _).1 ((isCofibrant_iff _).1 h)
    exact (Types.initialIso.hom (inv (initial.to (𝟙_ (Type 0))) PUnit.unit)).elim

end Unit

end HigherToposTheory.Examples.MonoidalModelCategories
