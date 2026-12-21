module

import HigherToposTheory.Chapter3.EnrichedModel.FullModel
import HigherToposTheory.Chapter1.TrivialModelStructure
import HigherToposTheory.Chapter1.WeakSaturationMinimality
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Presentable.Type

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory
open HigherToposTheory.EnrichedModel

namespace HigherToposTheory.EnrichedModel.ModelCheck

noncomputable section

attribute [local instance] enrichedCategory

local instance (Z : Type) : PreservesColimitsOfSize.{0,0} (tensorRight Z) where
  preservesColimitsOfShape := preservesColimitsOfShape_of_natIso
    (show tensorLeft Z ≅ tensorRight Z from
      NatIso.ofComponents (fun T => β_ Z T) (by intros; ext; rfl))

private def generatorDomain : Bool → Type
  | false => PEmpty
  | true => Bool

private def generator (b : Bool) : generatorDomain b ⟶ PUnit :=
  ↾fun _ => PUnit.unit

private theorem generator_rlp : (ofHoms generator).rlp = isomorphisms (Type 0) := by
  ext X Y p
  refine ⟨fun hp => (CategoryTheory.isIso_iff_bijective p).2 ⟨?_, ?_⟩,
    fun hp => by have : IsIso p := hp; exact rlp_of_isIso _ p⟩
  · intro x₀ x₁ h
    let f : Bool ⟶ X := ↾fun b => if b then x₁ else x₀
    let y : PUnit ⟶ Y := ↾fun _ => p x₀
    have lifting : HasLiftingProperty (generator true) p := hp _ ⟨true⟩
    have square : CommSq f (generator true) p y := ⟨by
      ext b
      change p (if b then x₁ else x₀) = p x₀
      cases b <;> simp [← h]⟩
    let _ : square.HasLift := lifting.sq_hasLift square
    have h₀ := ConcreteCategory.congr_hom square.fac_left false
    have h₁ := ConcreteCategory.congr_hom square.fac_left true
    change square.lift PUnit.unit = x₀ at h₀
    change square.lift PUnit.unit = x₁ at h₁
    exact h₀.symm.trans h₁
  · intro y
    let f : PEmpty ⟶ X := ↾PEmpty.elim
    let g : PUnit ⟶ Y := ↾fun _ => y
    have lifting : HasLiftingProperty (generator false) p := hp _ ⟨false⟩
    have square : CommSq f (generator false) p g := ⟨by ext x; exact x.elim⟩
    let _ : square.HasLift := lifting.sq_hasLift square
    exact ⟨square.lift PUnit.unit, ConcreteCategory.congr_hom square.fac_right PUnit.unit⟩

local instance : ModelCategory (Type 0) := trivialModelStructure (Type 0)

local instance : (weakEquivalences (Type 0)).IsStableUnderFilteredColimits.{0,0} := by
  change (isomorphisms _).IsStableUnderFilteredColimits
  infer_instance

private theorem generates_cofibrations :
    weakSaturation.{0} (ofHoms generator) = cofibrations (Type 0) := by
  rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, generator_rlp]
  ext X Y f
  exact ⟨fun _ => trivial, fun _ _ _ g hg => by have : IsIso g := hg; infer_instance⟩

local instance : IsSmall.{0} (⊥ : MorphismProperty (Type 0)) := by
  refine (isSmall_iff_eq_ofHoms _).2 ⟨PEmpty, fun _ => PUnit, fun _ => PUnit, fun _ => 𝟙 _, ?_⟩
  ext X Y f
  exact ⟨False.elim, fun h => by obtain ⟨i⟩ := h; exact i.elim⟩

private theorem empty_generates_trivialCofibrations :
    (⊥ : MorphismProperty (Type 0)).rlp = fibrations (Type 0) := by
  ext X Y f
  exact ⟨fun _ => trivial, fun _ _ _ _ hg => False.elim hg⟩

private theorem allCofibrant (X : Type) : IsCofibrant X :=
  trivialModelStructure_cofibration (Type 0) (initial.to X)

private theorem pushoutProduct_cofibration (P Q : Arrow (Type 0)) :
    Cofibration (P □ Q).hom :=
  trivialModelStructure_cofibration (Type 0) _

private theorem pushoutProduct_isIso_left (P Q : Arrow (Type 0)) [IsIso P.hom] :
    IsIso (P □ Q).hom := by
  let square := Functor.PushoutObjObj.ofHasPushout (curriedTensor (Type 0)) P.hom Q.hom
  have : IsIso square.inr := square.isPushout.isIso_inr_of_isIso
  have : IsIso (square.inr ≫ square.ι) := by rw [square.inr_ι]; infer_instance
  exact IsIso.of_isIso_comp_left square.inr square.ι

private theorem pushoutProduct_isIso_right (P Q : Arrow (Type 0)) [IsIso Q.hom] :
    IsIso (P □ Q).hom := by
  let square := Functor.PushoutObjObj.ofHasPushout (curriedTensor (Type 0)) P.hom Q.hom
  have : IsIso square.inl := square.isPushout.isIso_inl_of_isIso
  have : IsIso (square.inl ≫ square.ι) := by rw [square.inl_ι]; infer_instance
  exact IsIso.of_isIso_comp_left square.inl square.ι

private theorem pushoutProduct_weak_left (P Q : Arrow (Type 0)) (h : WeakEquivalence P.hom) :
    WeakEquivalence (P □ Q).hom :=
  have : IsIso P.hom := (trivialModelStructure_weakEquivalence_iff _ _).1 h
  (trivialModelStructure_weakEquivalence_iff _ _).2 (pushoutProduct_isIso_left P Q)

private theorem pushoutProduct_weak_right (P Q : Arrow (Type 0)) (h : WeakEquivalence Q.hom) :
    WeakEquivalence (P □ Q).hom :=
  have : IsIso Q.hom := (trivialModelStructure_weakEquivalence_iff _ _).1 h
  (trivialModelStructure_weakEquivalence_iff _ _).2 (pushoutProduct_isIso_right P Q)

/-- The assembled model promotes the actual enriched fold map to a cofibration.
The fold identifies the two distinct arrows of the original walking category.
It fails the weak-equivalence test on that original hom map. -/
example :
    ∃ M : ModelCategory (EnrichedCat.{0,1,0} (Type 0)), letI := M
      IsLeftProper (EnrichedCat.{0,1,0} (Type 0)) ∧
      Cofibration (walkingArrowMap (generator true)) ∧
      ¬ WeakEquivalence (walkingArrowMap (generator true)) ∧
      (walkingArrowMap (generator true)).map WalkingArrow.Obj.source WalkingArrow.Obj.target false =
        (walkingArrowMap (generator true)).map WalkingArrow.Obj.source WalkingArrow.Obj.target true := by
  obtain ⟨_, _, M, hproper, hcof, hweak, _, _⟩ :=
    exists_enrichedModelCategory generator ⊥ generates_cofibrations
      empty_generates_trivialCofibrations allCofibrant (fun P Q _ _ => pushoutProduct_cofibration P Q)
      (fun P Q _ _ => pushoutProduct_weak_left P Q)
      (fun P Q _ _ => pushoutProduct_weak_right P Q)
  refine ⟨M, hproper, (cofibration_iff _).2 ?_, ?_, rfl⟩
  · rw [hcof]
    exact le_weakSaturation _ _ ⟨some true⟩
  · intro h
    have hin := (weakEquivalence_iff _).1 h
    rw [hweak] at hin
    have hhom := hin.1 WalkingArrow.Obj.source WalkingArrow.Obj.target
    have hiso := (trivialModelStructure_weakEquivalence_iff _ _).1 hhom
    have hfalse : (false : Bool) = true :=
      ((CategoryTheory.isIso_iff_bijective _).1 hiso).1 (by rfl)
    cases hfalse

end

end HigherToposTheory.EnrichedModel.ModelCheck
