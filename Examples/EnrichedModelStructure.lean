module

import HigherToposTheory.Chapter3.EnrichedModel.EnrichedHomHomotopyLimitRecognition
import HigherToposTheory.Chapter3.EnrichedModel.FilteredStageCofibrancy
import HigherToposTheory.Chapter1.TrivialModelStructure
import HigherToposTheory.Chapter1.WeakSaturationMinimality
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Presentable.Type

open CategoryTheory Category Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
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

/-- HTT Lemma A.3.5.9 for a named `V`: every `Fin 2`-filtered `Type`-enriched category has a
cofibrant resolution in the model structure of Proposition A.3.2.4. -/
example :
    ∃ M : ModelCategory (EnrichedCat.{0,1,0} (Type 0)), letI := M
      EnrichedFiltration.CofibrantResolutionsExist (Type 0) (Fin 2) := by
  obtain ⟨_, _, M, _, hcof, _⟩ :=
    exists_enrichedModelCategory generator ⊥ generates_cofibrations
      empty_generates_trivialCofibrations allCofibrant (fun P Q _ _ ↦ pushoutProduct_cofibration P Q)
      (fun P Q _ _ ↦ pushoutProduct_weak_left P Q)
      (fun P Q _ _ ↦ pushoutProduct_weak_right P Q)
  let := M
  exact ⟨M, FilteredResolution.cofibrantResolutionsExist generator hcof generates_cofibrations⟩

private abbrev neg : Bool ⟶ Bool := ↾Bool.not
private abbrev walkingBool : Enr (V := Type 0) := walkingArrow Bool
private abbrev flip : walkingBool ⟶ walkingBool := walkingArrowMap neg
private abbrev movingDiagram := ComposableArrows.mk₁ flip
private abbrev fromZero := coneOfDiagramInitial (Fin.isInitialZero 2) movingDiagram
private abbrev testedCone := fromZero.extend flip

private theorem flip_comp_flip : flip ≫ flip = 𝟙 _ := by
  change walkingArrowFunctor.map neg ≫ walkingArrowFunctor.map neg = _
  rw [← walkingArrowFunctor.map_comp]
  have h : neg ≫ neg = 𝟙 Bool := by
    ext b
    cases b <;> rfl
  rw [h, walkingArrowFunctor.map_id]
  rfl

private theorem testedCone_leg_zero : testedCone.π.app 0 = flip := by
  change flip ≫ movingDiagram.map ((Fin.isInitialZero 2).to 0) = flip
  rw [Subsingleton.elim ((Fin.isInitialZero 2).to 0) (𝟙 _), movingDiagram.map_id]
  exact comp_id flip

private theorem testedCone_leg_one : testedCone.π.app 1 = 𝟙 _ := by
  change flip ≫ movingDiagram.map ((Fin.isInitialZero 2).to 1) = _
  exact flip_comp_flip

/-- The diagram transition, the comparison leg at zero, and the supplied
functor each move the actual forward Hom element. The composite cone fixes
it at zero, moves it at one, and presents a homotopy limit. The criterion
recovers both the original Hom cones and the homotopy limit of the given cone. -/
example :
    ∃ M : ModelCategory (EnrichedCat.{0,1,0} (Type 0)), letI := M
      letI := hasLimitsOfShape_enrichedCat (J := Fin 2) (V := Type 0)
      IsHomotopyLimit (testedCone.extend flip) ∧ IsHomotopyLimit testedCone ∧
      IsHomotopyLimit (originalHomCone testedCone WalkingArrow.Obj.source WalkingArrow.Obj.target) ∧
      (movingDiagram.map ((Fin.isInitialZero 2).to 1)).map
        WalkingArrow.Obj.source WalkingArrow.Obj.target false = true ∧
      (testedCone.π.app 0).map WalkingArrow.Obj.source WalkingArrow.Obj.target false = true ∧
      flip.map WalkingArrow.Obj.source WalkingArrow.Obj.target false = true ∧
      ((testedCone.extend flip).π.app 0).map WalkingArrow.Obj.source WalkingArrow.Obj.target false =
        false ∧
      ((testedCone.extend flip).π.app 1).map WalkingArrow.Obj.source WalkingArrow.Obj.target false =
        true := by
  let := weakEquivalences_isMonoidal_of_pushoutProduct allCofibrant
    (fun P Q _ _ ↦ pushoutProduct_weak_left P Q)
    (fun P Q _ _ ↦ pushoutProduct_weak_right P Q)
  obtain ⟨hPresentable, hSmall, M, _, hcof, hweak, _, G, hGsmall, hG⟩ :=
    exists_enrichedModelCategory generator ⊥ generates_cofibrations
      empty_generates_trivialCofibrations allCofibrant (fun P Q _ _ ↦ pushoutProduct_cofibration P Q)
      (fun P Q _ _ ↦ pushoutProduct_weak_left P Q)
      (fun P Q _ _ ↦ pushoutProduct_weak_right P Q)
  let := M
  let := hasLimitsOfShape_enrichedCat (J := Fin 2) (V := Type 0)
  have hI : (sourceCofibrationGenerators generator).rlp =
      trivialFibrations (Enr (V := Type 0)) := by
    rw [← rlp_weakSaturation.{0}, ← hcof, cofibrations_rlp]
  have hG' : G.rlp = fibrations (Enr (V := Type 0)) := by
    rw [← rlp_weakSaturation.{0}, ← hG, trivialCofibrations_rlp]
  obtain ⟨R⟩ := exists_injectiveFibrantReplacement hI hG' movingDiagram
  have comparison_at_zero (c : Cone movingDiagram) :
      R.comparison c ≫ limit.π R.diagram 0 = c.π.app 0 ≫ R.hom.app 0 :=
    limit.lift_π _ _
  let : IsIso (limit.π R.diagram 0) :=
    (limit.isLimit R.diagram).isIso_π_app_of_isInitial 0 (Fin.isInitialZero 2)
  have hβα : IsHomotopyLimit (testedCone.extend flip) := by
    refine ⟨R, (weakEquivalence_iff _).2 ?_⟩
    apply ((weakEquivalences (Enr (V := Type 0))).cancel_right_of_respectsIso
      _ (limit.π R.diagram 0)).1
    rw [comparison_at_zero]
    change weakEquivalences _ ((flip ≫ testedCone.π.app 0) ≫ R.hom.app 0)
    rw [testedCone_leg_zero, flip_comp_flip, id_comp]
    exact R.weakEquivalence 0
  have hα : IsHomotopyLimit testedCone := by
    refine ⟨R, (weakEquivalence_iff _).2 ?_⟩
    apply ((weakEquivalences (Enr (V := Type 0))).cancel_right_of_respectsIso
      _ (limit.π R.diagram 0)).1
    rw [comparison_at_zero, testedCone_leg_zero]
    let : IsIso flip := ⟨flip, flip_comp_flip, flip_comp_flip⟩
    exact (weakEquivalences (Enr (V := Type 0))).comp_mem _ _
      ((weakEquivalences (Enr (V := Type 0))).of_isIso flip) (R.weakEquivalence 0)
  have recognition := isHomotopyLimit_iff_originalHomCones ⊥ generates_cofibrations
    empty_generates_trivialCofibrations hcof.symm hweak testedCone flip hβα
  have hHoms := recognition.1 hα
  exact ⟨M, hβα, recognition.2 hHoms, hHoms _ _, rfl, rfl, rfl, rfl, rfl⟩

end

end HigherToposTheory.EnrichedModel.ModelCheck
