module

import HigherToposTheory.Chapter1.ModelCategoryAxioms
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Colimits

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory

namespace HigherToposTheory.Examples.ModelCategoryAxiomsMoving

private def collapse : (Bool : Type) ⟶ PUnit :=
  TypeCat.ofHom (fun _ ↦ PUnit.unit)

private def flip : (Bool : Type) ≅ Bool where
  hom := TypeCat.ofHom Bool.not
  inv := TypeCat.ofHom Bool.not
  hom_inv_id := by ext x; cases x <;> rfl
  inv_hom_id := by ext x; cases x <;> rfl

private def constantFalse : (Bool : Type) ⟶ Bool := TypeCat.ofHom (fun _ ↦ false)
private def constantTrue : (PUnit : Type) ⟶ Bool := TypeCat.ofHom (fun _ ↦ true)

theorem collapse_not_iso : ¬ IsIso collapse := by
  intro h
  let : IsIso collapse := h
  have hi : Function.Injective collapse :=
    (CategoryTheory.mono_iff_injective collapse).mp (inferInstance : Mono collapse)
  have hfalse : false = true := hi rfl
  cases hfalse

theorem cofibration_trivialFibration_moving :
    ∃ l : (PUnit : Type) ⟶ Bool,
      collapse ≫ l = constantFalse ∧ l ≫ flip.hom = constantTrue ∧ l PUnit.unit = false := by
  let := trivialModelStructure (Type 0)
  have printed := modelCategoryAxioms_of_modelCategory.{0, 1, 0, 0} (Type 0)
  have hi : cofibrations (Type 0) collapse := trivial
  have hp : trivialFibrations (Type 0) flip.hom := ⟨trivial, by
    change IsIso flip.hom
    infer_instance⟩
  let sq : CommSq constantFalse collapse flip.hom constantTrue := ⟨by ext x; rfl⟩
  obtain ⟨L⟩ := ((printed.liftCofibration collapse flip.hom hi hp).sq_hasLift sq).exists_lift
  refine ⟨L.l, L.fac_left, L.fac_right, ?_⟩
  have he := ConcreteCategory.congr_hom L.fac_left (false : Bool)
  change L.l PUnit.unit = false at he
  exact he

theorem trivialCofibration_fibration_moving :
    ∃ l : (Bool : Type) ⟶ Bool, flip.hom ≫ l = 𝟙 Bool ∧ l ≫ collapse = collapse ∧
      l false = true ∧ l true = false := by
  let := trivialModelStructure (Type 0)
  have printed := modelCategoryAxioms_of_modelCategory.{0, 1, 0, 0} (Type 0)
  have hi : trivialCofibrations (Type 0) flip.hom := ⟨trivial, by
    change IsIso flip.hom
    infer_instance⟩
  have hp : fibrations (Type 0) collapse := trivial
  let sq : CommSq (𝟙 Bool) flip.hom collapse collapse := ⟨by ext x⟩
  obtain ⟨L⟩ := ((printed.liftTrivialCofibration flip.hom collapse hi hp).sq_hasLift sq).exists_lift
  refine ⟨L.l, L.fac_left, L.fac_right, ?_, ?_⟩
  · have he := ConcreteCategory.congr_hom L.fac_left (true : Bool)
    change L.l false = true at he
    exact he
  · have he := ConcreteCategory.congr_hom L.fac_left (false : Bool)
    change L.l true = false at he
    exact he

end HigherToposTheory.Examples.ModelCategoryAxiomsMoving
