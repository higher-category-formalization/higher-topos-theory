module

import HigherToposTheory.Chapter1.SmallObjectPresentableStep
import Mathlib.CategoryTheory.Presentable.Type

open CategoryTheory Limits SmallObject Cardinal

namespace HigherToposTheory.Examples.SmallObjectPresentableStep

private abbrev generator (_ : Unit) : Unit ⟶ Bool := ↾fun _ ↦ false

private abbrev target : Bool ⟶ Unit := ↾fun _ ↦ ()

private theorem square_injective :
    Function.Injective (fun square : FunctorObjIndex generator target ↦ square.t ()) := by
  rintro ⟨⟨⟩, top, bottom, _⟩ ⟨⟨⟩, top', bottom', _⟩ h
  have ht : top = top' := by
    ext x
    cases x
    exact h
  have hb : bottom = bottom' := by
    ext x
  subst top'
  subst bottom'
  rfl

private def chosenSquare : FunctorObjIndex generator target where
  i := ()
  t := ↾fun _ ↦ false
  b := ↾fun _ ↦ ()
  w := by ext

local instance : Fact (ℵ₀ : Cardinal.{0}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩

/-- A newly attached cell vertex lies outside the old Boolean object's image.
The actual attached object is still finitely presentable. -/
example : ¬ Function.Surjective (ιFunctorObj generator target) ∧
    IsCardinalPresentable (functorObj generator target) (ℵ₀ : Cardinal.{0}) := by
  constructor
  · let collapse : functorObj generator target ⟶ Bool :=
      pushout.desc (↾fun _ ↦ false) (Sigma.desc (fun _ ↦ 𝟙 Bool)) (by
        ext square x
        cases x
        simp)
    let newVertex := ((Sigma.ι _ chosenSquare) ≫ ρFunctorObj generator target) true
    have hnew : collapse newVertex = true := by
      change ((Sigma.ι _ chosenSquare ≫ ρFunctorObj generator target ≫ collapse) true) = true
      simp [collapse, ρFunctorObj]
    intro h
    obtain ⟨x, hx⟩ := h newVertex
    rw [← hx] at hnew
    have hfalse : collapse ((ιFunctorObj generator target) x) = false := by
      change ((ιFunctorObj generator target ≫ collapse) x) = false
      simp [collapse, ιFunctorObj]
    exact Bool.false_ne_true (hfalse.symm.trans hnew)
  · have finitePresentable (T : Type) [Finite T] : IsCardinalPresentable T (ℵ₀ : Cardinal.{0}) :=
      (Types.isCardinalPresentable_iff _).2 (hasCardinalLT_of_finite _ _ le_rfl)
    let : IsCardinalPresentable Bool (ℵ₀ : Cardinal.{0}) := finitePresentable Bool
    exact HigherToposTheory.isCardinalPresentable_smallObjectFunctorObj ℵ₀ generator target
      (fun _ ↦ finitePresentable Unit) (fun _ ↦ finitePresentable Bool)
      ((hasCardinalLT_of_finite Bool ℵ₀ le_rfl).of_injective _ square_injective)

end HigherToposTheory.Examples.SmallObjectPresentableStep
