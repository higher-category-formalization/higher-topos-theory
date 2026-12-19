module

import HigherToposTheory
import Mathlib.CategoryTheory.Monoidal.Closed.Types

open CategoryTheory MonoidalCategory HigherToposTheory Opposite

example : List Lean.Name := [
  ``tensorRightAdjunctionOfMonoidalOpposite,
  ``tensorRightAdjunctionOfMonoidalOpposite_homEquiv,
  ``monoidalClosed_iff_tensorLeft_isLeftAdjoint,
  ``monoidalClosed_mop_iff_tensorRight_isLeftAdjoint]

-- Choose the function object explicitly so its carrier can be evaluated from a module.
local instance (priority := high) : MonoidalClosed (Type 0) where
  closed X := ⟨coyoneda.obj (Opposite.op X), Types.tensorProductAdjunction X⟩

private def boolRightAdj : tensorRight (Bool : Type) ⊣ ihom (Bool : Type) :=
  (Types.tensorProductAdjunction Bool).ofNatIsoLeft
    (BraidedCategory.tensorLeftIsoTensorRight Bool)

example : (selfEnrichmentCotensorPresheaf (Bool : Type) (Fin 3 : Type)).IsRepresentable := by
  have h : ∀ a : Type, (tensorRight a).IsLeftAdjoint := fun a ↦
    ((Types.tensorProductAdjunction a).ofNatIsoLeft
      (BraidedCategory.tensorLeftIsoTensorRight a)).isLeftAdjoint
  exact selfEnrichment_cotensored_iff.mpr h Bool (Fin 3)

example (f : Bool ⟶ (Bool ⟶ Bool)) :
    let g : Bool ⟶ (Bool ⟶ Bool) :=
      (selfEnrichmentCotensorIso boolRightAdj Bool).hom.app (op (Bool : Type)) f
    g true false = f false true := by
  have h := selfEnrichmentCotensorIso_uncurry boolRightAdj (homOfElement f)
  exact congrArg (fun g : ((Bool : Type) ⊗ ((PUnit : Type) ⊗ Bool)) ⟶ Bool ↦
    g (false, (PUnit.unit, true))) h

private def gatedIndex : (Fin 3 : Type) ⊗ (Bool : Type) ⟶ Nat :=
  ↾ fun p ↦ if p.2 then p.1.val else 0

/-- Currying the tensor comparison keeps the Boolean parameter in the right-hand
position and the finite index in the left-hand position. -/
example :
    let g : Bool ⟶ (Fin 3 ⟶ Nat) :=
      (selfEnrichmentTensorIso (Fin 3 : Type) (Bool : Type)).hom.app Nat gatedIndex
    g true 2 = 2 := by
  have h := selfEnrichmentTensorIso_uncurry (homOfElement gatedIndex)
  exact congrArg (fun g : ((Fin 3 : Type) ⊗ (Bool ⊗ (PUnit : Type))) ⟶ Nat ↦
    g (2, (true, PUnit.unit))) h

noncomputable section

local instance : MonoidalClosed (Type 0)ᴹᵒᵖ :=
  closedMonoidalOppositeOfRightClosure (Type 0) (fun a ↦
    ((Types.tensorProductAdjunction a).ofNatIsoLeft
      (BraidedCategory.tensorLeftIsoTensorRight a)).isLeftAdjoint)

/-- The translated closure instance gives the actual tensor comparison
for two different objects of the monoidal opposite. -/
example :
    Nonempty
      (ihom (MonoidalOpposite.mop (Fin 3 : Type) ⊗ MonoidalOpposite.mop (Bool : Type)) ≅
        ihom (MonoidalOpposite.mop (Fin 3 : Type)) ⋙ ihom (MonoidalOpposite.mop (Bool : Type))) :=
  ⟨selfEnrichmentTensorIso _ _⟩
