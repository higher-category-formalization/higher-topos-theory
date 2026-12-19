module

import HigherToposTheory.Chapter1.ClosedSelfEnrichment
import Mathlib.CategoryTheory.Monoidal.Closed.Types

open CategoryTheory MonoidalCategory HigherToposTheory

-- Choose the function object explicitly so its carrier can be evaluated from a module.
local instance (priority := high) : MonoidalClosed (Type 0) where
  closed X := ⟨coyoneda.obj (Opposite.op X), Types.tensorProductAdjunction X⟩

private def rightBoolAdj : tensorRight (Bool : Type) ⊣ ihom (Bool : Type) :=
  (Types.tensorProductAdjunction Bool).ofNatIsoLeft
    (BraidedCategory.tensorLeftIsoTensorRight Bool)

private def chooseSecond : (Bool : Type) ⊗ (Bool : Type) ⟶ Bool :=
  ↾ fun p ↦ p.2

/-- The tensor comparison into the iterated function object retains both inputs
and evaluates with the parameter in the right-hand position. -/
example :
    let g : Bool ⟶ (Bool ⟶ Bool) :=
      (selfEnrichmentTensorIso (Bool : Type) (Bool : Type)).hom.app Bool chooseSecond
    g true false = true := by
  have h := selfEnrichmentTensorIso_uncurry (homOfElement chooseSecond)
  exact congrArg (fun g : ((Bool : Type) ⊗ (Bool ⊗ (PUnit : Type))) ⟶ Bool ↦
    g (false, (true, PUnit.unit))) h

/-- The cotensor comparison transposes the two evaluations in the function object. -/
example (f : Bool ⟶ (Bool ⟶ Bool)) :
    let g : Bool ⟶ (Bool ⟶ Bool) :=
      (selfEnrichmentCotensorIso rightBoolAdj Bool).hom.app (Opposite.op (Bool : Type)) f
    g true false = f false true := by
  have h := selfEnrichmentCotensorIso_uncurry rightBoolAdj (homOfElement f)
  exact congrArg (fun g : ((Bool : Type) ⊗ ((PUnit : Type) ⊗ Bool)) ⟶ Bool ↦
    g (false, (PUnit.unit, true))) h

section OppositeClosure

local instance : MonoidalClosed (Type 0)ᴹᵒᵖ where
  closed a := by
    let e := MonoidalOpposite.unmopEquiv (Type 0)
    let adj := (Types.tensorProductAdjunction a.unmop).ofNatIsoLeft
      (BraidedCategory.tensorLeftIsoTensorRight a.unmop)
    exact ⟨_, (e.toAdjunction.comp (adj.comp e.symm.toAdjunction)).ofNatIsoLeft
      (MonoidalOpposite.tensorLeftIso a).symm⟩

/-- Transposing a map out of `Fin 3 ⊗ Bool` preserves both coordinates when
recovering the right tensor adjunction from the monoidal opposite. -/
example :
    let f : (Fin 3 : Type) ⊗ (Bool : Type) ⟶ Nat := ↾fun p ↦ if p.2 then p.1.val else 0
    let mate : Fin 3 ⟶ (Bool ⟶ Nat) := (tensorRightAdjunctionOfMonoidalOpposite Bool).homEquiv
      (Fin 3) Nat f
    mate 2 true = 2 ∧ mate 2 false = 0 := by
  dsimp only
  rw [tensorRightAdjunctionOfMonoidalOpposite_homEquiv]
  exact ⟨rfl, rfl⟩

end OppositeClosure
