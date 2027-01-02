module

import HigherToposTheory.Chapter3.EnrichedModel.EnrichedTensorProduct
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
Actual unit/braiding interchange on nonidentity Cartesian tensor factors.
Using different types detects unintended swaps; evaluating at arbitrary Bool
and Fin 3 entries retains both inputs, not just a unit-only special case.
-/

open CategoryTheory MonoidalCategory BraidedCategory

namespace A73EnrichedTensorProduct

open HigherToposTheory.EnrichedModel.EnrichedTensor

example (a : Bool) (b : Fin 3) :
    (((λ_ (Bool : Type)).inv ⊗ₘ (λ_ (Fin 3 : Type)).inv) ≫
      tensorμ (𝟙_ (Type)) Bool (𝟙_ (Type)) (Fin 3)) (a, b) =
      ((PUnit.unit, PUnit.unit), (a, b)) := by
  exact congrArg
    (fun f : (Bool × Fin 3 : Type) ⟶ ((PUnit × PUnit) × (Bool × Fin 3) : Type) ↦ f (a, b))
    (leftUnitor_inv_tensorHom_tensorμ (V := Type) (Bool : Type) (Fin 3 : Type))

example (a : Bool) (b : Fin 3) :
    (((ρ_ (Bool : Type)).inv ⊗ₘ (ρ_ (Fin 3 : Type)).inv) ≫
      tensorμ Bool (𝟙_ (Type)) (Fin 3) (𝟙_ (Type))) (a, b) =
      ((a, b), (PUnit.unit, PUnit.unit)) := by
  exact congrArg
    (fun f : (Bool × Fin 3 : Type) ⟶ ((Bool × Fin 3) × (PUnit × PUnit) : Type) ↦ f (a, b))
    (rightUnitor_inv_tensorHom_tensorμ (V := Type) (Bool : Type) (Fin 3 : Type))

end A73EnrichedTensorProduct
