module

import HigherToposTheory.Chapter3.EnrichedModel.EnrichedTensorProduct
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
The tensor product of two type-enriched categories, both the category of types.
A morphism of the tensor product is a pair of functions, and composition composes
the two components separately after the middle-four interchange. Composing the
pair `(succ, not)` with itself moves `(0, true)` to `(2, true)`.
-/

open CategoryTheory MonoidalCategory HigherToposTheory.EnrichedModel

namespace HigherToposTheoryExamples.EnrichedTensorProduct

attribute [local instance] enrichedCategoryTypeOfCategory

/-- The object `(ℕ, Bool)` of the tensor product of the category of types with itself. -/
abbrev natBool : EnrichedTensor Type Type := ⟨ℕ, Bool⟩

/-- The pair of endomorphisms `(succ, not)`. -/
def step : (natBool ⟶[Type] natBool) := ((↾Nat.succ : ℕ ⟶ ℕ), (↾not : Bool ⟶ Bool))

/-- Enriched composition in the tensor product composes componentwise. -/
theorem eComp_step :
    eComp (Type) natBool natBool natBool (step, step) =
      ((↾fun n ↦ n + 2 : ℕ ⟶ ℕ), 𝟙 Bool) := by
  change ((↾Nat.succ ≫ ↾Nat.succ : ℕ ⟶ ℕ), (↾not ≫ ↾not : Bool ⟶ Bool)) = _
  ext
  · rfl
  · rename_i b
    cases b <;> rfl

/-- The composite moves the point `(0, true)` of `ℕ × Bool` to `(2, true)`. -/
example : (ConcreteCategory.hom (eComp (Type) natBool natBool natBool (step, step)).1 (0 : ℕ),
    ConcreteCategory.hom (eComp (Type) natBool natBool natBool (step, step)).2 true) =
      ((2 : ℕ), true) := by
  rw [eComp_step]
  rfl

/-- The slice at `ℕ` pairs a map of booleans with the identity of `ℕ`. -/
example : (EnrichedTensor.inr (Type) (D := Type) (ℕ : Type)).map Bool Bool (↾not) =
    (𝟙 ℕ, ↾not) := rfl

end HigherToposTheoryExamples.EnrichedTensorProduct
