module

import HigherToposTheory.Chapter1.CartesianMonoidalChoices
import Mathlib.CategoryTheory.Limits.Types.Products

open CategoryTheory Limits HigherToposTheory
open CartesianMonoidalChoices

namespace CartesianMonoidalChoicesExamples

private def reversedProduct (X Y : Type) : LimitCone (pair X Y) :=
  let s := BinaryFan.mk (↾(Prod.snd : Y × X → X)) (↾(Prod.fst : Y × X → Y))
  ⟨s, (Types.binaryProductLimit X Y).ofIsoLimit (BinaryFan.ext (Equiv.prodComm X Y).toIso rfl rfl)⟩

private def usual : CartesianMonoidalChoices (Type 0) :=
  ⟨Types.terminalLimitCone, Types.binaryProductLimitCone⟩

private def reversed : CartesianMonoidalChoices (Type 0) :=
  ⟨⟨asEmptyCone (Fin 1), (Types.isTerminalEquivUnique (Fin 1)).symm
    ⟨⟨0⟩, fun a ↦ Subsingleton.elim a 0⟩⟩, reversedProduct⟩

private noncomputable abbrev boolComparison : (Bool × Bool) ≅ (Bool × Bool) :=
  tensorComparison usual reversed Bool Bool

private noncomputable abbrev terminalComparison : (Fin 1 : Type) ≅ PUnit :=
  unitComparison usual reversed

private theorem tensorComparison_swaps (a b : Bool) :
    boolComparison.hom (a, b) = (b, a) := by
  have h₁ := congrArg (fun f : Bool × Bool ⟶ Bool ↦ f (a, b))
    (tensorComparison_hom_fst usual reversed Bool Bool)
  have h₂ := congrArg (fun f : Bool × Bool ⟶ Bool ↦ f (a, b))
    (tensorComparison_hom_snd usual reversed Bool Bool)
  exact Prod.ext h₁ h₂

-- The same underlying type has different chosen left projections.
example : BinaryFan.fst (usual.product Bool Bool).cone (true, false) ≠
    BinaryFan.fst (reversed.product Bool Bool).cone (true, false) := by
  change true ≠ false
  decide

-- The identity comparison on types acts by swapping the product coordinates.
example : (comparison usual reversed).IsMonoidal ∧
    boolComparison.hom (true, false) = (false, true) ∧
    boolComparison.inv (false, true) = (true, false) ∧
    terminalComparison.inv PUnit.unit = (0 : Fin 1) := by
  refine ⟨inferInstance, tensorComparison_swaps _ _, ?_, ?_⟩
  · have h := congrArg (fun f : Bool × Bool ⟶ Bool × Bool ↦ f (true, false))
      boolComparison.hom_inv_id
    change boolComparison.inv (boolComparison.hom (true, false)) = (true, false) at h
    rwa [tensorComparison_swaps] at h
  · change (_ : Fin 1) = 0
    exact Subsingleton.elim _ _

end CartesianMonoidalChoicesExamples
