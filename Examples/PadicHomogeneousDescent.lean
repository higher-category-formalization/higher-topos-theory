module

import HigherToposTheory.Chapter7.PadicHomogeneousDescent
import HigherToposTheory.Chapter7.PadicContinuousH2

/-! Finite-level descent of the actual nonzero continuous integral carry cochain. -/

open HigherToposTheory.WielandProfiniteSite TopRep

namespace HigherToposTheory.Examples.PadicHomogeneousDescent

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Evaluation on successive unit steps recovers the nonzero value of the genuine
homogeneous carry. -/
example : evalPadicResolution (integralTrivialRep 2) 3 (homogeneousCarry 2).val
    ![(0 : ℤ_[2]), 1, 2] = 1 := by
  change carry ((1 : ℤ_[2]) - 0) (2 - 1) = 1
  norm_num [carry]

/-- The actual degree-two cochain descends to one finite quotient with the prescribed
pointwise evaluation, kernel-fixed values and diagonal equivariance. -/
example : ∃ k : ℕ, ∃ F : (Fin 3 → ZMod (2 ^ k)) → integralTrivialRep 2,
    (∀ x, evalPadicResolution (integralTrivialRep 2) 3 (homogeneousCarry 2).val x =
      F (reduceTuple k x)) ∧
    (∀ y (g : ℤ_[2]), PadicInt.toZModPow k g = 0 →
      (integralTrivialRep 2).ρ (Multiplicative.ofAdd g) (F y) = F y) ∧
    ∀ y (g : ℤ_[2]), F (fun i ↦ PadicInt.toZModPow k g + y i) =
      (integralTrivialRep 2).ρ (Multiplicative.ofAdd g) (F y) := by
  apply exists_finiteLevel_homogeneous (integralTrivialRep 2) _ 2 (homogeneousCarry 2)
  intro a
  change Continuous (fun _ : ℤ_[2] ↦ a)
  exact continuous_const

end HigherToposTheory.Examples.PadicHomogeneousDescent
