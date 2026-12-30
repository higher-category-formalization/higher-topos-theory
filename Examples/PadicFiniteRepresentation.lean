module

import HigherToposTheory.Chapter7.PadicFiniteRepresentation
import HigherToposTheory.Chapter7.PadicContinuousH2

/-! The actual descended carry in a finite quotient representation. -/

open HigherToposTheory.WielandProfiniteSite TopRep

namespace HigherToposTheory.Examples.PadicFiniteRepresentation

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The descended carry is a genuine equivariant function with values in the fixed
submodule, with an actual nonzero value. -/
example :
    ∃ k : ℕ, ∃ F : (Fin 3 → Multiplicative (ZMod (2 ^ k))) →
        kernelFixedSubmodule (integralTrivialRep 2) k,
      (∀ x, evalPadicResolution (integralTrivialRep 2) 3 (homogeneousCarry 2).val x =
        (F (fun i ↦ padicReductionHom 2 k (Multiplicative.ofAdd (x i)))).val) ∧
      (∀ y q, F (fun i ↦ q * y i) = finiteQuotientRepresentation (integralTrivialRep 2) k q (F y)) ∧
      ∃ y, (F y).val = (1 : ℤ) := by
  have hA : ∀ a : integralTrivialRep 2,
      Continuous (fun g : ℤ_[2] ↦ (integralTrivialRep 2).ρ (Multiplicative.ofAdd g) a) := by
    intro a
    change Continuous (fun _ : ℤ_[2] ↦ a)
    exact continuous_const
  obtain ⟨k, F, hF, hequiv⟩ :=
    exists_finiteRepresentation_factor (integralTrivialRep 2) hA 2 (homogeneousCarry 2)
  refine ⟨k, F, hF, hequiv, ?_⟩
  let x : Fin 3 → ℤ_[2] := ![0, 1, 2]
  refine ⟨fun i ↦ padicReductionHom 2 k (Multiplicative.ofAdd (x i)), ?_⟩
  rw [← hF x]
  change carry ((1 : ℤ_[2]) - 0) (2 - 1) = 1
  norm_num [carry]

end HigherToposTheory.Examples.PadicFiniteRepresentation
