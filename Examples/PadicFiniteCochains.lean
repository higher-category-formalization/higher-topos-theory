module

import HigherToposTheory.Chapter7.PadicFiniteCochains

/-! Finite-arity examples of p-adic cochain factorization, including the empty arity. -/

open HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheory.Examples.PadicFiniteCochains

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Reduction of the sum of two 2-adic coordinates modulo four. -/
noncomputable def pairReduction (x : Fin 2 → ℤ_[2]) : ZMod (2 ^ 2) :=
  PadicInt.toZModPow 2 (x 0 + x 1)

private theorem continuous_pairReduction :
    @Continuous (Fin 2 → ℤ_[2]) (ZMod (2 ^ 2)) _ ⊥ pairReduction := by
  let : TopologicalSpace (ZMod (2 ^ 2)) := ⊥
  exact (continuous_padicReduction 2).comp ((continuous_apply 0).add (continuous_apply 1))

/-- The moving example has an actual level-two factorization. -/
example : ∃ F : (Fin 2 → ZMod (2 ^ 2)) → ZMod (2 ^ 2),
    ∀ x, pairReduction x = F (reduceTuple 2 x) :=
  ⟨fun y ↦ y 0 + y 1, fun x ↦ map_add _ (x 0) (x 1)⟩

/-- Level one is insufficient: the tuples `(2,0)` and `(0,0)` agree modulo two
but the continuous cochain has distinct values on them. -/
example : ¬ ∃ F : (Fin 2 → ZMod (2 ^ 1)) → ZMod (2 ^ 2),
    ∀ x, pairReduction x = F (reduceTuple 1 x) := by
  rintro ⟨F, hF⟩
  let a : Fin 2 → ℤ_[2] := fun i ↦ if i = 0 then 2 else 0
  let b : Fin 2 → ℤ_[2] := fun _ ↦ 0
  have hab : reduceTuple 1 a = reduceTuple 1 b := by
    funext i
    fin_cases i
    · change PadicInt.toZModPow 1 (2 : ℤ_[2]) = PadicInt.toZModPow 1 0
      rw [map_ofNat, map_zero]
      decide
    · rfl
  have he := (hF a).trans ((congrArg F hab).trans (hF b).symm)
  change PadicInt.toZModPow 2 (2 + 0 : ℤ_[2]) = PadicInt.toZModPow 2 (0 + 0) at he
  rw [add_zero, add_zero, map_ofNat, map_zero] at he
  exact (by decide : (2 : ZMod (2 ^ 2)) ≠ 0) he

/-- The actual continuous-coefficient theorem applies to this cochain with the genuine
four-element quotient action as coefficients. -/
example :
    let X := quotientContinuousZpSet 2 2
    ∃ k : ℕ, ∃ F : (Fin 2 → ZMod (2 ^ k)) → X.carrier,
      (∀ x, pairReduction x = F (reduceTuple k x)) ∧
      ∀ y (g : ℤ_[2]), PadicInt.toZModPow k g = 0 → g +ᵥ F y = F y :=
  exists_factorization_fixed_values (quotientContinuousZpSet 2 2) pairReduction continuous_pairReduction

/-- Arity zero admits a factorization through level zero, for any target. -/
example {A : Type} (f : (Fin 0 → ℤ_[2]) → A) :
    ∃ F : (Fin 0 → ZMod (2 ^ 0)) → A, ∀ x, f x = F (reduceTuple 0 x) :=
  factorAtLevel f 0 fun x y _ ↦ congrArg f (Subsingleton.elim x y)

end HigherToposTheory.Examples.PadicFiniteCochains
