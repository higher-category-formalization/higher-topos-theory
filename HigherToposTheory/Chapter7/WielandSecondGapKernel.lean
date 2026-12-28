module

public import HigherToposTheory.Chapter7.WielandMixedNextDefect
public import HigherToposTheory.Chapter7.WielandHigherKernel

/-!
# The second suspension gap below the product range

The mixed face calculation supplies a primitive for the translation defect.
The bottom-degree coherence argument then gives the kernel inclusion. The
case of a degree-one input lies at the product threshold and stays separate.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "z" => zeroVertex (ZMod 2)
local notation "V" => (fun n => PointH (z n))

/-- The reverse kernel inclusion two degrees above a generator of degree at least two. -/
theorem unary_second_kernel {n : ℕ} (hn : 1 < n) :
    ∀ a, unarySuspension n (n+2) a = 0 → UnaryDecomposable (n+1) (n+2+1) a := by
  apply unary_second_kernel_of_defect_exact hn
  intro v _ hv hc
  exact exists_defect_primitive hn v hv hc

/-- Suspension is injective in the second gap strictly below the product threshold. -/
theorem unary_second_injective {n : ℕ} (hn : 1 < n) :
    Function.Injective (unarySuspension n (n+2)) :=
  (unary_injective_range (n := n) (k := n+2) (by omega)).mp (unary_second_kernel hn)

/-- The only remaining second-gap input for unary generation is the product threshold. -/
theorem unary_generation_after_second_gap
    (h₁ : ∀ a, unarySuspension 1 3 a = 0 → UnaryDecomposable 2 4 a)
    (hd : ∀ n, 0 < n → ∀ k, n+2 < k → ∀ a, unarySuspension n k a = 0 →
      UnaryDecomposable (n+1) (k+1) a)
    (hr : ∀ n, 1 < n → ∀ k, n+n < k → ∀ a : V n k,
      UnaryPrimitive a → UnaryDecomposable n k a → a ≠ 0 →
        ∃ (j : ℕ) (b : V n j) (e : j+j = k),
          cast (congrArg (PointH (z n)) e) (pointSqLinear (z n) j j b) = a)
    (hi : ∀ n, 1 < n → ∀ j, n < j →
      Function.Injective (pointSqLinear (X := EM n ⊗ EM n) (z n, z n) j j))
    (m : ℕ) (hm : 0 < m) (k : ℕ) : ∀ a, UnaryGenerated m k a := by
  refine unary_generation_of_higher_kernels ?_ hr hi m hm k
  intro n hn l hl
  rcases (Nat.succ_le_of_lt hl).eq_or_lt with rfl | h
  · by_cases h : n = 1
    · subst n
      exact h₁
    exact unary_second_kernel (by omega)
  exact hd n hn l h

end HigherToposTheory.WielandTower
