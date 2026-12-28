module

public import HigherToposTheory.Chapter7.WielandStrictRoots
import HigherToposTheory.Chapter7.WielandFirstGapKernel

/-!
# The remaining suspension kernels in unary generation

For HTT Warning 7.2.2.31 the first square detects every class one degree
above the generator. The reverse suspension-kernel test for generation
therefore starts two degrees above the generator.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "z" => zeroVertex (ZMod 2)
local notation "V" => (fun n => PointH (z n))

/-- Retain the higher root and product injectivity tests and remove the
first degree above the generator from the kernel hypothesis. -/
theorem unary_generation_of_higher_kernels
    (hd : ∀ n, 0 < n → ∀ k, n+1 < k → ∀ a, unarySuspension n k a = 0 →
      UnaryDecomposable (n+1) (k+1) a)
    (hr : ∀ n, 1 < n → ∀ k, n+n < k → ∀ a : V n k,
      UnaryPrimitive a → UnaryDecomposable n k a → a ≠ 0 →
        ∃ (j : ℕ) (b : V n j) (e : j+j = k),
          cast (congrArg (PointH (z n)) e) (pointSqLinear (z n) j j b) = a)
    (hi : ∀ n, 1 < n → ∀ j, n < j →
      Function.Injective (pointSqLinear (X := EM n ⊗ EM n) (z n, z n) j j))
    (m : ℕ) (hm : 0 < m) (k : ℕ) : ∀ a, UnaryGenerated m k a := by
  exact unary_generation_of_strict_roots (unary_kernel_of_larger_gaps hd) hr hi m hm k

end HigherToposTheory.WielandTower
