module

public import HigherToposTheory.Chapter7.WielandHigherKernel
public import HigherToposTheory.Chapter7.WielandRelativeTest

/-!
# Relative primitives in the unary generation test

It suffices to prove decomposability for operations whose pullback to
the universal cochain space admits a primitive zero on the cocycle fiber.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "z" => zeroVertex (ZMod 2)
local notation "V" => (fun n => PointH (z n))

/-- Use the relative primitive criterion for every remaining higher kernel. -/
theorem unary_generation_of_relative_primitives
    (ht : ∀ n, 0 < n → ∀ k, n+1 < k → ∀ (f : EM (n+1) ⟶ EM (k+1))
      (hf : f.app _ (z (n+1)) = z (k+1)), HasRelativePrimitive f →
        UnaryDecomposable (n+1) (k+1) (pointRep (z (n+1)) f hf))
    (hr : ∀ n, 1 < n → ∀ k, n+n < k → ∀ a : V n k,
      UnaryPrimitive a → UnaryDecomposable n k a → a ≠ 0 →
        ∃ (j : ℕ) (b : V n j) (e : j+j = k),
          cast (congrArg (PointH (z n)) e) (pointSqLinear (z n) j j b) = a)
    (hi : ∀ n, 1 < n → ∀ j, n < j →
      Function.Injective (pointSqLinear (X := EM n ⊗ EM n) (z n, z n) j j))
    (m : ℕ) (hm : 0 < m) (k : ℕ) : ∀ a, UnaryGenerated m k a := by
  exact unary_generation_of_higher_kernels (kernel_of_relative_test ht) hr hi m hm k

end HigherToposTheory.WielandTower
