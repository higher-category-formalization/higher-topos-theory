module

public import HigherToposTheory.Chapter7.WielandFundamentalSquare
public import HigherToposTheory.Chapter7.WielandUnaryDecomposable
import HigherToposTheory.Chapter7.WielandFirstDecomposable
import HigherToposTheory.Chapter7.WielandSuspensionKernel

/-!
# The unary suspension kernel at the first product degree

For HTT Warning 7.2.2.31 the calculation of decomposables at twice
the generator degree gives a two-value test for the suspension kernel.
-/

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- At twice the generator degree, the converse kernel inclusion is equivalent
to the kernel consisting of zero and the fundamental square. These two classes
need not be assumed distinct. -/
theorem first_kernel_test {n k : ℕ} (he : k + 1 = (n + 1) + (n + 1)) :
    (∀ a, unarySuspension n k a = 0 → UnaryDecomposable (n + 1) (k + 1) a) ↔
      ∀ a, unarySuspension n k a = 0 ↔ a = 0 ∨
        cast (congrArg (PointH (zeroVertex (ZMod 2) (n + 1))) he) a = fundamentalSquare (n + 1) := by
  have classify {j : ℕ} (e : j = (n + 1) + (n + 1))
      (a : PointH (zeroVertex (ZMod 2) (n + 1)) j) :
      UnaryDecomposable (n + 1) j a ↔ a = 0 ∨
        cast (congrArg (PointH (zeroVertex (ZMod 2) (n + 1))) e) a = fundamentalSquare (n + 1) := by
    subst j
    exact first_decomposable (Nat.succ_pos n) a
  constructor
  · intro h a
    exact (unary_kernel_iff_decomposable h a).trans (classify he a)
  · intro h a ha
    exact (classify he a).mpr ((h a).mp ha)

end HigherToposTheory.WielandTower
