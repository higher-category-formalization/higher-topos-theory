module

public import HigherToposTheory.Chapter7.WielandFirstSuspension
public import HigherToposTheory.Chapter7.WielandUnaryInjectivity

/-!
# The first gap in the unary suspension kernel

For HTT Warning 7.2.2.31, bijectivity one degree above a positive generator
removes this degree from the kernel hypothesis in unary generation.
-/

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The reverse kernel inclusion holds one degree above every positive generator. -/
theorem unary_first_kernel {n : ℕ} (hn : 0 < n)
    (a : PointH (zeroVertex (ZMod 2) (n+1)) ((n+1)+1))
    (ha : unarySuspension n (n+1) a = 0) :
    UnaryDecomposable (n+1) ((n+1)+1) a :=
  (unary_injective_range (n := n) (k := n+1) (by omega)).mpr
    (unary_first_bijective hn).injective a ha

/-- It suffices to check the reverse kernel inclusion at gaps of at least two. -/
theorem unary_kernel_of_larger_gaps
    (hd : ∀ n, 0 < n → ∀ k, n+1 < k → ∀ a, unarySuspension n k a = 0 →
      UnaryDecomposable (n+1) (k+1) a)
    (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : n < k)
    (a : PointH (zeroVertex (ZMod 2) (n+1)) (k+1)) (ha : unarySuspension n k a = 0) :
    UnaryDecomposable (n+1) (k+1) a := by
  rcases (Nat.succ_le_of_lt hk).eq_or_lt with rfl | h
  · exact unary_first_kernel hn a ha
  · exact hd n hn k h a ha

end HigherToposTheory.WielandTower
