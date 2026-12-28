module

public import HigherToposTheory.Chapter7.WielandSuspensionKernel
import HigherToposTheory.Chapter7.WielandUnaryBelow

/-!
# Unary suspension below twice the generator degree

For the tower in HTT Warning 7.2.2.31, vanishing below the generator rules
out nonzero products in this range. The converse kernel inclusion therefore
reduces to injectivity of suspension.
-/

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Below twice the generator degree, the converse kernel inclusion is
equivalent to injectivity without any low-degree hypothesis. -/
theorem unary_injective_range {n k : ℕ} (hk : k+1 < (n+1)+(n+1)) :
    (∀ a, unarySuspension n k a = 0 → UnaryDecomposable (n+1) (k+1) a) ↔
      Function.Injective (unarySuspension n k) :=
  unary_kernel_below_double (fun _ hj => unary_below hj) hk

/-- The global converse used in unary generation forces every kernel class
above the generator and below twice its degree to vanish for positive `n`. -/
theorem unary_kernel_eq_zero_of_converse
    (hd : ∀ n, 0 < n → ∀ k, n < k → ∀ a, unarySuspension n k a = 0 →
      UnaryDecomposable (n+1) (k+1) a)
    {n k : ℕ} (hn : 0 < n) (hnk : n < k) (hk : k+1 < (n+1)+(n+1))
    (a : PointH (zeroVertex (ZMod 2) (n+1)) (k+1)) (ha : unarySuspension n k a = 0) :
    a = 0 :=
  (unary_injective_range hk).mp (hd n hn k hnk) (ha.trans (map_zero _).symm)

end HigherToposTheory.WielandTower
