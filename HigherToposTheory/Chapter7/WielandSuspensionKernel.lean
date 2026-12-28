module

public import HigherToposTheory.Chapter7.WielandUnaryDecomposable
public import HigherToposTheory.Chapter7.WielandSuspendedAdditive
import HigherToposTheory.Chapter7.WielandDecomposableInduction
import HigherToposTheory.Chapter7.WielandDecomposableZero
import HigherToposTheory.Chapter7.WielandOneGenerated

/-!
# The kernel test for unary generation

For HTT Warning 7.2.2.31, a sum of products suspends to zero. If every class
in the kernel is such a sum, the factors have strictly smaller degrees. This
allows induction without assuming that the factors are already generated.
-/

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "V" => (fun n => PointH (zeroVertex (ZMod 2) n))

/-- Decomposables always lie in the kernel. Only the reverse implication
is needed to identify the kernel. -/
theorem unary_kernel_iff_decomposable {n k : ℕ}
    (h : ∀ a, unarySuspension n k a = 0 → UnaryDecomposable (n+1) (k+1) a)
    (a : V (n+1) (k+1)) :
    unarySuspension n k a = 0 ↔ UnaryDecomposable (n+1) (k+1) a :=
  ⟨h a, fun ha => ha.suspension_zero⟩

/-- Below the first possible product degree, the reverse inclusion is
exactly injectivity of suspension. -/
theorem unary_kernel_below_double {n k : ℕ}
    (low : ∀ j, j < n+1 → Subsingleton (V (n+1) j)) (hk : k+1 < (n+1)+(n+1)) :
    (∀ a, unarySuspension n k a = 0 → UnaryDecomposable (n+1) (k+1) a) ↔
      Function.Injective (unarySuspension n k) := by
  constructor
  · intro h a b he
    apply sub_eq_zero.mp
    exact decomposable_below_double low hk (h (a-b) (by rw [map_sub, he, sub_self]))
  · intro h a ha
    have e : a = 0 := h (ha.trans (map_zero _).symm)
    rw [e]
    exact .zero _

/-- A primitive classification and the reverse kernel inclusion suffice
above the generator. The low degrees supply the base of the induction. -/
theorem unary_generation_of_decomposables
    (low : ∀ m j, j ≤ m → ∀ a, UnaryGenerated m j a)
    (hp : ∀ n, 0 < n → ∀ k, n < k → ∀ u : V n k,
      UnaryPrimitive u → UnarySquareSpan n k u)
    (hd : ∀ n, 0 < n → ∀ k, n < k → ∀ a, unarySuspension n k a = 0 →
      UnaryDecomposable (n+1) (k+1) a)
    (m : ℕ) (hm : 0 < m) (j : ℕ) : ∀ a, UnaryGenerated m j a := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j ≤ m
    · exact low m j hj
    obtain _ | n := m
    · omega
    by_cases hn : 0 < n
    · obtain _ | k := j
      · omega
      have hnk : n < k := by omega
      apply (unary_generated_iff_kernel
        (fun a => hp n hn k hnk _ (unarySuspension_primitive a))).mpr
      intro a ha
      exact (hd n hn k hnk a ha).generated_of_lower ih
    · obtain rfl : n = 0 := by omega
      exact unary_generated_one j (by omega)

end HigherToposTheory.WielandTower
