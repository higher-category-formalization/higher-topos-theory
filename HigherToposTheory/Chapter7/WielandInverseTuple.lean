module

public import HigherToposTheory.Chapter7.WielandInverseTotal
public import HigherToposTheory.Chapter7.WielandTupleParity
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Inverse total square on ordered tuples

For the polynomial extension problem in [HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
the inverse total square lets each labelled exponent double any number of times.
The coefficient at a fixed output is therefore a sum over its coordinatewise lower bounds.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

open scoped Classical

/-- Evaluate one row of the inverse total square on the tuple action. -/
theorem inverse_tuple_apply {n D d : ℕ} (h : (tupleAction n).Adem) (hd : d ≤ D)
    (f : Level n d → ZMod 2) (y : Level n D) :
    inverseOp D d (⟨tupleAction n, h⟩ : UnstableModule) f y =
      ∑ x : Level n d, if x.val ≤ y.val then f x else 0 := by
  induction gap : D - d using Nat.strong_induction_on generalizing d with
  | ind m ih =>
    rcases hd.eq_or_lt with rfl | hlt
    · rw [inverse_self, Finset.sum_eq_single y, ite_eq_left le_rfl]
      · intro x _ hne
        apply ite_eq_right
        intro hxy
        have hlt := mass_strictMono (lt_of_le_of_ne hxy (mt Subtype.ext hne))
        exact hlt.ne (x.property.trans y.property.symm)
      · simp
    rw [inverse_step hlt, Finset.sum_apply]
    -- Expand each input coefficient by the parity of its possible first steps.
    symm
    calc
      _ = ∑ x : Level n d, ∑ j ∈ Finset.Icc 1 (D - d), ∑ z : Level n (d + j),
          (if Reaches x.val z.val ∧ z.val ≤ y.val then (1 : ZMod 2) else 0) * f x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [← Finset.sum_mul, reaches_sum hlt x y]
        simp only [ite_mul, one_mul, zero_mul]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
        rw [ih (D - (d + j)) (by omega) (by omega) _ rfl, Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        change _ = if z.val ≤ y.val then (tupleAction n).sq j d f z else 0
        rw [tuple_sq_apply]
        by_cases hz : z.val ≤ y.val <;> simp [hz, ite_mul]

end HigherToposTheory.WielandUnstableSquares
