module

public import HigherToposTheory.Chapter7.WielandHalf
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max

/-!
# Pair contributions to the second binary digit
-/

public section

namespace HigherToposTheory.WielandTower

variable {α : Type*} [LinearOrder α]

/-- Sum the products over distinct pairs, counting each pair in increasing order. -/
def pairSum (s : Finset α) (v : α → ZMod 2) : ZMod 2 :=
  ∑ j ∈ s, ∑ k ∈ s with j < k, v j * v k

private theorem pairSum_insert_max (s : Finset α) (v : α → ZMod 2) (a : α)
    (ha : ∀ i ∈ s, i < a) :
    pairSum (insert a s) v = v a * (∑ i ∈ s, v i) + pairSum s v := by
  have h : a ∉ s := fun h => lt_irrefl a (ha a h)
  unfold pairSum
  simp only [Finset.sum_filter, Finset.sum_insert h, lt_self_iff_false, ite_false]
  have hz : (∑ k ∈ s, if a < k then v a * v k else 0) = 0 :=
    Finset.sum_eq_zero fun k hk => ite_eq_right (ha k hk).not_gt
  rw [hz, zero_add, zero_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (ha i hi), mul_comm]

/-- In a finite sum, every pair of odd summands contributes a carry modulo two. -/
theorem halfBit_sum (s : Finset α) (v : α → ℤ) :
    halfBit (∑ i ∈ s, v i) = (∑ i ∈ s, halfBit (v i)) +
      pairSum s (fun i => (v i : ZMod 2)) := by
  induction s using Finset.induction_on_max with
  | empty => simp [pairSum]
  | insert a s ha ih =>
    have h : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.sum_insert h, halfBit_add, ih, Finset.sum_insert h,
      pairSum_insert_max s _ a ha, Int.cast_sum]
    ac_rfl

end HigherToposTheory.WielandTower
