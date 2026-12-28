module

public import HigherToposTheory.Chapter7.WielandTupleSquares
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Pi.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Parity of the intermediate tuples for inverse squares

For the prime-two approach to [HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
group the possible first steps by their increase in total degree.
-/

namespace HigherToposTheory.WielandUnstableSquares

open Finset
open scoped Classical

/-- In the inverse recursion each coordinate can rise at most once in the first
step. A coordinate with room to rise gives a factor of two before we omit the
stationary step. -/
public theorem reaches_sum {n d D : ℕ} (hd : d < D) (x : Level n d) (y : Level n D) :
    (∑ j ∈ Icc 1 (D - d), ∑ z : Level n (d + j),
      if Reaches x.val z.val ∧ z.val ≤ y.val then (1 : ZMod 2) else 0) =
      if x.val ≤ y.val then 1 else 0 := by
  by_cases hxy : x.val ≤ y.val
  swap
  · rw [ite_eq_right hxy]
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
      ite_eq_right fun h => hxy (h.1.le.trans h.2)
  rw [ite_eq_left hxy]
  let top := fun i => min (y.val i) (x.val i + 1)
  have box (v : Fin n → ℕ) :
      v ∈ Icc x.val top ↔ Reaches x.val v ∧ v ≤ y.val := by
    rw [mem_Icc]
    constructor
    · rintro ⟨hl, hu⟩
      refine ⟨fun i => ?_, fun i => (le_min_iff.mp (hu i)).1⟩
      have hli : x.val i ≤ v i := hl i
      have hui : v i ≤ x.val i + 1 := (le_min_iff.mp (hu i)).2
      omega
    · rintro ⟨hr, hv⟩
      refine ⟨hr.le, fun i => le_min (hv i) ?_⟩
      change v i ≤ x.val i + 1
      rcases hr i with hi | hi <;> omega
  have hx := x.property
  have hy := y.property
  calc
    _ = ∑ _v ∈ (Icc x.val top).erase x.val, (1 : ZMod 2) := by
      simp only [← sum_filter]
      rw [sum_sigma']
      apply sum_bij (fun p _ => p.2.val)
      · rintro ⟨j, z⟩ hz
        obtain ⟨hj, hz⟩ := mem_sigma.mp hz
        refine mem_erase.mpr ⟨?_, (box _).mpr (mem_filter.mp hz).2⟩
        intro he
        have hm := z.property
        rw [he, hx] at hm
        have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
        omega
      · rintro ⟨j, z⟩ _ ⟨k, w⟩ _ (he : z.val = w.val)
        have hm := z.property
        rw [he, w.property] at hm
        obtain rfl := Nat.add_left_cancel hm
        rw [Subtype.ext he]
      · intro v hv
        obtain ⟨hne, hv⟩ := mem_erase.mp hv
        have hr := (box v).mp hv
        have hl := mass_strictMono (lt_of_le_of_ne hr.1.le (Ne.symm hne))
        have hu := mass_mono hr.2
        refine ⟨⟨mass v - d, ⟨v, by omega⟩⟩, mem_sigma.mpr ⟨mem_Icc.mpr ?_,
          mem_filter.mpr ⟨mem_univ _, hr⟩⟩, rfl⟩
        change 1 ≤ mass v - d ∧ mass v - d ≤ D - d
        constructor <;> omega
      · exact fun _ _ => rfl
    _ = 1 := by
      have hxmem := (box x.val).mpr ⟨fun _ => Or.inl rfl, hxy⟩
      have hzero : ((Icc x.val top).card : ZMod 2) = 0 := by
        obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, y.val i ≤ x.val i from by
          intro h
          have := mass_mono (show y.val ≤ x.val from h)
          omega)
        rw [Pi.card_Icc, Nat.cast_prod]
        apply prod_eq_zero (mem_univ i)
        rw [Nat.card_Icc, show top i + 1 - x.val i = 2 by unfold top; omega]
        decide
      have h := sum_erase_add _ (fun _ => (1 : ZMod 2)) hxmem
      simpa only [sum_const, nsmul_eq_mul, mul_one, hzero, add_eq_zero_iff_eq_neg,
        ZMod.neg_eq_self_mod_two] using h

end HigherToposTheory.WielandUnstableSquares
