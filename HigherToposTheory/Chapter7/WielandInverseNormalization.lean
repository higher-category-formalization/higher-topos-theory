module

public import HigherToposTheory.Chapter7.WielandInverseTuple
public import HigherToposTheory.Chapter7.WielandTupleAugmentation
import HigherToposTheory.Chapter7.WielandBinaryBound

/-!
# Normalization of the inverse total square

For the polynomial extension problem in
[HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
the inverse sends the initial monomial to every tuple of degree `2 ^ B`
with coefficient one. Summing these coefficients gives polynomial normalization.
Every final height is positive, so the same inverse after one square sees
every term produced by that square.
-/

namespace HigherToposTheory.WielandUnstableSquares

private theorem start_zero {n : ℕ} (x : Level n n) : x.val = 0 := by
  by_contra h
  have hl : (0 : Fin n → ℕ) < x.val :=
    lt_of_le_of_ne (fun i => Nat.zero_le _) (Ne.symm h)
  have hlt := mass_strictMono hl
  rw [x.property] at hlt
  simp [mass] at hlt

private theorem sum_start {n : ℕ} (c : ZMod 2) :
    (∑ _ : Level n n, c) = c := by
  let z : Level n n := ⟨0, by simp [mass]⟩
  exact Finset.sum_eq_single_of_mem z (Finset.mem_univ z)
    (fun x _ hx => (hx (Subtype.ext (start_zero x))).elim)

private theorem sum_final {B n : ℕ} (ho : Odd (Nat.card (Level n (2 ^ B))))
    (c : ZMod 2) : (∑ _ : Level n (2 ^ B), c) = c := by
  rw [Nat.card_eq_fintype_card] at ho
  obtain ⟨m, hm⟩ := ho
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one, one_mul]

open scoped Classical

private theorem sq_support {B n k : ℕ} (hb : n ≤ B)
    (x : Level n (n + k)) (y : Level n (2 ^ B))
    (hne : (tupleAction n).sq k n (fun _ => 1) x ≠ 0) : x.val ≤ y.val := by
  by_contra h
  apply hne
  rw [tuple_sq_apply]
  apply Finset.sum_eq_zero
  intro z _
  apply ite_eq_right
  intro hr
  apply (h ?_).elim
  intro i
  have hy := power_sum_positive hb y.val y.property i
  rw [start_zero z] at hr
  change x.val i ≤ y.val i
  rcases hr i with hi | hi <;> simp only [hi, Pi.zero_apply] <;> omega

private theorem inverse_start {n D : ℕ} (h : (tupleAction n).Adem) (hd : n ≤ D)
    (c : ZMod 2) (y : Level n D) :
    inverseOp D n ⟨tupleAction n, h⟩ (fun _ => c) y = c := by
  rw [inverse_tuple_apply h hd]
  refine Eq.trans ?_ (sum_start (n := n) c)
  apply Finset.sum_congr rfl
  intro x _
  exact ite_eq_left (by rw [start_zero x]; exact fun _ => Nat.zero_le _)

/-- Compatibility on the vector used to detect operations in the span of words. -/
public theorem inverse_tuple_sq {B n k : ℕ} (h : (tupleAction n).Adem) (hb : n + k ≤ B) :
    inverseOp (2 ^ B) (n + k) ⟨tupleAction n, h⟩ ((tupleAction n).sq k n (fun _ => 1)) =
      (n.choose k : ZMod 2) • inverseOp (2 ^ B) n ⟨tupleAction n, h⟩ (fun _ => 1) := by
  have hn : n ≤ B := (Nat.le_add_right n k).trans hb
  funext y
  rw [Pi.smul_apply, inverse_start h (hn.trans Nat.lt_two_pow_self.le),
    smul_eq_mul, mul_one, inverse_tuple_apply h (hb.trans Nat.lt_two_pow_self.le),
    ← tuple_start_sq_sum n k]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : (tupleAction n).sq k n (fun _ => 1) x = 0
  · simp [hx]
  · exact ite_eq_left (sq_support hn x y hx)

/-- In the positive window the inverse preserves polynomial coefficients. -/
public theorem inverse_polynomial {B n : ℕ} (h : (tupleAction n).Adem) (hn : 0 < n)
    (hb : n ≤ B) (x : ZMod 2) : inverseOp (2 ^ B) n polynomialModule x = x := by
  have e := inverse_natural (2 ^ B) (M := ⟨tupleAction n, h⟩) (N := polynomialModule)
    (tupleAugmentation n h) n (fun _ => x)
  change inverseOp (2 ^ B) n polynomialModule (∑ _ : Level n n, x : ZMod 2) =
    ∑ y : Level n (2 ^ B), inverseOp (2 ^ B) n ⟨tupleAction n, h⟩ (fun _ => x) y at e
  rw [sum_start] at e
  refine e.trans ?_
  simp_rw [inverse_start h (hb.trans Nat.lt_two_pow_self.le)]
  exact sum_final (n := n) (B := B) (power_sum_odd hn hb) x

end HigherToposTheory.WielandUnstableSquares
