module

public import HigherToposTheory.Chapter7.WielandCutTest
public import HigherToposTheory.Chapter7.WielandSplitLift
import HigherToposTheory.Chapter7.WielandBinaryBound

/-!
# Cutting a lifted operation

For the polynomial tensor extension argument related to HTT Warning 7.2.2.31,
a lift supported on one low degree contributes only at that coordinate of the
tensor trace. At a positive polynomial degree its contribution has multiplicity
one modulo two.
-/

namespace HigherToposTheory.WielandUnstableSquares

variable {B d l c : ℕ}

private theorem cut_split_eq (hd : d ≤ B) (b : Fin (d + 1)) (T : OpSpan c l)
    (U : OpSpan b.val l)
    (hU : ∀ y : Level b.val l,
      (∑ _ : Level (d - b.val) (2 ^ (B + l + 1)),
        if h : b.val = c then testOp c l T (h ▸ y) else 0) = testOp b.val l U y) :
    tensorCut b ⟨l, Nat.lt_succ_of_le (Nat.le_add_left _ _)⟩ (splitOp l c hd T).val = U.val := by
  obtain ⟨b, hb⟩ := b
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_lt_succ hb)
  refine congrArg Subtype.val (show (⟨_, tensorCut_mem ⟨b, hb⟩
    ⟨l, Nat.lt_succ_of_le (Nat.le_add_left _ _)⟩ (splitOp l c hd T)⟩ : OpSpan b l) = U from ?_)
  apply testOp_injective
  funext y
  specialize hU y
  change (∑ _ : Level (a + b - b) _, _) = _ at hU
  rw [Nat.add_sub_cancel] at hU
  rw [testOp_tensorCut (a := a), testOp_splitOp, ← hU]
  exact Finset.sum_congr rfl fun x _ => splitTest_joinLevel hd T x y

/-- Cutting at the selected low degree recovers the operation when the polynomial
degree is positive. The high tuples contribute an odd multiplicity. -/
public theorem tensorCut_splitOp (hd : d ≤ B) (b : Fin (d + 1)) (hb : b.val < d)
    (T : OpSpan b.val l) :
    tensorCut b ⟨l, Nat.lt_succ_of_le (Nat.le_add_left _ _)⟩ (splitOp l b.val hd T).val = T.val := by
  apply cut_split_eq hd b T T
  intro y
  have ho : Odd (Nat.card (Level (d - b.val) (2 ^ (B + l + 1)))) :=
    power_sum_odd (by omega) (by omega)
  rw [Nat.card_eq_fintype_card] at ho
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ho.natCast_zmod_two, one_mul,
    dite_eq_left rfl]

/-- A cut at any other low degree vanishes, even at polynomial degree zero. -/
public theorem tensorCut_splitOp_of_ne (hd : d ≤ B) (b : Fin (d + 1)) (h : b.val ≠ c)
    (T : OpSpan c l) :
    tensorCut b ⟨l, Nat.lt_succ_of_le (Nat.le_add_left _ _)⟩ (splitOp l c hd T).val = 0 := by
  apply cut_split_eq hd b T 0
  intro y
  rw [map_zero]
  exact Finset.sum_eq_zero fun _ _ => dite_eq_right h

end HigherToposTheory.WielandUnstableSquares
