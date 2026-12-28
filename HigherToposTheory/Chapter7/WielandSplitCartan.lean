module

public import HigherToposTheory.Chapter7.WielandSplitSum
import HigherToposTheory.Chapter7.WielandDuplicateJoin
import HigherToposTheory.Chapter7.WielandDuplicateWord
import HigherToposTheory.Chapter7.WielandSplitExhaust

/-!
# Cartan formula for operations lifted to the separated degree

The number of low labels determines the only possible low square. The
remaining labels can be chosen freely from the high block.
-/

namespace HigherToposTheory.WielandUnstableSquares

private theorem split_preSq_join {B a b k c l : ℕ} (h : a + b + k ≤ B)
    (T : OpSpan c l) (x : Level a (2 ^ (B + l + 1))) (y : Level b l) :
    testOp (a + b) _ (preSq (a + b) k _ (splitOp l c h T)) (joinLevel x y) =
      testOp b l (preBlock (a + b) k b c l T) y := by
  classical
  rw [testOp_preSq, testOp_splitOp]
  let f (s : Finset (Fin (a + b))) : ZMod 2 :=
    if hs : s.card = k then dupPull s hs (splitTest l c h T) (joinLevel x y) else 0
  let g (v : Finset (Fin b)) : ZMod 2 :=
    if e : b + v.card = c then dupPull v rfl (testOp (b + v.card) l (e.symm ▸ T)) y else 0
  have H : ∀ (u : Finset (Fin a)) (v : Finset (Fin b)), u.card + v.card = k →
      f (joinSubset u v) = g v := by
    intro u v huv
    have hs : (joinSubset u v).card = k := (card_joinSubset u v).trans huv
    unfold f; rw [dite_eq_left hs]
    exact dupPull_splitTest_joinLevel u v rfl rfl hs h T x y
  trans ∑ s : {s : Finset (Fin (a + b)) // s.card = k}, f s.val
  · refine Finset.sum_congr rfl fun s _ => ?_
    unfold f; rw [dite_eq_left s.property]
  rw [sum_joinSubset_of_low k f g H]
  by_cases hc : b ≤ c ∧ c - b ≤ k
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hc.1
    have hj : j ≤ k := by omega
    rw [Fintype.sum_eq_single (⟨j, by omega⟩ : Fin (k + 1))]
    · rw [preBlock_add _ _ _ _ _ hj, map_smul, Pi.smul_apply, testOp_preSq,
        smul_eq_mul, Nat.add_sub_cancel, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      have hv : v.val.card = j := v.property
      cases v with
      | mk v hv =>
        change v.card = j at hv
        subst j
        simp [g]
    · intro i hi
      refine Finset.sum_eq_zero fun v _ => ?_
      have hv : b + v.val.card ≠ b + j := by
        rw [v.property]
        exact fun e => hi (Fin.ext (Nat.add_left_cancel e))
      unfold g; rw [dite_eq_right hv, mul_zero]
  · rw [preBlock_zero _ _ _ _ _ hc, LinearMap.zero_apply, map_zero, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun v _ => ?_
    have hv : b + v.val.card ≠ c := by rw [v.property]; omega
    unfold g; rw [dite_eq_right hv, mul_zero]

/-- The Cartan blocks describe the square on every separated lift. -/
public theorem preSq_splitOp {B d k c l : ℕ} (h : d + k ≤ B) (T : OpSpan c l) :
    preSq d k _ (splitOp l c h T) =
      ∑ b : Fin d, splitOp l b.val (B := B) (d := d) (by omega) (preBlock d k b.val c l T) := by
  apply testOp_injective
  funext y
  obtain ⟨a, b, rfl, ha, x, z, σ, he⟩ := exists_joinLevel_perm (B := B) (by omega) y
  have hp : ∃ e : Equiv.Perm (Fin (a + b)), (joinLevel x z).val = y.val ∘ e := ⟨σ, he⟩
  rw [testOp_symmetric _ y _ hp, testOp_symmetric _ y _ hp, split_preSq_join,
    testOp_splitSum_joinLevel k ha]

end HigherToposTheory.WielandUnstableSquares
