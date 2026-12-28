module

public import HigherToposTheory.Chapter7.WielandMixedNextData

@[expose] public noncomputable section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower.MixedNext

/-- The first three faces of the mixed simplex account for the sum of the
primitive over all faces after the first two. -/
theorem face_split {X Y : SSet.{0}} {k : ℕ} (F : MixedNext X Y k)
    (x : X _⦋k+3⦌) (y : Y _⦋k+3⦌) :
    F.val x y + F.val x (Y.σ 0 (Y.δ 0 y)) + F.val (X.σ 0 (X.δ 1 x)) y =
      ∑ i : Fin (k+2), F.primitive (X.δ i.succ.succ x) (Y.δ i.succ.succ y) := by
  have h := F.closed (X.σ 0 x) (Y.σ 1 y)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at h
  rw [← sub_eq_zero, sub_eq_add_neg, ZMod.neg_eq_self_mod_two,
    add_comm (F.val x y), add_assoc, add_assoc]
  refine Eq.trans (Eq.symm ?_) h
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_))
  · exact congrArg₂ F.val (X.δ_comp_σ_self_apply 0 x)
      (Y.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl y)
  · exact congrArg₂ F.val (X.δ_comp_σ_succ_apply 0 x) (Y.δ_comp_σ_self_apply 1 y)
  · exact congrArg₂ F.val (X.δ_comp_σ_of_gt_apply (j := 0) (Fin.succ_pos 0) x)
      (Y.δ_comp_σ_succ_apply 1 y)
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg₂ F.val (X.δ_comp_σ_of_gt_apply (j := 0) (Fin.succ_pos i.succ) x)
      (Y.δ_comp_σ_of_gt_apply (i := i.succ.succ) (j := 1)
        (Nat.succ_lt_succ (Nat.succ_pos i.val)) y)

end HigherToposTheory.WielandTower.MixedNext
