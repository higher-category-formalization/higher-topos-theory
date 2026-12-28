module

public import HigherToposTheory.Chapter7.WielandMixedNextData

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.MixedNext

/-- Splitting the first degeneracy in the right coordinate leaves the first two
faces of the left coordinate, each degenerated at index one. -/
theorem right_split {X Y : SSet.{0}} {k : ℕ} (F : MixedNext X Y k)
    (x : X _⦋k+3⦌) (b : Y _⦋k+2⦌) :
    F.val x (Y.σ 0 b) =
      F.val (X.σ 1 (X.δ 0 x)) (Y.σ 0 b) + F.val (X.σ 1 (X.δ 1 x)) (Y.σ 0 b) := by
  let f := fun i : Fin (k+5) ↦ F.val (X.δ i (X.σ 2 x)) (Y.δ i (Y.σ 1 (Y.σ 0 b)))
  have h : ∑ i, f i = 0 := F.closed (X.σ 2 x) (Y.σ 1 (Y.σ 0 b))
  have h₀ : f 0 = F.val (X.σ 1 (X.δ 0 x)) (Y.σ 0 b) :=
    congrArg₂ F.val (X.δ_comp_σ_of_le_apply (i := 0) (j := 1) (Fin.zero_le _) x)
      ((Y.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl (Y.σ 0 b)).trans
        (congrArg (Y.σ 0) (Y.δ_comp_σ_self_apply 0 b)))
  have h₁ : f 1 = F.val (X.σ 1 (X.δ 1 x)) (Y.σ 0 b) :=
    congrArg₂ F.val (X.δ_comp_σ_of_le_apply (i := 1) (j := 1) le_rfl x)
      (Y.δ_comp_σ_self_apply 1 (Y.σ 0 b))
  have h₂ : f 2 = F.val x (Y.σ 0 b) :=
    congrArg₂ F.val (X.δ_comp_σ_self_apply 2 x) (Y.δ_comp_σ_succ_apply 1 (Y.σ 0 b))
  -- From face three onwards both right degeneracies survive.
  have tail : (∑ i : Fin (k+2), f i.succ.succ.succ) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have e : Y.δ i.succ.succ.succ (Y.σ 1 (Y.σ 0 b)) = Y.σ 1 (Y.σ 0 (Y.δ i.succ b)) :=
      (Y.δ_comp_σ_of_gt_apply (i := i.succ.succ) (j := 1)
        (Fin.succ_lt_succ_iff.mpr (Fin.succ_pos i)) (Y.σ 0 b)).trans
        (congrArg (Y.σ 1) (Y.δ_comp_σ_of_gt_apply (j := 0) (Fin.succ_pos i) b))
    dsimp only [f]
    rw [e, F.right]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, tail, add_zero,
    ← add_assoc] at h
  change f 0 + f 1 + f 2 = 0 at h
  rw [h₀, h₁, h₂] at h
  exact (CharTwo.add_eq_zero.mp h).symm

end HigherToposTheory.WielandTower.MixedNext
