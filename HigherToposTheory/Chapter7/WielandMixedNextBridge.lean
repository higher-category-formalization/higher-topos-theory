module

public import HigherToposTheory.Chapter7.WielandMixedNextData

@[expose] public section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower.MixedNext

variable {X Y : SSet.{0}} {k : ℕ}

/-- Only faces one and three survive on the pair of double degeneracies
`(σ₂ σ₁ a, σ₃ σ₀ b)`, so their mixed values agree modulo two. -/
theorem bridge (F : MixedNext X Y k) (a : X _⦋k+2⦌) (b : Y _⦋k+2⦌) :
    F.val (X.σ 1 a) (Y.σ 2 b) = F.val (X.σ 1 a) (Y.σ 0 b) := by
  let f := fun i : Fin (k+5) =>
    F.val (X.δ i (X.σ 2 (X.σ 1 a))) (Y.δ i (Y.σ 3 (Y.σ 0 b)))
  have h : ∑ i, f i = 0 := F.closed _ _
  have h0 : f 0 = 0 := by
    unfold f
    erw [X.δ_comp_σ_of_le_apply (i := 0) (j := 1) (Fin.zero_le _) (X.σ 1 a),
      X.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl a, F.left]
  have h1 : f (Fin.succ 0) = F.val (X.σ 1 a) (Y.σ 2 b) := by
    unfold f
    erw [X.δ_comp_σ_of_le_apply (i := 1) (j := 1) le_rfl (X.σ 1 a),
      X.δ_comp_σ_self_apply 1 a,
      Y.δ_comp_σ_of_le_apply (i := 1) (j := 2) (by change (1 : ℕ) ≤ 2; decide) (Y.σ 0 b),
      Y.δ_comp_σ_succ_apply 0 b]
  have h2 : f (Fin.succ 0).succ = 0 := by
    unfold f
    erw [Y.δ_comp_σ_of_le_apply (i := 2) (j := 2) le_rfl (Y.σ 0 b),
      Y.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by change (0 : ℕ) < 1; decide) b, F.right]
  have h3 : f (Fin.succ 0).succ.succ = F.val (X.σ 1 a) (Y.σ 0 b) := by
    unfold f
    erw [X.δ_comp_σ_succ_apply 2 (X.σ 1 a), Y.δ_comp_σ_self_apply 3 (Y.σ 0 b)]
  have tail (i : Fin (k+1)) : f i.succ.succ.succ.succ = 0 := by
    unfold f
    erw [X.δ_comp_σ_of_gt_apply (i := i.succ.succ.succ) (j := 2)
        (by change 2 < i.val + 1 + 1 + 1; omega) (X.σ 1 a),
      X.δ_comp_σ_of_gt_apply (i := i.succ.succ) (j := 1)
        (by change 1 < i.val + 1 + 1; omega) a, F.left]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at h
  apply CharTwo.add_eq_zero.mp
  simpa only [tail, Finset.sum_const_zero, h0, h1, h2, h3, zero_add, add_zero] using h

end HigherToposTheory.WielandTower.MixedNext
