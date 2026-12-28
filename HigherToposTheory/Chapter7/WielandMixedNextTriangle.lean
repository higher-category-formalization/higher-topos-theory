module

public import HigherToposTheory.Chapter7.WielandMixedNextData

@[expose] public noncomputable section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower.MixedNext

variable {X Y : SSet.{0}} {k : ℕ}

/-- Faces 1, 2 and 3 of the doubly degenerate pair give the triangle
relating the candidate primitive to the two evaluations at `σ₂ b`. -/
theorem triangle (F : MixedNext X Y k) (a : X _⦋k+2⦌) (b : Y _⦋k+2⦌) :
    F.val (X.σ 1 a) (Y.σ 2 b) + F.val (X.σ 0 a) (Y.σ 2 b) + F.primitive a b = 0 := by
  let x := X.σ 2 (X.σ 0 a)
  let y := Y.σ 3 (Y.σ 1 b)
  let f := fun i : Fin (k+5) => F.val (X.δ i x) (Y.δ i y)
  have h₀ : f 0 = 0 := by
    have hy : Y.δ 0 y = Y.σ 2 (Y.σ 0 (Y.δ 0 b)) :=
      (Y.δ_comp_σ_of_le_apply (i := 0) (j := 2) (Fin.zero_le _) (Y.σ 1 b)).trans
        (congrArg (Y.σ 2) (Y.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl b))
    exact (congrArg (F.val (X.δ 0 x)) hy).trans (F.right _ _ _ _)
  have h₁ : f 1 = F.val (X.σ 1 a) (Y.σ 2 b) :=
    congrArg₂ F.val
      ((X.δ_comp_σ_of_le_apply (i := 1) (j := 1) le_rfl (X.σ 0 a)).trans
        (congrArg (X.σ 1) (X.δ_comp_σ_succ_apply 0 a)))
      ((Y.δ_comp_σ_of_le_apply (i := 1) (j := 2) (by change 1 ≤ (2 : ℕ); decide) (Y.σ 1 b)).trans
        (congrArg (Y.σ 2) (Y.δ_comp_σ_self_apply 1 b)))
  have h₂ : f 2 = F.val (X.σ 0 a) (Y.σ 2 b) :=
    congrArg₂ F.val (X.δ_comp_σ_self_apply 2 (X.σ 0 a))
      ((Y.δ_comp_σ_of_le_apply (i := 2) (j := 2) le_rfl (Y.σ 1 b)).trans
        (congrArg (Y.σ 2) (Y.δ_comp_σ_succ_apply 1 b)))
  have h₃ : f 3 = F.primitive a b :=
    congrArg₂ F.val (X.δ_comp_σ_succ_apply 2 (X.σ 0 a)) (Y.δ_comp_σ_self_apply 3 (Y.σ 1 b))
  have tail : (∑ i : Fin (k+1), f i.succ.succ.succ.succ) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hx : X.δ i.succ.succ.succ.succ x = X.σ 2 (X.σ 0 (X.δ i.succ.succ a)) :=
      (X.δ_comp_σ_of_gt_apply (i := i.succ.succ.succ) (j := 2)
        (by change 2 < i.val + 1 + 1 + 1; omega) (X.σ 0 a)).trans
        (congrArg (X.σ 2) (X.δ_comp_σ_of_gt_apply (j := 0) (Fin.succ_pos i.succ) a))
    exact (congrArg (fun z => F.val z (Y.δ i.succ.succ.succ.succ y)) hx).trans (F.left _ _ _ _)
  have h : ∑ i, f i = 0 := F.closed x y
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    tail, add_zero, h₀, zero_add, ← add_assoc] at h
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) h₁ h₂) h₃).symm.trans h

end HigherToposTheory.WielandTower.MixedNext
