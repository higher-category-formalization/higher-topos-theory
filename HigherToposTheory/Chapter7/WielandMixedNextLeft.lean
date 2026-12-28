module

public import HigherToposTheory.Chapter7.WielandMixedNextData

@[expose] public section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower.MixedNext

/-- A zeroth degeneracy in the left coordinate splits the mixed cocycle
into the primitive evaluated on the first two right faces. -/
theorem left_split {X Y : SSet.{0}} {k : ℕ} (F : MixedNext X Y k)
    (a : X _⦋k+2⦌) (y : Y _⦋k+3⦌) :
    F.val (X.σ 0 a) y = F.primitive a (Y.δ 0 y) + F.primitive a (Y.δ 1 y) := by
  let face (i : Fin (k+5)) := F.val (X.δ i (X.σ 1 (X.σ 0 a))) (Y.δ i (Y.σ 2 y))
  have h : ∑ i, face i = 0 := F.closed (X.σ 1 (X.σ 0 a)) (Y.σ 2 y)
  have h₀ : face 0 = F.primitive a (Y.δ 0 y) :=
    congrArg₂ F.val
      ((X.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl (X.σ 0 a)).trans
        (congrArg (X.σ 0) (X.δ_comp_σ_self_apply 0 a)))
      (Y.δ_comp_σ_of_le_apply (i := 0) (j := 1) (Fin.zero_le _) y)
  have h₁ : face 1 = F.primitive a (Y.δ 1 y) :=
    congrArg₂ F.val (X.δ_comp_σ_self_apply 1 (X.σ 0 a))
      (Y.δ_comp_σ_of_le_apply (i := 1) (j := 1) le_rfl y)
  have h₂ : face 2 = F.val (X.σ 0 a) y :=
    congrArg₂ F.val (X.δ_comp_σ_succ_apply 1 (X.σ 0 a)) (Y.δ_comp_σ_self_apply 2 y)
  have tail : (∑ i : Fin (k+2), face i.succ.succ.succ) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hx : X.δ i.succ.succ.succ (X.σ 1 (X.σ 0 a)) = X.σ 1 (X.σ 0 (X.δ i.succ a)) :=
      (X.δ_comp_σ_of_gt_apply (i := i.succ.succ) (j := 1)
        (by change 1 < i.val + 1 + 1; omega) (X.σ 0 a)).trans
        (congrArg (X.σ 1) (X.δ_comp_σ_of_gt_apply (j := 0) (Fin.succ_pos i) a))
    unfold face
    rw [hx, F.left]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, tail, add_zero] at h
  change face 0 + (face 1 + face 2) = 0 at h
  rw [h₀, h₁, h₂, ← add_assoc] at h
  exact (CharTwo.add_eq_zero.mp h).symm

end HigherToposTheory.WielandTower.MixedNext
