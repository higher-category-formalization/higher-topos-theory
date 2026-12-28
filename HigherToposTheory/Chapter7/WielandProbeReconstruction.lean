module

public import HigherToposTheory.Chapter7.WielandTensorProbe
public import HigherToposTheory.Chapter7.WielandTensorTrace

/-!
# Reconstruction from the tensor trace

A lift with the prescribed diagonal coefficient and vanishing off-diagonal
coefficients recovers every positive tensor in the finite window.
-/

namespace HigherToposTheory.WielandUnstableSquares

public theorem probe_tensorTrace {B D l : ℕ} (U : LiftFamily B l (D + l))
    (diag : ∀ (d : ℕ) (hd : d ≤ B) (b : ℕ) (hb : b < d) (T : OpSpan b l),
      tensorCut (d := d) (e := D + l) ⟨b, by omega⟩ ⟨l, by omega⟩
        (U d hd b hb T).val = T.val)
    (off : ∀ (d : ℕ) (hd : d ≤ B) (b : ℕ) (hb : b < d) (T : OpSpan b l)
      (c : Fin (d + 1)), c.val < d → c.val ≠ b →
      tensorCut (e := D + l) c ⟨l, by omega⟩ (U d hd b hb T).val = 0)
    (d : ℕ) (hd : d ≤ B) (x : (TensorTarget l).grade d) :
    probe U (TensorTarget l) (tensorTrace D l) d x = x := by
  apply Subtype.ext
  funext b
  by_cases hb : b.val < d
  · apply (BrownGitler.operationEquiv b.val l).injective
    apply LinearMap.ext
    intro T
    rw [probe_apply U _ _ d hd b.val hb, tensorTrace_apply_opSpan,
      Finset.sum_eq_single b]
    · rw [diag d hd b.val hb T, BrownGitler.operationEquiv_apply]
    · intro c _ hcb
      by_cases hc : c.val < d
      · rw [off d hd b.val hb T c hc (fun h => hcb (Fin.ext h))]
        simp
      · have h : c = Fin.last d := Fin.ext (by simp only [Fin.val_last]; omega)
        subst c
        have hx : x.val (Fin.last d) = 0 := x.property
        rw [hx, map_zero, map_zero]
    · simp
  · have h : b = Fin.last d := Fin.ext (by simp only [Fin.val_last]; omega)
    subst b
    exact (probe U (TensorTarget l) (tensorTrace D l) d x).property.trans x.property.symm

end HigherToposTheory.WielandUnstableSquares
