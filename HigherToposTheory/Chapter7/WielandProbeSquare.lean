module

public import HigherToposTheory.Chapter7.WielandTensorProbe
public import HigherToposTheory.Chapter7.WielandPreBlock

/-!
# Square compatibility of the tensor probe

For the finite windows used in the tensor extension argument for HTT Warning
7.2.2.31, pairing with operations turns the Cartan square into a sum of
precompositions. Only the positive polynomial degrees contribute.
-/

namespace HigherToposTheory.WielandUnstableSquares

/-- A lift intertwining precomposition with the Cartan blocks gives the
square compatibility required by `TensorWindow` throughout the window. -/
public theorem probe_compatible {B l e : ℕ} (U : LiftFamily B l e)
    (hU : ∀ (d k : ℕ) (h : d + k ≤ B) (c : ℕ) (hc : c < d + k) (T : OpSpan c l),
      preSq d k e (U (d + k) h c hc T) =
        ∑ b : Fin d, U d (by omega) b.val b.isLt (preBlock d k b.val c l T))
    (M : UnstableModule) (L : M.grade e →ₗ[ZMod 2] ZMod 2) (d k : ℕ) (h : d + k ≤ B)
    (x : M.grade d) :
    probe U M L (d + k) (M.sq k d x) = (TensorTarget l).sq k d (probe U M L d x) := by
  apply Subtype.ext
  funext c
  by_cases hc : c.val < d + k
  · apply (BrownGitler.operationEquiv c.val l).injective
    apply LinearMap.ext
    intro T
    rw [probe_apply U M L _ h c.val hc, ← preSq_apply, hU,
      Submodule.coe_sum, Finset.sum_apply, LinearMap.sum_apply, map_sum,
      BrownGitler.operationEquiv_apply]
    change _ = BrownGitler.evaluation l (T.val (BrownGitler.representer l)
      (tensorSq (BrownGitler.representer l).toSquareAction k d (probe U M L d x).val c))
    have hz : (probe U M L d x).val (Fin.last d) = 0 := (probe U M L d x).property
    rw [tensorSq_apply, Fin.sum_univ_castSucc, hz, map_zero, add_zero, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [← probe_apply U M L d (by omega) b.val b.isLt, BrownGitler.operationEquiv_apply,
      preBlock_apply]
    rfl
  · have he : c = Fin.last (d + k) := Fin.ext (by simp only [Fin.val_last]; omega)
    subst c
    exact (probe U M L (d + k) (M.sq k d x)).property.trans
      ((TensorTarget l).sq k d (probe U M L d x)).property.symm

end HigherToposTheory.WielandUnstableSquares
