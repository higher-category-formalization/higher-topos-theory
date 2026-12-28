module

public import HigherToposTheory.Chapter7.WielandFreeGenerator
public import HigherToposTheory.Chapter7.WielandPostSquare

/-!
# Extending a choice of generator

For the projective resolutions used in the Sullivan argument for HTT Warning
7.2.2.31, the symmetric coefficients in each degree determine a square
operation. Evaluating it at the chosen element gives the extension.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- Evaluate the operation represented by each coefficient vector at `x`. -/
noncomputable def liftOne (n : ℕ) (M : UnstableModule) (x : M.grade n) : (freeOne n).Hom M where
  map d :=
    let ev : OpSpan n d →ₗ[ZMod 2] M.grade d :=
      { toFun := fun T => T.val M x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    ev.comp (testOpEquiv n d).symm.toLinearMap
  comm_sq k d f := by
    have h : (testOpEquiv n (d + k)).symm ((freeOne n).sq k d f) =
        postSq n d k ((testOpEquiv n d).symm f) := by
      apply testOp_injective
      exact (testOp_testOpEquiv_symm ((freeOne n).sq k d f)).trans
        ((testOp_postSq n d k _).trans
          (congrArg ((tupleAction n).sq k d) (testOp_testOpEquiv_symm f))).symm
    exact (congrArg (fun T : OpSpan n (d + k) => T.val M x) h).trans
      (postSq_apply n d k _ M x)

/-- The constant-one coefficients represent the empty word, which acts as the identity. -/
theorem liftOne_generator (n : ℕ) (M : UnstableModule) (x : M.grade n) :
    (liftOne n M x).map n (generator n) = x := by
  let I : OpSpan n n := ⟨word n n [], Submodule.subset_span ⟨[], rfl⟩⟩
  have h : (testOpEquiv n n).symm (generator n) = I := by
    apply testOp_injective
    exact (testOp_testOpEquiv_symm (generator n)).trans
      (word_nil n ⟨tupleAction n, tuple_adem n⟩ (fun _ => 1)).symm
  exact (congrArg (fun T : OpSpan n n => T.val M x) h).trans (word_nil n M x)

end HigherToposTheory.WielandUnstableSquares.TensorResolution
