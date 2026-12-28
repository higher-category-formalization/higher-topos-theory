module

public import HigherToposTheory.Chapter7.WielandTensorWindow
public import HigherToposTheory.Chapter7.WielandTensorProjection
import HigherToposTheory.Chapter7.WielandOperationNaturality

/-!
# Tracing square operations on the positive Brown–Gitler tensor

For the finite windows in the tensor extension argument for HTT Warning 7.2.2.31,
the trace reads the coefficient of the polynomial monomial of degree `D`.
Its value after an operation splits into pairings on the Brown–Gitler factor.
-/

namespace HigherToposTheory.WielandUnstableSquares

/-- Evaluate the coefficient of `t^D` in total degree `D + l` at the empty word. -/
@[expose] public noncomputable def tensorTrace (D l : ℕ) :
    (TensorTarget l).grade (D + l) →ₗ[ZMod 2] ZMod 2 :=
  let M := (BrownGitler.representer l).toSquareAction
  (BrownGitler.evaluation l).comp ((tensorProj M (D + l) ⟨l, by omega⟩).comp
    ((positiveTensorInclusion M).map (D + l)))

/-- Each input coordinate contributes through the corresponding cut of the operation. -/
public theorem tensorTrace_apply_opSpan {D l d : ℕ} (T : OpSpan d (D + l))
    (x : (TensorTarget l).grade d) :
    tensorTrace D l (T.val (TensorTarget l) x) =
      ∑ b : Fin (d + 1), BrownGitler.evaluation l
        (tensorCut b ⟨l, by omega⟩ T.val (BrownGitler.representer l) (x.val b)) := by
  let J := BrownGitler.representer l
  let L := (BrownGitler.evaluation l).comp (tensorProj J.toSquareAction (D + l) ⟨l, by omega⟩)
  have h := opSpan_natural T (M := TensorTarget l) (N := polynomialTensor J)
    (positiveTensorInclusion J.toSquareAction) x
  refine (congrArg L h.symm).trans ?_
  have hs := congrArg (L.comp (T.val (polynomialTensor J)))
    (sum_tensorPure J.toSquareAction d x.val)
  exact hs.symm.trans (map_sum (L.comp (T.val (polynomialTensor J)))
    (fun b => tensorPure J.toSquareAction d b (x.val b)) Finset.univ)

end HigherToposTheory.WielandUnstableSquares
