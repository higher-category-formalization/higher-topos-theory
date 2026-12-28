module

public import HigherToposTheory.Chapter7.WielandOperationTest
import all HigherToposTheory.Chapter7.WielandTensorProjection

/-!
# Postcomposition of unstable operations by a square

For the free unstable module on a generator of degree `n` in the Wieland
example (HTT Warning 7.2.2.31), testing on the labelled product carries
postcomposition by a square to the tuple action.
-/

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- Apply the outer square after an operation in the span of words. -/
@[expose] public noncomputable def postSq (n d k : ℕ) :
    OpSpan n d →ₗ[ZMod 2] OpSpan n (d + k) where
  toFun T := ⟨fun M => (M.sq k d).comp (T.val M), by exact prepend_mem k T.property⟩
  map_add' T U := Subtype.ext (funext fun M => LinearMap.comp_add _ _ _)
  map_smul' a T := Subtype.ext (funext fun M => LinearMap.comp_smul _ _ _)

public theorem postSq_apply (n d k : ℕ) (T : OpSpan n d)
    (M : UnstableModule) (x : M.grade n) :
    (postSq n d k T).val M x = M.sq k d (T.val M x) := rfl

/-- Evaluation on the labelled product commutes with the outer square. -/
public theorem testOp_postSq (n d k : ℕ) (T : OpSpan n d) :
    testOp n (d + k) (postSq n d k T) = (tupleAction n).sq k d (testOp n d T) := rfl

end HigherToposTheory.WielandUnstableSquares.TensorResolution
