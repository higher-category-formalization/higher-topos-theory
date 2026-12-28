module

public import HigherToposTheory.Chapter7.WielandFreeGenerator
import HigherToposTheory.Chapter7.WielandOperationNaturality

/-!
# Uniqueness of maps out of the free unstable module on one generator

For the projective resolution used in the approach to HTT Warning 7.2.2.31,
the tuple test expresses each homogeneous element as an operation on the generator.
-/

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- Maps out of the free unstable module agree if they agree on its generator. -/
public theorem generator_ext (n : ℕ) {M : UnstableModule} (f g : (freeOne n).Hom M)
    (h : f.map n (generator n) = g.map n (generator n)) (k : ℕ) (x : (freeOne n).grade k) :
    f.map k x = g.map k x := by
  let i : (freeOne n).Hom ⟨tupleAction n, tuple_adem n⟩ :=
    { map := fun d => (symmetricTests n d).subtype
      comm_sq := fun _ _ _ => rfl }
  let T := (testOpEquiv n k).symm x
  have hx : T.val (freeOne n) (generator n) = x := by
    apply Subtype.ext
    exact (opSpan_natural T i (generator n)).symm.trans (testOp_testOpEquiv_symm x)
  rw [← hx, ← opSpan_natural T f, ← opSpan_natural T g, h]

end HigherToposTheory.WielandUnstableSquares.TensorResolution
