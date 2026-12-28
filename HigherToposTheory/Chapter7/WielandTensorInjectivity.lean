module

public import HigherToposTheory.Chapter7.WielandTensorWindow
import HigherToposTheory.Chapter7.WielandSplitCartan
import HigherToposTheory.Chapter7.WielandProbeSquare
import HigherToposTheory.Chapter7.WielandProbeReconstruction
import HigherToposTheory.Chapter7.WielandCutSplit

/-!
# Injectivity of the positive polynomial tensor with a Brown–Gitler module

This supplies the prime-two polynomial case of
[Strom, Theorem 16](https://www.impan.pl/shop/en/publication/transaction/download/product/88690#page=13)
in the algebraic approach to HTT Warning 7.2.2.31. It does not establish the
topological nullity conclusion.
-/

namespace HigherToposTheory.WielandUnstableSquares

private noncomputable def separatedWindow (B l : ℕ) :
    TensorWindow B l (2 ^ (B + l + 1) + l) :=
  let U : LiftFamily B l (2 ^ (B + l + 1) + l) := fun _ hd b _ => splitOp l b hd
  { trace := tensorTrace (2 ^ (B + l + 1)) l
    op := probe U
    natural := fun f => probe_natural U f
    normalized := probe_tensorTrace U
      (fun d hd b hb T => tensorCut_splitOp hd ⟨b, by omega⟩ hb T)
      (fun d hd b _ T c _ h => tensorCut_splitOp_of_ne hd c h T)
    compatible := probe_compatible U (fun _ _ h _ _ T => preSq_splitOp h T) }

/-- Every map to the positive polynomial tensor with the Brown–Gitler
module in degree l extends along any degreewise injection. -/
public theorem tensorTarget_injective (l : ℕ) (M N : UnstableModule) (i : M.Hom N)
    (hi : ∀ n, Function.Injective (i.map n)) (f : M.Hom (TensorTarget l)) :
    ∃ g : N.Hom (TensorTarget l), ∀ n x, g.map n (i.map n x) = f.map n x :=
  tensorTarget_injective_of_windows l (fun B => ⟨_, ⟨separatedWindow B l⟩⟩) M N i hi f

end HigherToposTheory.WielandUnstableSquares
