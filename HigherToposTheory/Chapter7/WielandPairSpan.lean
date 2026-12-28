module

public import HigherToposTheory.Chapter7.WielandPairWord
public import HigherToposTheory.Chapter7.WielandRawSpan
import HigherToposTheory.Chapter7.WielandPairedDetection

/-!
# Detection in the span of paired square words

In the induction on the left Adem index for HTT Warning 7.2.2.31, the two
expansions agree on the tuple action. Their difference lies in the span of
paired admissible words, so tuple detection gives agreement on the first action.
-/

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- The tuple coordinate detects vanishing without assuming Adem relations on `M`. -/
public theorem pair_span_detect {M : SquareAction} {n D : ℕ} (x : M.grade n) (v : M.grade D)
    (h : (v, (0 : Level n D → ZMod 2)) ∈
      rawSpan (pairAction M (tupleAction n)) n D (x, fun _ => 1)) : v = 0 := by
  apply paired_detection n D (M.grade D) (fun w => rawWord M n D w x) v
  refine Submodule.span_mono ?_ h
  rintro _ ⟨w, ha, hf, hd, rfl⟩
  refine ⟨w, ha, hf, hd, ?_⟩
  rw [pair_word]
  exact congrArg (Prod.mk _) (rawWord_eq_word ⟨tupleAction n, tuple_adem n⟩ n D w (fun _ => 1))

end HigherToposTheory.WielandTower
