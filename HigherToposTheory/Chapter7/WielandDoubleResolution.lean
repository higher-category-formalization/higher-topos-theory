module

public import HigherToposTheory.Chapter7.WielandDoubleValue
public import HigherToposTheory.Chapter7.WielandMatrixDifferential

/-!
# Double loop coefficients of the resolution

For HTT Warning 7.2.2.31, the outgoing differential uses the covers at
stages `s + 1` and `s + 2`. Looping twice shifts both by `s + 2 + t`,
including the generators whose degrees truncate to zero.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- The two predecessors give the same shift on either cover of the differential. -/
theorem generatorDegree_double_shift (M : UnstableModule) (r s t : ℕ) :
    (fun i => generatorDegree M r (s + t) i - 1 - 1) = generatorDegree M r (s + 2 + t) := by
  funext i
  rw [show s + 2 + t = s + t + 1 + 1 by omega, generatorDegree_succ_shift,
    generatorDegree_succ_shift]

variable (M : UnstableModule) (s t : ℕ)
    (b : ((projectiveResolution M).P (s + 1)).Hom (positivePolynomialTensor (single (s + 2 + t))))

/-- View the next stage's source loop as a double loop at the original shift. -/
def sourceDoubleTuple : DoubleTuple (coverDegrees M (s + 1)) (s + t) :=
  fun i => ⟨(sourceLoopTuple M (s + 1) t b i).val, fun h =>
    (sourceLoopTuple M (s + 1) t b i).property (by
      change generatorDegree M (s + 1) (s + 1 + t) i - 1 = 0
      rw [show s + 1 + t = s + t + 1 by omega, generatorDegree_succ_shift,
        generatorDegree_apply]
      exact h)⟩

/-- Reindexing changes only the proof of vanishing. -/
theorem sourceDoubleTuple_val (i : Σ k, (syzygy M (s + 1)).grade k) :
    (sourceDoubleTuple M s t b i).val = (sourceLoopTuple M (s + 1) t b i).val :=
  rfl

/-- The double loop input reads the original cochain on every positive generator. -/
theorem reads_sourceDoubleTuple :
    Reads (coverDegrees M (s + 1)) (s + 2 + t) (sourceDoubleTuple M s t b) b :=
  fun i hi => reads_sourceLoopTuple M (s + 1) t b i hi

end HigherToposTheory.WielandTower
