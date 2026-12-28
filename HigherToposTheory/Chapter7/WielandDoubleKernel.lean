module

public import HigherToposTheory.Chapter7.WielandMatrixDifferential

/-!
# Kernel coefficients for the double loop comparison

At stage `s + 1` of the first attachment, the loop premise specifies the
generator values above the second shift. Read these values before applying
the outgoing matrix to a geometric representative.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- The target loop tuple reads the primitive on the outgoing kernel vectors. -/
theorem readsOn_doubleKernel (M : UnstableModule) (s t : ℕ)
    (b : ((projectiveResolution M).P (s + 1)).Hom
      (positivePolynomialTensor (single (s + 1 + 1 + t))))
    (a : ((projectiveResolution M).P (s + 2)).Hom
      (positivePolynomialTensor (single (s + 1 + 1 + t))))
    (ha : ∀ i : Σ k, (syzygy M (s + 2)).grade k,
      s + 1 + 1 + t < i.1 → b.map i.1 ((kerIn (coverMap (syzygy M (s + 1)))).map i.1 i.2) =
        a.map i.1 (freeGen (coverDegrees M (s + 2)) i)) :
    ReadsOn (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + 1 + 1 + t)
      (kernelVectors M (s + 1)) (loopCoefficientEquiv M (s + 1) t a) b := by
  intro i hi
  exact (congrArg (shiftedPolynomialEquiv (s + 1 + 1 + t) i.1 hi) (ha i hi)).trans
    (reads_loopCoefficientEquiv M (s + 1) t a i hi)

end HigherToposTheory.WielandTower
