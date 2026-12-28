module

public import HigherToposTheory.Chapter7.WielandDoubleKernel
public import HigherToposTheory.Chapter7.WielandDoubleMatrix
public import HigherToposTheory.Chapter7.WielandDoubleResolution
public import HigherToposTheory.Chapter7.WielandDoubleTarget

/-!
# The outgoing matrix reads a coboundary on double loops

Apply the tuple calculation at the two-degree shift. The kernel equation
is needed only in positive shifted degrees.
-/

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- A primitive of the given loop coefficient supplies the family read by
the outgoing free matrix. -/
theorem doubleReads_differential (M : UnstableModule) (s t : ℕ)
    {g : gem (generatorDegree M (s + 1) (s + t)) ⟶ gem (generatorDegree M (s + 2) (s + t))}
    (hg : ReadsDoubleMatrix (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t)
      (kernelVectors M (s + 1)) g)
    (b : ((projectiveResolution M).P (s + 1)).Hom (positivePolynomialTensor (single (s + 2 + t))))
    (a : ((projectiveResolution M).P (s + 2)).Hom (positivePolynomialTensor (single (s + 2 + t))))
    (ha : ∀ i : Σ k, (syzygy M (s + 2)).grade k,
      s + 2 + t < i.1 → b.map i.1 ((kerIn (coverMap (syzygy M (s + 1)))).map i.1 i.2) =
        a.map i.1 (freeGen (coverDegrees M (s + 2)) i)) :
    DoubleReads (gemPoint _) _ g (generatorDegree M (s + 2) (s + 1 + t))
      (loopCoefficientEquiv M (s + 1) t a) := by
  unfold ReadsDoubleMatrix at hg
  rw [show s + t + 1 + 1 = s + 2 + t by omega] at hg
  refine hg (sourceDoubleTuple M s t b) b (doubleTarget M s t a)
    (reads_sourceDoubleTuple M s t b) ?_ _ _ (doubleTarget_val M s t a)
  intro i hi
  exact (readsOn_doubleKernel M s t b a ha i hi).trans (doubleTarget_val M s t a i).symm

end HigherToposTheory.WielandTower
