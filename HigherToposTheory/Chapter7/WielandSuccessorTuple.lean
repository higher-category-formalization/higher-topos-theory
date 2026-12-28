module

public import HigherToposTheory.Chapter7.WielandMatrixDifferential

/-!
# Reading shifted cyclic classes at the successor stage

For the connecting classes in the tower for HTT Warning 7.2.2.31, the loop
and the shifted product impose different vanishing conditions on paper.
Comparing their values above the shift suffices to recover the entire
cochain, since every remaining shifted coordinate is forced to vanish.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

variable (M : UnstableModule) (s t : ℕ)

/-- Lowering the product degrees by one preserves each coefficient, even in degree zero. -/
theorem loopCoefficientEquiv_next
    (a : ((projectiveResolution M).P (s + 1)).Hom (positivePolynomialTensor (single (s + 1 + t))))
    (i : Σ k, (syzygy M (s + 1)).grade k) :
    (loopCoefficientEquiv M s t a i).val =
      ((resolutionTupleEquiv M (s + 1) (s + 1 + t)).symm a i).val := rfl

/-- The loop output at parameter `t + 1` becomes the source at stage `s + 1`.
Transport the cochain along the shift equality before comparing coordinates. -/
theorem loopCoefficientEquiv_sourceLoopTuple
    (b : ((projectiveResolution M).P (s + 1)).Hom
      (positivePolynomialTensor (single (s + 1 + 1 + t))))
    (i : Σ k, (syzygy M (s + 1)).grade k) :
    (loopCoefficientEquiv M s (t + 1)
      (Eq.ndrec (motive := fun u => ((projectiveResolution M).P (s + 1)).Hom
        (positivePolynomialTensor (single u))) b (Nat.succ_add (s + 1) t)) i).val =
      (sourceLoopTuple M (s + 1) t b i).val := by
  have transport (u v : ℕ) (e : u = v)
      (a : ((projectiveResolution M).P (s + 1)).Hom (positivePolynomialTensor (single u))) :
      ((resolutionTupleEquiv M (s + 1) v).symm
        (Eq.ndrec (motive := fun w => ((projectiveResolution M).P (s + 1)).Hom
          (positivePolynomialTensor (single w))) a e) i).val =
        ((resolutionTupleEquiv M (s + 1) u).symm a i).val := by
    cases e
    rfl
  exact transport _ _ (Nat.succ_add (s + 1) t) b

/-- Test a detected cochain against any tuple reading it, regardless of how the
tuple presents the shifted degrees. Only positive output degrees need testing. -/
theorem cyclicDetection_eq_iff_of_reads
    (c : PClass b2 (gemPoint (generatorDegree M s t)))
    {D : (Σ k, (syzygy M s).grade k) → ℕ} {a : PositiveTuple D}
    {b : ((projectiveResolution M).P s).Hom (positivePolynomialTensor (single t))}
    (h : Reads (coverDegrees M s) t a b) :
    cyclicDetection M s t c = b ↔
      ∀ i, t < i.1 → (cyclicClassEquiv _ c i).val = (a i).val := by
  constructor
  · rintro rfl i hi
    exact (reads_cyclicDetection M s t c i hi).symm.trans (h i hi)
  · intro ha
    change resolutionTupleEquiv M s t (cyclicClassEquiv _ c) = b
    apply (resolutionTupleEquiv M s t).eq_symm_apply.mp
    funext i
    apply Subtype.ext
    by_cases hi : t < i.1
    · have hb := resolutionTupleEquiv_gen M s t ((resolutionTupleEquiv M s t).symm b) i hi
      rw [Equiv.apply_symm_apply] at hb
      exact (ha i hi).trans ((h i hi).symm.trans hb)
    · have hz := (generatorDegree_zero_iff M s t i).mpr (Nat.le_of_not_lt hi)
      exact ((cyclicClassEquiv _ c i).property hz).trans
        (((resolutionTupleEquiv M s t).symm b i).property hz).symm

/-- A shifted output class detects the successor cochain precisely when its
positive coefficients agree with those of the connecting loop. -/
theorem cyclicDetection_eq_iff_loopCoefficientEquiv
    (c : PClass b2 (gemPoint (generatorDegree M (s + 1) (s + 1 + t))))
    (b : ((projectiveResolution M).P (s + 1)).Hom (positivePolynomialTensor (single (s + 1 + t)))) :
    cyclicDetection M (s + 1) (s + 1 + t) c = b ↔
      ∀ i, s + 1 + t < i.1 → (cyclicClassEquiv _ c i).val =
        (loopCoefficientEquiv M s t b i).val :=
  cyclicDetection_eq_iff_of_reads M (s + 1) (s + 1 + t) c (reads_loopCoefficientEquiv M s t b)

/-- The same test for the source of the next loop action, with the resolution
index fixed and the shift increased by one. -/
theorem cyclicDetection_eq_iff_sourceLoopTuple
    (c : PClass b2 (gemPoint (generatorDegree M s (s + 1 + t))))
    (b : ((projectiveResolution M).P s).Hom (positivePolynomialTensor (single (s + 1 + t)))) :
    cyclicDetection M s (s + 1 + t) c = b ↔
      ∀ i, s + 1 + t < i.1 → (cyclicClassEquiv _ c i).val = (sourceLoopTuple M s t b i).val :=
  cyclicDetection_eq_iff_of_reads M s (s + 1 + t) c (reads_sourceLoopTuple M s t b)

end HigherToposTheory.WielandTower
