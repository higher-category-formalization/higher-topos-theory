module

public import HigherToposTheory.Chapter7.WielandMatrixDifferential

/-!
# Consecutive kernel vectors in the Wieland tower

For HTT Warning 7.2.2.31, exactness kills each column of the next differential
even after evaluating the current differential in an arbitrary unstable module.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- The next kernel vector is the image of a free generator, hence a cycle. -/
theorem kernelVectors_boundary (M : UnstableModule) (s : ℕ)
    (i : Σ k, (syzygy M (s + 2)).grade k) :
    ((projectiveResolution M).d s).map i.1 (kernelVectors M (s + 1) i) = 0 := by
  unfold kernelVectors
  rw [← projectiveResolution_d_gen M (s + 1) i]
  exact ((projectiveResolution M).exact s i.1).apply_apply_eq_zero _

/-- A cochain pulled back along the differential vanishes on the next kernel vectors. -/
theorem precomp_kernelVectors (M : UnstableModule) (s : ℕ) {N : UnstableModule}
    (a : ((projectiveResolution M).P s).Hom N)
    (i : Σ k, (syzygy M (s + 2)).grade k) :
    (BrownGitler.precomp ((projectiveResolution M).d s) a).map i.1
      (kernelVectors M (s + 1) i) = 0 :=
  (congrArg (a.map i.1) (kernelVectors_boundary M s i)).trans (map_zero _)

end HigherToposTheory.WielandTower
