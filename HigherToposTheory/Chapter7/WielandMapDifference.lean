module

public import HigherToposTheory.Chapter7.BrownGitlerDetection

/-!
# Differences of unstable module maps

In the dimension shift for Strom's Theorem 19, subtracting a composite from
a lift gives a correction whose image in the quotient vanishes.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

open BrownGitler

variable {A B C : UnstableModule}

/-- Subtract two maps grade by grade. Linearity of the squares preserves compatibility. -/
def difference (f g : A.Hom B) : A.Hom B where
  map k := f.map k - g.map k
  comm_sq i k x := by simp only [LinearMap.sub_apply, f.comm_sq, g.comm_sq, map_sub]

/-- Evaluate the difference in a single grade. -/
@[simp] theorem difference_apply (f g : A.Hom B) (k : ℕ) (x : A.grade k) :
    (difference f g).map k x = f.map k x - g.map k x := rfl

/-- Precomposition distributes over the difference. -/
theorem precomp_difference (i : A.Hom B) (f g : B.Hom C) :
    precomp i (difference f g) = difference (precomp i f) (precomp i g) := rfl

/-- Postcomposition distributes over the difference. -/
theorem difference_precomp (f g : A.Hom B) (p : B.Hom C) :
    precomp (difference f g) p = difference (precomp f p) (precomp g p) := by
  simp only [precomp, difference, LinearMap.comp_sub]

end HigherToposTheory.WielandUnstableSquares.TensorResolution
