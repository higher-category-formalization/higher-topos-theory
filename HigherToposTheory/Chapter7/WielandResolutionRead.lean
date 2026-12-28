module

public import HigherToposTheory.Chapter7.WielandMatrixAction

/-!
# Reading cyclic and loop coefficients on the free resolution

For the matrix action in the tower for HTT Warning 7.2.2.31, cyclic classes
and loops use the same generator evaluation formula. Looping raises the
cochain shift by one while preserving each coordinate value.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

variable (M : UnstableModule) (s t : ℕ)

/-- The detected cochain reads the cyclic class on every generator above the shift. -/
theorem reads_cyclicDetection (a : PClass b2 (gemPoint (generatorDegree M s t))) :
    Reads (fun i : Σ k, (syzygy M s).grade k => i.1) t
      (cyclicClassEquiv _ a) (cyclicDetection M s t a) :=
  resolutionTupleEquiv_gen M s t (cyclicClassEquiv _ a)

/-- The loop tuple reads the given cochain on generators above the next shift. -/
theorem reads_loopCoefficientEquiv
    (b : ((projectiveResolution M).P (s + 1)).Hom (positivePolynomialTensor (single (s + 1 + t)))) :
    Reads (fun i : Σ k, (syzygy M (s + 1)).grade k => i.1) (s + 1 + t)
      (loopCoefficientEquiv M s t b) b := by
  intro i hi
  have h := resolutionTupleEquiv_gen M (s + 1) (s + 1 + t)
    ((resolutionTupleEquiv M (s + 1) (s + 1 + t)).symm b) i hi
  rw [Equiv.apply_symm_apply] at h
  exact h

end HigherToposTheory.WielandTower
