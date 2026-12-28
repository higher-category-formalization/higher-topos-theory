module

public import HigherToposTheory.Chapter7.WielandFreeValues
public import HigherToposTheory.Chapter7.WielandPositiveTuple
public import HigherToposTheory.Chapter7.WielandShiftCoordinate

/-!
# Positive tuples as maps from free unstable modules

For the Sullivan tower in HTT Warning 7.2.2.31, each generator contributes
its own coordinate, even when degrees repeat. At or below the shift the
pointedness condition forces the coordinate to vanish.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {ι : Type} (d : ι → ℕ) (t : ℕ)

/-- Convert each coefficient to a vector in its generator degree and extend freely. -/
noncomputable def tupleHomEquiv :
    PositiveTuple (fun i => d i - t) ≃ (freeOn d).Hom (positivePolynomialTensor (single t)) :=
  (Equiv.piCongrRight fun i => shiftCoordinate t (d i)).trans
    (freeValueEquiv d (positivePolynomialTensor (single t)))

/-- Evaluation on a generator recovers its shifted coordinate. -/
theorem tupleHomEquiv_gen (a : PositiveTuple (fun i => d i - t)) (i : ι) :
    (tupleHomEquiv d t a).map (d i) (freeGen d i) = shiftCoordinate t (d i) (a i) :=
  freeValueEquiv_gen d (positivePolynomialTensor (single t))
    (fun j => shiftCoordinate t (d j) (a j)) i

/-- The zero tuple induces the zero map in every degree. -/
theorem tupleHomEquiv_zero (k : ℕ) (v : (freeOn d).grade k) :
    (tupleHomEquiv d t (fun _ => ⟨0, by simp⟩)).map k v = 0 := by
  change (freeValueEquiv d (positivePolynomialTensor (single t))
    (fun i => shiftCoordinate t (d i) ⟨0, by simp⟩)).map k v = 0
  simp only [shiftCoordinate_zero, freeValueEquiv_zero]

end HigherToposTheory.WielandTower
