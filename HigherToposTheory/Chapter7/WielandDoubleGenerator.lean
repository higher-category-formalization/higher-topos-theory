module

public import HigherToposTheory.Chapter7.WielandDoubleTest
public import HigherToposTheory.Chapter7.WielandDoubleValueAdd
public import HigherToposTheory.Chapter7.WielandDoubleZero

/-!
# Testing a free generator on double loops

For HTT Warning 7.2.2.31, use the same map as in pointed evaluation.
At the shift itself this is still the projection, even though the
double-loop coefficient is forced to vanish.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution

/-- The generator reads its own double loop, with the zero map below the shift. -/
theorem doubleTest_gen {ι : Type} (d : ι → ℕ) (t : ℕ) (i : ι) :
    DoubleTest d t (d i) (freeGen d i)
      (if t ≤ d i then gemProjection (fun j => d j - t) i else emZero (d i - t)) := by
  intro a
  have hv : doubleValue d t (d i) (freeGen d i) a = a i := Subtype.ext (doubleValue_gen d t i a)
  rw [hv]
  split
  · rw [doubleInput_projection]
    exact RelCylinder.refl _ _
  · have hdeg : d i - t - 1 - 1 = 0 := by omega
    have hz : a i = ⟨0, fun _ => rfl⟩ := Subtype.ext ((a i).property hdeg)
    rw [comp_emZero, hz, doubleLoopCoordinate_zero]
    exact RelCylinder.refl _ _

end HigherToposTheory.WielandTower
