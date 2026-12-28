module

public import HigherToposTheory.Chapter7.WielandCylinderAdd
public import HigherToposTheory.Chapter7.WielandDoubleSum
public import HigherToposTheory.Chapter7.WielandDoubleTest
public import HigherToposTheory.Chapter7.WielandDoubleValueAdd
public import HigherToposTheory.Chapter7.WielandDoubleZero

/-!
# Zero and addition for double-loop tests

For the free induction in HTT Warning 7.2.2.31, add the two relative cylinders
and then compare the sum of their endpoints with the chosen double loop.
Both steps fix the same interval boundaries and basepoint.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution

variable {ι : Type}

/-- The zero map passes the double-loop test in every shifted degree. -/
theorem doubleTest_zero (d : ι → ℕ) (t k : ℕ) : DoubleTest d t k 0 (emZero (k - t)) := by
  intro a
  have hz : doubleValue d t k 0 a = ⟨0, fun _ => rfl⟩ := Subtype.ext (doubleValue_zero d t k a)
  rw [comp_emZero, hz, doubleLoopCoordinate_zero]
  exact RelCylinder.refl _ _

/-- Adding the tested maps realizes the sum on every double-loop tuple. -/
theorem DoubleTest.add {d : ι → ℕ} {t k : ℕ} {v w : (freeOn d).grade k}
    {q r : gem (fun i => d i - t) ⟶ EM (k - t)}
    (h : DoubleTest d t k v q) (h2 : DoubleTest d t k w r) :
    DoubleTest d t k (v + w) (emAdd q r) := by
  intro a
  rw [comp_emAdd]
  exact ((h a).emAdd (h2 a)).trans_kan
    (doubleLoopCoordinate_add _ _ _ _ (doubleValue_add d t k v w a))

end HigherToposTheory.WielandTower
