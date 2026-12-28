module

public import HigherToposTheory.Chapter7.WielandDoubleCoefficient
public import HigherToposTheory.Chapter7.WielandLoopCoordinateAdd
public import HigherToposTheory.Chapter7.WielandRelativeComposition
public import HigherToposTheory.Chapter7.WielandRelativeLoopSum

/-!
# Addition of double loop coordinates

For HTT Warning 7.2.2.31, the inner cyclic representatives add strictly.
Looping this sum gives a comparison fixed on both interval boundaries and
over the basepoint of the cyclic nerve.
-/

public section

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod

/-- Adding double loops represents the sum of their coefficients in every degree. -/
theorem doubleLoopCoordinate_add (m : ℕ) (a b c : {x : ZMod 2 // m - 1 - 1 = 0 → x = 0})
    (hc : c.val = a.val + b.val) :
    RelCylinder (relativeSides (loopSides b2))
      (emAdd (doubleLoopCoordinate m a) (doubleLoopCoordinate m b)) (doubleLoopCoordinate m c) := by
  cases m with
  | zero =>
    simp only [doubleLoopCoordinate, emAdd_self]
    exact RelCylinder.refl _ _
  | succ n =>
    have h := relative_loopCoboundary_add (loopSides b2) _ _
      ((isLoopAt_iff _ _ _).mp (cyclicLoopCoordinate_loop n a))
      ((isLoopAt_iff _ _ _).mp (cyclicLoopCoordinate_loop n b))
    rw [cyclicLoopCoordinate_add n a b c hc] at h
    exact h.symm_kan

end HigherToposTheory.WielandTower
