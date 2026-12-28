module

public import HigherToposTheory.Chapter7.WielandCyclicLoopCoordinate
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Changing the target degree of cyclic loops

To compare a square on loops with the loop of a square, we identify the
degrees `n + 1 + i` and `n + i + 1`. This preserves the representative of
each coefficient and reflects homotopies fixed on the loop sides.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialEilenbergMacLane SimplicialSteenrod

/-- Transport depends only on the coefficient, even when its vanishing
condition is expressed in two different degrees. -/
theorem cyclicLoopCoordinate_eqToHom {m n : ℕ} (h : m = n)
    (a : {a : ZMod 2 // m - 1 = 0 → a = 0})
    (b : {b : ZMod 2 // n - 1 = 0 → b = 0}) (hab : a.val = b.val) :
    cyclicLoopCoordinate m a ≫ eqToHom (congrArg EM h) = cyclicLoopCoordinate n b := by
  subst n
  rw [eqToHom_refl, Category.comp_id, Subtype.ext hab]

/-- Changing the target degree preserves and reflects cylinders relative
to any subcomplex, in particular all three sides of a pointed loop. -/
theorem relCylinder_eqToHom_iff {X : SSet.{0}} {A : X.Subcomplex} {m n : ℕ}
    (h : m = n) (f g : X ⟶ EM m) :
    RelCylinder A (f ≫ eqToHom (congrArg EM h)) (g ≫ eqToHom (congrArg EM h)) ↔
      RelCylinder A f g := by
  subst n
  simp only [eqToHom_refl, Category.comp_id]

end HigherToposTheory.WielandTower
