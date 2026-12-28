module

public import HigherToposTheory.Chapter7.WielandMixPrimitive
public import HigherToposTheory.Chapter7.WielandCochainPath
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Relative vanishing of mixed cup corrections

The mixed primitive vanishes on any subcomplex where its first input vanishes.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X : SSet.{0}} {p q k N : ℕ}

/-- The mixed primitive restricts to zero wherever the first cocycle does. -/
theorem mixPrimitive_zero (A : X.Subcomplex) (h : p + q = N + 1 + k)
    (a : X ⟶ EM p) (b : X ⟶ EM q) (ha : A.ι ≫ a = emZero p) :
    A.ι ≫ mixPrimitive h a b = coZero N := by
  change mixPrimitive h (A.ι ≫ a) (A.ι ≫ b) = _
  rw [ha]
  ext m x
  apply Subtype.ext
  exact cupKFun_zero_left (p := p) (q := q) (k := k + 1) (N := N) (by omega) _

end HigherToposTheory.WielandTower
