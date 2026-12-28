module

public import HigherToposTheory.Chapter7.WielandUnaryFirstSquare
public import HigherToposTheory.Chapter7.WielandSingleBit
public import HigherToposTheory.Chapter7.WielandPointRepresentative
import HigherToposTheory.Chapter7.WielandFirstSquareStable
import HigherToposTheory.Chapter7.WielandOneSquareNonzero

/-!
# Nonvanishing of the first square

For HTT Warning 7.2.2.31, successive suspensions carry the first square
of a positive-degree generator to the nonzero cup square in degree two.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {n : ℕ}

/-- The first square of the pointed fundamental class is nonzero in every
positive generator degree. -/
theorem unary_first_nonzero (hn : 0 < n) : unaryFirstSquare n ≠ 0 := by
  change 1 ≤ n at hn
  induction n, hn using Nat.le_induction with
  | base => exact one_square_nonzero
  | succ n _ ih =>
    intro h
    apply ih
    rw [← unary_first_suspends n, h, map_zero]

/-- The bit at positions zero and two separates any pointed representatives
of the first square and the zero class. -/
theorem unary_first_bit_ne (hn : 0 < n) {f g : EM n ⟶ EM (n+1)}
    (hf : f.app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) (n+1))
    (hg : g.app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) (n+1))
    (hs : pointRep _ f hf = unaryFirstSquare n) (hz : pointRep _ g hg = 0) :
    profileEval f (pairProfile 0 2) ≠ profileEval g (pairProfile 0 2) := by
  intro h
  have e : f = g := single_bit_injective n h
  subst g
  exact unary_first_nonzero hn (hs.symm.trans hz)

end HigherToposTheory.WielandTower
