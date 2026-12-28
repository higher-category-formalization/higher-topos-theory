module

public import HigherToposTheory.Chapter7.WielandPairAction
public import HigherToposTheory.Chapter7.WielandAdemRight
import Mathlib.Algebra.BigOperators.Pi

/-!
# The Adem sum on a product of square actions

For the tuple test in the Sullivan argument for HTT Warning 7.2.2.31,
we separate the two coordinates before assuming any Adem relations.
-/

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- The right side of an Adem relation evaluates componentwise. -/
public theorem pair_right (M N : SquareAction) (a b n : ℕ) (x : M.grade n) (y : N.grade n) :
    ademRight (pairAction M N) a b n (x, y) =
      (ademRight M a b n x, ademRight N a b n y) := by
  simp only [ademRight, pair_composite, prod_mk_sum]
  rfl

end HigherToposTheory.WielandTower
