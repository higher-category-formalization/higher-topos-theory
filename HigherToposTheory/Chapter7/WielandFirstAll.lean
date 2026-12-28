module

public import HigherToposTheory.Chapter7.WielandFirstUniversal
import HigherToposTheory.Chapter7.WielandAdemRange

/-!
# First-index Adem relations in every degree

The universal test handles right indices at most the input degree.
Instability covers larger indices, including those arising in composites.
-/

public section

open scoped Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- The first-index Adem relation on every ordinary class. -/
theorem ordinary_first_all (X : SSet.{0}) (i n : ℕ) (hi : 0 < i)
    (x : (ordinarySquares X).grade n) : (ordinarySquares X).AdemAt 1 i n x := by
  rcases le_or_gt i n with h | h
  · exact (universalAdem_iff 1 i n).1 (universalAdem_one i n hi h) X x
  · exact SquareAction.ademAt_of_lt h x

/-- The first-index Adem relation on every pointed class. -/
theorem pointed_first_all (X : SSet.{0}) (p : X _⦋0⦌) (i n : ℕ) (hi : 0 < i)
    (x : (pointedSquares p).grade n) : (pointedSquares p).AdemAt 1 i n x := by
  rcases le_or_gt i n with h | h
  · exact (universalAdem_iff_pointed 1 i n).1 (universalAdem_one i n hi h) X p x
  · exact SquareAction.ademAt_of_lt h x

end HigherToposTheory.WielandTower
