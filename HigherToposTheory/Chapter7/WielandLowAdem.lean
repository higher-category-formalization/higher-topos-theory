module

public import HigherToposTheory.Chapter7.WielandPointAdem
import HigherToposTheory.Chapter7.WielandAdemRange
import HigherToposTheory.Chapter7.WielandOrdinaryAdemOne

/-!
# Low-degree Adem relations on pointed classes

For the square action used in the approach to HTT Warning 7.2.2.31,
all inadmissible pairs hold through input degree one. The remaining
universal tests have `0 < a < 2 * b` and `2 ≤ b ≤ n`. In degree two,
the test for `(1, 2)` asks for the vanishing of a single composite.
-/

public section

open scoped Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- Through degree one, the only positive pair surviving instability is (1, 1). -/
theorem universalAdem_of_le_one {a b n : ℕ} (hab : a < 2 * b) (hn : n ≤ 1) :
    UniversalAdem a b n := by
  unfold UniversalAdem
  by_cases h : n < b
  · exact SquareAction.ademAt_of_lt h _
  by_cases ha : a = 0
  · subst a
    exact SquareAction.ademAt_zero _ _ _ _
  have ea : a = 1 := by omega
  have eb : b = 1 := by omega
  subst a b
  exact ordinaryAdem_one_one _ _ _

/-- Every pointed class of degree zero or one satisfies each inadmissible relation. -/
theorem pointedAdemAt_of_le_one {X : SSet.{0}} (x : X _⦋0⦌) {a b n : ℕ}
    (hab : a < 2 * b) (hn : n ≤ 1) (v : PointH x n) :
    (pointedSquares x).AdemAt a b n v :=
  (universalAdem_iff_pointed a b n).1 (universalAdem_of_le_one hab hn) X x v

/-- The sole term on the right is Sq³ Sq⁰, which vanishes in input degree two. -/
theorem pointedAdemAt_one_two_iff {X : SSet.{0}} (x : X _⦋0⦌) (v : PointH x 2) :
    (pointedSquares x).AdemAt 1 2 2 v ↔ pointSq x 1 4 (pointSq x 2 2 v) = 0 := by
  simp [SquareAction.AdemAt, SquareAction.composite,
    (pointedSquares x).unstable (show 2 < 3 by decide)]
  rfl

/-- The first remaining universal test can be evaluated on the pointed identity. -/
theorem universalAdem_one_two_iff :
    UniversalAdem 1 2 2 ↔ pointSq _ 1 4 (pointSq _ 2 2 (pointedGenerator 2)) = 0 := by
  rw [← pointedAdemAt_one_two_iff, pointedAdemAt_iff, forgetPoint_pointedGenerator]
  rfl

end HigherToposTheory.WielandTower
