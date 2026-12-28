module

public import HigherToposTheory.Chapter7.WielandPointAdem
import HigherToposTheory.Chapter7.WielandAdemRange
import HigherToposTheory.Chapter7.WielandOrdinaryAdemOne
import HigherToposTheory.Chapter7.WielandGlobalAdem
import HigherToposTheory.Chapter7.WielandExtractBase

/-!
# Ordinary Adem relations from the remaining universal tests

For the Sullivan argument in HTT Warning 7.2.2.31, pull back the universal
relations to arbitrary ordinary classes, including on unpointed sources.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares SimplicialSteenrod SimplicialEilenbergMacLane

/-- The remaining universal tests suffice for the ordinary square action. -/
theorem ordinary_of_remaining (h : RemainingAdem) (X : SSet.{0}) :
    (ordinarySquares X).Adem := by
  rw [SquareAction.adem_iff_forall]
  intro a b hab n x
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact SquareAction.ademAt_zero _ b n x
  rcases lt_or_ge n b with hn | hn
  · exact SquareAction.ademAt_of_lt hn x
  by_cases hb : 2 ≤ b
  · exact (universalAdem_iff a b n).mp (h a b n ha hab hb hn) X x
  have ea : a = 1 := by omega
  have eb : b = 1 := by omega
  subst a b
  exact ordinaryAdem_one_one X n x

end HigherToposTheory.WielandTower
