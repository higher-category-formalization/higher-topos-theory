module

import HigherToposTheory.Chapter7.OrderPatternTypes

/-! Direct-import finite image order embedding controls (HTT Example 7.2.4.21). -/

open HigherToposTheory.OrderPatternTypes

namespace HigherToposTheory.Examples.OrderPatternStockMoving

def mixedTuple (i : Fin 3) : ℕ := if i = 0 then 10 else 3

theorem mixed_order_and_tie :
    ∃ r : Fin 3 → ℝ, r 1 < r 0 ∧ r 1 = r 2 ∧ Agree mixedTuple r := by
  obtain ⟨r, hr⟩ := real_representative mixedTuple
  have h10 : mixedTuple 1 < mixedTuple 0 := by decide
  have h12 : mixedTuple 1 = mixedTuple 2 := by decide
  exact ⟨r, ((agree_iff_lt _ _).mp hr 1 0).mp h10,
    (eq_iff_eq_of_cmp_eq_cmp (hr 1 2)).mp h12, hr⟩

theorem empty_tuple :
    ∃ r : Fin 0 → ℝ, Agree (fun _ : Fin 0 => (0 : ℕ)) r :=
  real_representative _

end HigherToposTheory.Examples.OrderPatternStockMoving
