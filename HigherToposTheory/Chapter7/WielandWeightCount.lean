module

import all HigherToposTheory.Chapter7.WielandWeightBase
import all HigherToposTheory.Chapter7.WielandWeightBits
import all HigherToposTheory.Chapter7.CyclicNerveSquares
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialEilenbergMacLane SimplicialSteenrod ClassifyingSteenrod

/-- Count the cuts contributing to the mixed cup product. The even face size
determines the odd one by the degree equation. This adapts the overlap count
in windshower's square calculation (see `CyclicNerveSquares`). -/
private theorem count (p i s t : ℕ) (h : s + t = p + i) :
    cupKFun (k := i) h (bar p s) (bar p t) (𝟙 ⦋p⦌) = ((good p i s).card : ZMod 2) := by
  unfold cupKFun good
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro I _
  by_cases hc : I.card = i + 1 ∧ (evenFaceSet I).card = s + 1
  · rw [dite_eq_left hc, Category.comp_id, Category.comp_id]
    have ho := card_oddFaceSet_of_card_evenFaceSet h hc.1 hc.2
    have he := both_odd_gaps_iff_interior_even I hc.1 hc.2 ho
    simp only [bar, barCocycle2_app_val, hc.1, hc.2, true_and, exists_prop, ← he]
    generalize barEval _ = a
    generalize barEval _ = b
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide
  · rw [dite_eq_right hc, ite_eq_right (fun ⟨hi, he, _⟩ => hc ⟨hi, he⟩)]

end HigherToposTheory.WielandTower.ShuffleWeight
