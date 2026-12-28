module

import all HigherToposTheory.Chapter7.WielandWeightBase
import all HigherToposTheory.Chapter7.CyclicNerveSquares
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialEilenbergMacLane SimplicialSteenrod ClassifyingSteenrod

private theorem slots_fixed {i : ℕ} (g : Gaps i) (o : ℕ) (ho : o ≤ 1) :
    takeSlots g o ∘ mate i o = takeSlots g o := by
  funext j
  -- A cut and its mate select the same adjacent gap, including at either endpoint.
  simp only [Function.comp_apply, takeSlots, mate]
  split_ifs <;> congr 1 <;> apply Fin.ext <;>
    simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

end HigherToposTheory.WielandTower.ShuffleWeight
