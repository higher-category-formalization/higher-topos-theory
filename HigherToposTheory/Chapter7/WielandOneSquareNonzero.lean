module

public import HigherToposTheory.Chapter7.WielandFundamentalSquare
import HigherToposTheory.Chapter7.WielandCupAnnihilation
import HigherToposTheory.Chapter7.WielandCupDiagonal
import HigherToposTheory.Chapter7.WielandCycleLinear
import HigherToposTheory.Chapter7.WielandEdgeWord
import HigherToposTheory.Chapter7.WielandOneCupStep
import HigherToposTheory.Chapter7.WielandOneSquareCycle

/-!
# Detecting the square of the degree-one class

For HTT Warning 7.2.2.31, the triangle with consecutive edges labelled
one detects the suspension of the first square on the degree-two space.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The cup square of the pointed identity evaluates to one on the cycle `11`. -/
theorem one_square_nonzero : fundamentalSquare 1 ≠ 0 := by
  let z := zeroVertex (ZMod 2) 1
  let σ := edgeWord (fun _ : Fin 2 => 1)
  obtain ⟨L, hL⟩ := exists_cycle_linear (m := 1) z (fun _ : Fin 1 => σ) (by
    intro c
    rw [Fin.sum_univ_one]
    exact one_square_cycle c)
  have hc := cup_point z (𝟙 (EM 1)) (𝟙 (EM 1)) rfl rfl
  have h : L (fundamentalSquare 1) = 1 := by
    rw [fundamentalSquare, ← cup_diagonal z (𝟙 (EM 1)) rfl hc, hL, Fin.sum_univ_one]
    refine one_cup_step (𝟙 (EM 1)) ?_ σ (fun i => edgeWord_edge _ i)
    intro x hx
    change x.1.1 (𝟙 _) = 1
    simpa only [SimplexCategory.mkOfSucc_eq_id] using hx 0
  intro he
  rw [he, map_zero] at h
  exact zero_ne_one h

end HigherToposTheory.WielandTower
