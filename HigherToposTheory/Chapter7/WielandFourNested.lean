module

public import HigherToposTheory.Chapter7.WielandFourFlat
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower.FourFace

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The four-face formula computes the cup product of the two squares,
including when either square vanishes by instability. -/
theorem nested_eq {n N : ℕ} {m : SimplexCategory} (i j k : ℕ)
    (h : n + i + (n + j) = N + k) (c : Co n m) :
    nested i j k h c = cupKFun h (steenrodSqFun i n c) (steenrodSqFun j n c) := by
  by_cases hi : i ≤ n
  · by_cases hj : j ≤ n
    · rw [nested, ite_eq_left ⟨hi, hj⟩, readFlat h (by omega) (by omega)]
      simp only [steenrodSqFun, dite_eq_left hi, dite_eq_left hj]
    · simp [nested, hj, steenrodSqFun, cupKFun_zero_right]
  · simp [nested, hi, steenrodSqFun, cupKFun_zero_left]

end HigherToposTheory.WielandTower.FourFace
