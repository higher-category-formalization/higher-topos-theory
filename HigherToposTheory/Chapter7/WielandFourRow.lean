module

public import HigherToposTheory.Chapter7.WielandFourDiagonal

/-!
# Weighted rows of four-face evaluations
-/

@[expose] public section

open CategoryTheory

namespace HigherToposTheory.WielandTower.FourFace

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Weight the four-face diagonal terms by the coefficients of row `j`. -/
noncomputable def row {n : ℕ} {m : SimplexCategory} (b j : ℕ) (c : Co n m) : Co (n + b + 2) m :=
  ∑ s ∈ Finset.range (j + 1), mixWeight j s • diagonal b s c

/-- On a cocycle, the four-face row computes the representative before passing to cohomology. -/
theorem row_eq (b n j : ℕ) {m : SimplexCategoryᵒᵖ} (x : (EM n).obj m) :
    row b j x.1.1 = ((mixRow b n j).app m x).1.1 := by
  simp only [row, mixRow_sum, diagonal_eq]

end HigherToposTheory.WielandTower.FourFace
