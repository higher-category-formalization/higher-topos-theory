module

public import HigherToposTheory.Chapter7.WielandFourBase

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

end HigherToposTheory.WielandTower.FourFace
