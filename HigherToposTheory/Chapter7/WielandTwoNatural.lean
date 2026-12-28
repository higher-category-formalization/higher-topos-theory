module

public import HigherToposTheory.Chapter7.WielandTwoFormula

/-!
# Naturality of the degree-two Adem correction

Restriction acts on each triangle before the correction polynomial is evaluated.
Neither naturality nor vanishing at zero requires a cocycle condition.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The correction commutes with restriction along any simplex map. -/
lemma twoPrimitive_comp {m l : SimplexCategory} (c : (⦋2⦌ ⟶ m) → ZMod 2)
    (θ : l ⟶ m) (β : ⦋5⦌ ⟶ l) :
    twoPrimitive (fun α => c (α ≫ θ)) β = twoPrimitive c (β ≫ θ) := by
  apply congrArg twoCorrection
  funext i j k
  simp only [triVal, Category.assoc]

/-- The correction vanishes on the zero cochain. -/
lemma twoPrimitive_zero {m : SimplexCategory} :
    twoPrimitive (0 : (⦋2⦌ ⟶ m) → ZMod 2) = 0 := by
  funext β
  simp [twoPrimitive, twoCorrection, triVal]

end HigherToposTheory.WielandTower
