module

public import HigherToposTheory.Chapter7.WielandTwoFormula
import HigherToposTheory.Chapter7.WielandTwoPolynomial
import HigherToposTheory.Chapter7.WielandTwoClosed
import HigherToposTheory.Chapter7.WielandTwoFace

/-!
# The differential of the degree-five correction on each simplex
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The seven faces give the sum of the two triangle expressions. -/
theorem twoPrimitive_faces {m : SimplexCategory} (c : (⦋2⦌ ⟶ m) → ZMod 2)
    (hc : cobdry c = 0) (β : ⦋6⦌ ⟶ m) :
    cobdry (twoPrimitive c) β = twoLeft (triVal c β) + twoRight (triVal c β) := by
  rw [cobdry_zmod2_apply, ← two_polynomial (triVal c β) (triVal_closed c hc β)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  exact congrArg twoCorrection (funext fun i ↦ funext fun j ↦ funext fun k ↦
    triVal_face c β d i j k)

end HigherToposTheory.WielandTower
