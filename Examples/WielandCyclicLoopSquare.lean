module

import HigherToposTheory.Chapter7.WielandCyclicLoopProjection

/-!
# Squares on loops in a product with factors in degrees zero and four

The degree-four factor contributes a degree-three coefficient after looping.
In particular Sq¹ detects the shift since 3 is odd and 4 is even.
-/

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialEilenbergMacLane SimplicialSteenrod

private def degrees : Bool → ℕ
  | false => 0
  | true => 4

private def coeffs : PositiveTuple (fun j => degrees j - 1)
  | false => ⟨0, fun _ => rfl⟩
  | true => ⟨1, by decide⟩

private noncomputable def projectedSq (j : Bool) (i : ℕ) :
    PClass b2 (loopPoint (zeroVertex (ZMod 2) (degrees j + i))) :=
  let f := gemProjection degrees j ≫ steenrodSq i (degrees j)
  let x := gemPoint degrees
  let y := zeroVertex (ZMod 2) (degrees j + i)
  let hf : f.app _ x = y := steenrodSq_point i (degrees j)
  pushClass (loopMap f x y hf) (loopMap_point f x y hf) (cyclicLoopClass degrees coeffs)

-- Even with a positive target degree, the discrete factor contributes zero.
example : projectedSq false 2 = (cyclicEMLoop 2 ⟨0, fun _ => rfl⟩).homotopyClass :=
  cyclicLoopClass_projection_sq degrees false 2 coeffs ⟨0, fun _ => rfl⟩ (by decide)

example : projectedSq true 0 = (cyclicEMLoop 4 ⟨1, by decide⟩).homotopyClass :=
  cyclicLoopClass_projection_sq degrees true 0 coeffs ⟨1, by decide⟩ (by decide)

example : projectedSq true 1 = (cyclicEMLoop 5 ⟨1, by decide⟩).homotopyClass ∧
    (Nat.choose (degrees true) 1 : ZMod 2) * (coeffs true).val = 0 :=
  ⟨cyclicLoopClass_projection_sq degrees true 1 coeffs ⟨1, by decide⟩ (by decide), by decide⟩

-- The top square is Sq³. Already Sq⁴ is unstable.
example : projectedSq true 3 = (cyclicEMLoop 7 ⟨1, by decide⟩).homotopyClass :=
  cyclicLoopClass_projection_sq degrees true 3 coeffs ⟨1, by decide⟩ (by decide)

example : projectedSq true 4 = (cyclicEMLoop 8 ⟨0, fun _ => rfl⟩).homotopyClass :=
  cyclicLoopClass_projection_sq degrees true 4 coeffs ⟨0, fun _ => rfl⟩ (by decide)

end HigherToposTheory.WielandTower
