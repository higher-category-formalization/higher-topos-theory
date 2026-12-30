module

import HigherToposTheory.Chapter7.WielandDeckRelativeNerveSections

/-! A genuine nonconstant homogeneous 2-simplex determines the nonidentity
arrow of the group chain in the actual relative-nerve free diagram. -/

noncomputable section

open CategoryTheory HigherToposTheory HigherToposTheory.GroupRelativeNerve

namespace HigherToposTheory.Examples.WielandDeckRelativeNerveSections

/-- For the group of order two, the homogeneous coordinates `(1,a,1)`
recover the nontrivial group element on the first edge of the chain. -/
example :
    let G := Multiplicative (ZMod 2)
    let a : G := Multiplicative.ofAdd 1
    let g : Fin 3 → G := fun i => if i = 1 then a else 1
    let z := (groupChainCoordinatesEquiv G 2).symm g
    (show G from z.1.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))) = a := by
  dsimp only
  let G := Multiplicative (ZMod 2)
  let a : G := Multiplicative.ofAdd 1
  let g : Fin 3 → G := fun i => if i = 1 then a else 1
  let z := (groupChainCoordinatesEquiv G 2).symm g
  have hz : groupChainCoordinates G z.1 z.2 = g :=
    (groupChainCoordinatesEquiv G 2).apply_symm_apply g
  change (show G from z.1.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))) = a
  rw [← groupChainCoordinates_map G z.1 z.2, hz]
  decide

end HigherToposTheory.Examples.WielandDeckRelativeNerveSections
