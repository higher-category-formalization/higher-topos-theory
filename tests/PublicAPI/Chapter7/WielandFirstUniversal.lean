module

import HigherToposTheory

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

example : List Lean.Name :=
  [``universalAdem_one_iff, ``universalAdem_one,
    ``remainingAdem_iff_higher, ``remainingAdem_iff_two_le]

-- On the degree-five universal class, Sq¹ Sq² gives Sq³.
example :
    Quotient.mk (cocycleSetoid (EM 5) 8) (steenrodSq 2 5 ≫ steenrodSq 1 7) =
      Quotient.mk (cocycleSetoid (EM 5) 8) (steenrodSq 3 5) := by
  simpa only [ite_eq_left (show Even 2 by decide), Category.id_comp] using
    (universalAdem_one_iff (by decide : 0 < 2)).mp (universalAdem_one 2 5 (by decide) (by decide))

-- In the same degree, Sq¹ Sq³ vanishes.
example :
    Quotient.mk (cocycleSetoid (EM 5) 9) (steenrodSq 3 5 ≫ steenrodSq 1 8) =
      Quotient.mk (cocycleSetoid (EM 5) 9) (emZero 9) := by
  simpa only [ite_eq_right (show ¬ Even 3 by decide), Category.id_comp] using
    (universalAdem_one_iff (by decide : 0 < 3)).mp (universalAdem_one 3 5 (by decide) (by decide))

end HigherToposTheory.WielandTower
