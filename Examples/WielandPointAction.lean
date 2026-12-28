module

import HigherToposTheory.Chapter7.WielandPointAction
import HigherToposTheory.Chapter7.WielandOrdinaryAdemOne

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialEilenbergMacLane SimplicialSteenrod WielandUnstableSquares

private noncomputable def generator : PointH b2 1 :=
  (SSet.RelativeMorphism.ofSimplex₀ (barCocycle2 1) b2 (zeroVertex (ZMod 2) 1) rfl).homotopyClass

-- Forget the basepoint and evaluate on the alternating 2-simplex.
private theorem generator_sq_eval :
    mod2CohomologyB2Equiv 2 (forgetPoint b2 2 ((pointedSquares b2).sq 1 1 generator)) = 1 := by
  change mod2CohomologyB2Equiv (1 + 1) (forgetPoint b2 (1 + 1) (pointSq b2 1 1 generator)) = 1
  rw [forgetPoint_sq, mod2CohomologySq_B2, Nat.choose_self, Nat.cast_one, one_mul]
  exact mod2CohomologyB2Equiv_barCocycle2 1

private theorem generator_sq_ne_zero : (pointedSquares b2).sq 1 1 generator ≠ 0 := by
  intro h
  have he := generator_sq_eval
  rw [h] at he
  exact one_ne_zero (he.symm.trans ((congrArg (mod2CohomologyB2Equiv 2)
    (map_zero (forgetPointLinear b2 2))).trans (map_zero _)))

private theorem generator_adem_one_one : (pointedSquares b2).AdemAt 1 1 1 generator :=
  (SquareAction.ademAt_iff_of_injective (forgetPointHom b2) (forgetPoint_injective b2)
    1 1 1 generator).mpr (ordinaryAdem_one_one B2 1 _)

end HigherToposTheory.WielandTower
