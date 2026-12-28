module

public import HigherToposTheory.Chapter7.WielandZeroGEMData
import HigherToposTheory.Chapter7.WielandZeroGEMDelta
import HigherToposTheory.Chapter7.WielandZeroGEMSum
import HigherToposTheory.Chapter7.WielandZeroGEMMul
import HigherToposTheory.Chapter7.WielandZeroGEMSep

/-!
# Degree-zero classes on finite products of discrete Eilenberg–MacLane spaces

For HTT Warning 7.2.2.31, interpolate the vertex function of a pointed
representative. Evaluation determines the map into degree zero.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.ZeroGEM

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open FiniteGEM SeedCup SimplicialEilenbergMacLane

/-- The coordinate projections generate every pointed degree-zero class. -/
theorem degree_zero (ι : Type) [Finite ι] (a : PointH (gemPoint (deg0 ι)) 0) :
    Hull (Coord (deg0 ι)) 0 a := by
  obtain ⟨F, rfl⟩ := a.eq_homotopyClass
  have hp : F.map.app _ (gemPoint (deg0 ι)) = zeroVertex (ZMod 2) 0 :=
    (pointedMapEquiv _ _ F).property
  have hz : emEval F.map (gemPoint (deg0 ι)) = 0 := by
    unfold emEval
    rw [hp]
    rfl
  let := vertices_finite ι
  have hd := delta (gemPoint (deg0 ι)) (Real ι) (real_add ι) (real_mul ι)
    (real_sep ι) (real_base ι)
  obtain ⟨g, hg, hgen, he⟩ := interpolate (gemPoint (deg0 ι)) (Real ι)
    (real_zero ι) (real_add ι) hd (emEval F.map) hz
  have heq : g = F.map := emEval_ext (congrFun he)
  subst g
  exact hgen

end HigherToposTheory.WielandTower.ZeroGEM
