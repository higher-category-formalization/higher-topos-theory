module

import all HigherToposTheory.Chapter7.WielandScalarInterior
import all HigherToposTheory.Chapter7.WielandScalarEnds
import all HigherToposTheory.Chapter7.WielandScalarBase
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialSteenrod SimplicialEilenbergMacLane

/-- Only the two endpoint faces contribute. Deleting the first flips both initial bits. -/
private theorem diff (p i s t : ℕ) (h : s + t = p + i) (x y : ZMod 2) :
    cobdry (cupKFun (N := p) (k := i) h (alt (p+1) s x) (alt (p+1) t y)) (𝟙 ⦋p+1⦌) =
      coeff p i s t h x y + coeff p i s t h (x+1) (y+1) := by
  rw [cobdry_zmod2_apply]
  simp only [Category.comp_id]
  rw [← Finset.sum_subset (Finset.subset_univ {Fin.last (p+1), 0})]
  · rw [Finset.sum_pair (by simp : Fin.last (p+1) ≠ 0), last, first]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact interior p i s t h x y j hj.2 hj.1

end HigherToposTheory.WielandTower.ShuffleWeight
