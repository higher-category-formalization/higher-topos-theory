module

public import HigherToposTheory.Chapter7.WielandSpecializeFixed
public import HigherToposTheory.Chapter7.WielandSpecializeGen
public import HigherToposTheory.Chapter7.WielandSpecializePair

/-!
# The four-output action at the point

In degree zero the fourfold tensor product is generated over ℤ/2 by the
fourth tensor power of the unique vertex. Every permutation fixes this tensor.
-/

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Specialize

open Permutation

/-- Output permutations act trivially in degree zero at the standard point. -/
public theorem trivial_output (g : Exchange.S) : (output g ⦋0⦌).f 0 = 𝟙 _ := by
  obtain ⟨x, hx⟩ := point_gen
  have hp := pair_gen hx hx
  apply ModuleCat.hom_ext
  ext z
  rcases pair_gen hp hp z with rfl | rfl
  · exact map_zero _
  · exact fixed g x

end HigherToposTheory.WielandTower.FourOp.Specialize
