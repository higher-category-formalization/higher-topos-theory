module

public import HigherToposTheory.Chapter7.WielandSeedKernelData
public import HigherToposTheory.Chapter7.WielandEMDiscrete

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SumFiber

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SeedKernel StartTower SimplicialEilenbergMacLane

variable {Z : SSet.{0}} {z : Z _⦋0⦌}

/-- The initial comparison lands strictly over the base vertex of the first
differential, so its values can be added before lifting to the fiber. -/
theorem j_null (E : Evaluated z) (x : Z _⦋0⦌) :
    E.R.q.app _ (E.R.j.map.app _ x) = gemPoint (generatorDegree (input z 0) 1 0) := by
  have agree {n : ℕ} {f g : Z ⟶ EM n} (h : RelCylinder (.ofSimplex z) f g) :
      f.app _ x = g.app _ x := by
    cases n with
    | zero => rw [(relCylinder_em_zero_iff _ _ _).mp h]
    | succ k => exact @Subsingleton.elim _ (subsingleton_cocycles_obj (Nat.zero_lt_succ k)) _ _
  funext i
  exact agree (E.R.null.postcomp (gemProjection _ i))

end HigherToposTheory.WielandTower.SumFiber
