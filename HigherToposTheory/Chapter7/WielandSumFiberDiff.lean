module

public import HigherToposTheory.Chapter7.WielandSumFiberFree
import HigherToposTheory.Chapter7.WielandSumFiberExt
import HigherToposTheory.Chapter7.WielandSumFiberPull

/-!
# Additivity of the first differential on vertices

For the unshifted comparison in HTT Warning 7.2.2.31, each degree-zero
coordinate of the differential reads a free class on the initial product.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SumFiber

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open VertexMix GEMBasis SeedKernel StartTower JointTower

variable {Z : SSet.{0}} {z : Z _⦋0⦌}

local notation "M" => input z 0
local notation "d" => coverDegrees M 0
local notation "F" => generatorDegree M 1 0

/-- The evaluated first differential preserves sums of vertices. -/
theorem q_add (E : Evaluated z) (x y : (gem d) _⦋0⦌) :
    E.R.q.app _ (vadd d x y) = vadd F (E.R.q.app _ x) (E.R.q.app _ y) := by
  apply gem_ext_zero F
  rintro ⟨k, v⟩ h
  have hk : k = 0 := (generatorDegree_apply M 1 0 ⟨k, v⟩).symm.trans h
  subst k
  refine Eq.trans ?_ (coord_add F ⟨0, v⟩ h _ _).symm
  let q := RelativeMorphism.ofSimplex₀ E.R.q (gemPoint d) (gemPoint F) E.R.hq.point
  have pull := ev_pull_cast q h (cls F ⟨0, v⟩)
  have read : cast (congrArg (PointH (gemPoint d)) h)
      (pointPullLinear q _ (cls F ⟨0, v⟩)) =
      E.A.map 0 (kernelVectors M 0 ⟨0, v⟩) (Nat.zero_le _) :=
    E.coordinates ⟨0, v⟩ (Nat.zero_le _)
  rw [read] at pull
  exact (pull _).symm.trans ((eval_add E _ x y).trans (congrArg₂ (· + ·) (pull x) (pull y)))

end HigherToposTheory.WielandTower.SumFiber
