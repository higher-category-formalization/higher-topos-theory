module

public import HigherToposTheory.Chapter7.WielandSumFiberAdd
public import HigherToposTheory.Chapter7.WielandGEMBasisFree
import HigherToposTheory.Chapter7.WielandSumFiberPull

/-!
# Evaluating the section over a sum of vertices

For HTT Warning 7.2.2.31, the degree-zero section values on the first
unshifted fiber are determined by the projected vertex. On a sum of two
input images, each value reads the corresponding sum in `ZMod 2`.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SumFiber

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open VertexMix SeedKernel SeedCup GEMBasis StartTower JointTower

variable {Z : SSet.{0}} {z : Z _⦋0⦌}

local notation "d" => coverDegrees (input z 0) 0
local notation "F" => generatorDegree (input z 0) 1 0

/-- Every lift of the sum reads the sum of the two vertex evaluations. -/
theorem value_add_vertex {E : Evaluated z} (D : Split E) (x y : Z _⦋0⦌)
    (t : (fiberOf E.R.q (gemPoint F) (pathStart _) (pathEnd _)) _⦋0⦌)
    (ht : (projection E.R.stage).map.app _ t =
      vadd d (E.R.j.map.app _ x) (E.R.j.map.app _ y))
    (a : PointH z 0) : ev (D.value 0 a) t = ev a x + ev a y := by
  let i : Σ k, (input z 0).grade k := ⟨0, fun _ => a⟩
  have hp : pointPullLinear (projection E.R.stage) 0 (cls d i) = D.value 0 a :=
    projection_value D i
  have read (u : Z _⦋0⦌) : ev (cls d i) (E.R.j.map.app _ u) = ev a u := by
    have over : (projection E.R.stage).map.app _ (E.R.b.map.app _ u) =
        E.R.j.map.app _ u := congrArg (fun f => f.app _ u) E.R.over
    rw [← over, ← ev_pull, hp, ← ev_pull, D.left_value]
  rw [← hp, ev_pull, ht, ← read x, ← read y]
  exact coord_add d i rfl _ _

end HigherToposTheory.WielandTower.SumFiber
