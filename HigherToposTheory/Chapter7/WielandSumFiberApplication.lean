module

public import HigherToposTheory.Chapter7.WielandSumFiberDiff
public import HigherToposTheory.Chapter7.WielandSumFiberNull
public import HigherToposTheory.Chapter7.WielandSumFiberSection
public import HigherToposTheory.Chapter7.WielandSumFiberCross
public import HigherToposTheory.Chapter7.WielandSumFiberRank
public import HigherToposTheory.Chapter7.WielandVertexMixApplication

/-!
# An obstruction to the unshifted initial comparison

For HTT Warning 7.2.2.31, a sum of two source vertices lifts to the first
fiber. Multiplicativity there forces all nonzero pointed degree-zero
classes to agree. This necessary condition concerns the unshifted seed.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SumFiber

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SeedKernel JointTower StartTower SeedCup SeedBasis GEMBasis VertexMix

variable {Z : SSet.{0}} {z : Z _⦋0⦌} {E : Evaluated z}

local notation "d" => coverDegrees (input z 0) 0
local notation "F" => generatorDegree (input z 0) 1 0

/-- A single fiber vertex realizes the sum of the two evaluation functionals. -/
theorem sum_vertex (D : Split E) (x y : Z _⦋0⦌) :
    ∃ t, ∀ a : PointH z 0, ev (D.value 0 a) t = ev a x + ev a y := by
  let v := vadd d (E.R.j.map.app _ x) (E.R.j.map.app _ y)
  have hv : E.R.q.app _ v = gemPoint F := by
    unfold v
    rw [q_add, j_null, j_null, vadd_zero]
  exact ⟨fiberPoint E.R.q v (gemPoint F) hv, value_add_vertex D x y _ rfl⟩

/-- The kernel condition permits at most one nonzero degree-zero class,
without any assumptions on higher cohomology or finiteness. -/
theorem small_of_kernel (E : Evaluated z) (hk : E.R.Kernel) :
    ∃ u : PointH z 0, ∀ a, a = 0 ∨ a = u := by
  obtain ⟨D⟩ := exists_split E
  exact small_of_cross z fun a b x y => cross_zero D hk x y (sum_vertex D x y) a b

/-- Two distinct nonzero degree-zero classes obstruct this initial comparison. -/
theorem obstruction (E : Evaluated z) {a b : PointH z 0}
    (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b) : ¬ E.R.Kernel := by
  intro hk
  obtain ⟨_, hu⟩ := small_of_kernel E hk
  exact hne (((hu a).resolve_left ha).trans ((hu b).resolve_left hb).symm)

end HigherToposTheory.WielandTower.SumFiber
