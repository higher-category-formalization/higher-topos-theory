module

public import HigherToposTheory.Chapter7.WielandSumFiberAdd
import HigherToposTheory.Chapter7.WielandFreeInduction
import HigherToposTheory.Chapter7.WielandVertexMixLaws

/-!
# Evaluating free classes on sums of vertices

For the unshifted first stage in HTT Warning 7.2.2.31, degree-zero free
classes inherit additivity from the coordinates of the initial product.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SumFiber

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open VertexMix SeedKernel GEMBasis StartTower JointTower

variable {Z : SSet.{0}} {z : Z _⦋0⦌}

local notation "d" => coverDegrees (input z 0) 0

/-- Every evaluated degree-zero free vector is additive on vertices. -/
theorem eval_add (E : Evaluated z) (v : (freeOn d).grade 0) (x y : (gem d) _⦋0⦌) :
    let a := E.A.map 0 v (Nat.zero_le _)
    ev a (vadd d x y) = ev a x + ev a y := by
  let P (a : PointH (gemPoint d) 0) := ev a (vadd d x y) = ev a x + ev a y
  have add : ∀ a b, P a → P b → P (a + b) := by
    intro a b ha hb
    unfold P at ha hb ⊢
    rw [ev_add, ha, hb, ev_add, ev_add, add_add_add_comm]
  refine freeOn_induction d (fun k u => ∀ h : k = 0,
    P (cast (congrArg (PointH (gemPoint d)) h) (E.A.map k u (Nat.zero_le _)))) ?_ ?_ ?_ ?_ 0 v rfl
  · rintro k rfl
    rw [map_zero]
    change P 0
    simp only [P, ev_zero, add_zero]
  · rintro k u w hu hw rfl
    rw [map_add]
    exact add _ _ (hu rfl) (hw rfl)
  · intro i k u hu h
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
    rw [(freeOn d).sq_zero]
    exact hu rfl
  · intro i h
    rw [← E.reads i (Nat.zero_le _)]
    exact coord_add d i h x y

end HigherToposTheory.WielandTower.SumFiber
