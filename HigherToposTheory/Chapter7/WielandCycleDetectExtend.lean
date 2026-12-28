module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Pi

/-!
# Mod-two functionals as sums of coordinate evaluations

For cycle detection the subspace consists of evaluation vectors of cocycles.
Extending to the ambient space lets us use its coordinate vectors even when
they do not come from cocycles.
-/

namespace HigherToposTheory.WielandTower.CycleDetect

/-- A linear functional on a subspace of a finite mod-two coordinate space
is a sum of evaluations over a fixed subset of the coordinates. -/
public theorem extend_sum {I : Type} [Finite I]
    (S : Submodule (ZMod 2) (I → ZMod 2)) (L : S →ₗ[ZMod 2] ZMod 2) :
    ∃ t : Finset I, ∀ v : S, L v = ∑ i ∈ t, v.val i := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨F, hF⟩ := L.exists_extend
  refine ⟨Finset.univ.filter (fun i => F (Pi.single i 1) = 1), fun v => ?_⟩
  rw [← hF, LinearMap.comp_apply, Submodule.subtype_apply, Finset.sum_filter]
  calc
    F v.val = F (∑ i, Pi.single i (v.val i)) := by rw [LinearMap.sum_single_apply]
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have binary : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases binary (v.val i) with h | h <;>
        rcases binary (F (Pi.single i 1)) with e | e <;> simp [h, e]

end HigherToposTheory.WielandTower.CycleDetect
