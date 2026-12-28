module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Additive corrections for mapping fiber classes

The pullback from the base is linear. Projecting onto a complement of its range
turns pairwise control of the additivity defect into a single choice of corrections.
-/

public section

namespace HigherToposTheory.WielandTower.AdditiveAttachment

/-- If the additivity defects of a family lie in the range of a linear map,
one can add an element of that range to each value to make the family additive. -/
theorem adjust_sum {I U V : Type} [AddCommGroup I] [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup V] [Module (ZMod 2) V] (L : U →ₗ[ZMod 2] V) (T : I → V)
    (h : ∀ i j, T (i + j) - (T i + T j) ∈ LinearMap.range L) :
    ∃ b : I → U, ∀ i j, T (i + j) + L (b (i + j)) = T i + L (b i) + (T j + L (b j)) := by
  obtain ⟨W, hW⟩ := (LinearMap.range L).exists_isCompl
  let p := W.projection (LinearMap.range L) hW.symm
  have lift (i : I) : ∃ u, L u = p (T i) - T i :=
    sub_mem_comm_iff.mp (Submodule.sub_projection_mem hW.symm (T i))
  choose b hb using lift
  have corrected (i : I) : T i + L (b i) = p (T i) := by
    rw [hb, add_sub_cancel]
  refine ⟨b, fun i j => ?_⟩
  rw [corrected, corrected, corrected, ← map_add, ← sub_eq_zero, ← map_sub]
  exact Submodule.projection_apply_of_mem_right hW.symm (h i j)

end HigherToposTheory.WielandTower.AdditiveAttachment
