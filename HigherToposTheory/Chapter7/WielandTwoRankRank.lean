module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Rank bounds for spherical restriction

In the degree-two test for HTT Warning 7.2.2.31, a single generator for the
image bounds its rank without any finiteness assumption on the input.
-/

namespace HigherToposTheory.WielandTower.TwoRank

variable {V W : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]

/-- If every value is a multiple of one value, the image has rank at most one. -/
public theorem rank_bound (L : V →ₗ[ZMod 2] W)
    (h : ∃ a : V, ∀ b : V, ∃ c : ZMod 2, L b = c • L a) :
    Module.rank (ZMod 2) (LinearMap.range L) ≤ 1 := by
  obtain ⟨a, ha⟩ := h
  refine (rank_submodule_le_one_iff L.range).2 ⟨L a, L.mem_range_self a, ?_⟩
  rintro _ ⟨b, rfl⟩
  obtain ⟨c, hc⟩ := ha b
  exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩

/-- An injective restriction transfers the rank bound to the source. -/
public theorem rank_source (L : V →ₗ[ZMod 2] W)
    (h : ∃ a : V, ∀ b : V, ∃ c : ZMod 2, L b = c • L a)
    (hi : Function.Injective L) : Module.rank (ZMod 2) V ≤ 1 := by
  rw [← rank_range_of_injective L hi]
  exact rank_bound L h

end HigherToposTheory.WielandTower.TwoRank
