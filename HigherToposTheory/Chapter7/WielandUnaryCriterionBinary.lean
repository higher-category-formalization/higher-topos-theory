module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# The single-class condition for the Wieland tower

The rank bound in the unary criterion for HTT Warning 7.2.2.31 supplies
the distinguished class required by `SingleGEM.kernel_degree`.
-/

public section

namespace HigherToposTheory.WielandTower.UnaryCriterion

/-- A mod-two vector space of rank at most one has at most one nonzero
element. The witness may itself be zero. -/
theorem binary {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (h : Module.rank (ZMod 2) V ≤ 1) : ∃ u : V, ∀ a, a = 0 ∨ a = u := by
  obtain ⟨u, hu⟩ := rank_le_one_iff.mp h
  refine ⟨u, fun a => ?_⟩
  obtain ⟨r, rfl⟩ := hu a
  rcases (show ∀ r : ZMod 2, r = 0 ∨ r = 1 by decide) r with rfl | rfl <;> simp

end HigherToposTheory.WielandTower.UnaryCriterion
