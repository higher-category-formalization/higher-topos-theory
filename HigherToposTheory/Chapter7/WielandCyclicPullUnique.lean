module

public import HigherToposTheory.Chapter7.WielandLoopInclusion

/-!
# Uniqueness of the loop factorization

In the cyclic comparison for HTT Warning 7.2.2.31, the path coordinate
determines the lift through the loop inclusion.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.CyclicPull

variable {X : SSet.{0}}

/-- The factorization provided by `exists_loop_factor` is unique. -/
theorem loop_mono {Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (hf : f.app _ x = y) : Mono (loopInclusion f x y hf) where
  right_cancellation g h e := by
    apply fiber_ext (SSet.const y : Δ[0] ⟶ Y) y (pathStart Y) (pathEnd Y)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [← loopInclusion_path f x y hf, ← Category.assoc, e, Category.assoc]

end HigherToposTheory.WielandTower.CyclicPull
