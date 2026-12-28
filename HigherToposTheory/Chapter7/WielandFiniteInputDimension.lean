module

public import HigherToposTheory.Chapter7.WielandFiniteInputDegenerate
public import HigherToposTheory.Chapter7.WielandFiniteInputEvaluate
public import HigherToposTheory.Chapter7.WielandPointInjective
public import Mathlib.AlgebraicTopology.SimplicialSet.Dimension

/-!
# The dimension bound for pointed mod-two cohomology
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.FiniteInput

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Pointed mod-two cohomology vanishes in every degree at or above a strict
dimension bound, since normalized cocycles vanish on degenerate simplices. -/
theorem pointH_above {X : SSet.{0}} (x : X _⦋0⦌) (d : ℕ) [X.HasDimensionLT d]
    (n : ℕ) (hn : d ≤ n) : Subsingleton (PointH x n) := by
  have : Subsingleton (X ⟶ (cocycles (ZMod 2) n : SSet.{0})) := by
    constructor
    intro f g
    apply eval_injective X n
    funext y
    have hy : y ∈ X.degenerate n := by
      rw [X.degenerate_eq_univ_of_hasDimensionLT d n hn]
      exact Set.mem_univ y
    exact (eval_zero f y hy).trans (eval_zero g y hy).symm
  have : Subsingleton (Mod2Cohomology X n) :=
    inferInstanceAs (Subsingleton (Quotient (cocycleSetoid X n)))
  exact (forgetPoint_injective x n).subsingleton

end HigherToposTheory.WielandTower.FiniteInput
