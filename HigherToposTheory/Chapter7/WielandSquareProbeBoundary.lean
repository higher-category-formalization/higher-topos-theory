module

public import HigherToposTheory.Chapter7.WielandSquareProbeFixed
public import HigherToposTheory.Chapter7.WielandCycleLinear
import HigherToposTheory.Chapter7.WielandBoundaryEvaluation
import HigherToposTheory.Chapter7.WielandBoundaryPair
import HigherToposTheory.Chapter7.WielandNormalizedEvaluate
import Mathlib.Data.Fintype.BigOperators

/-!
# The six shuffles form a mod-two cycle

For the product test in HTT Warning 7.2.2.31, paired faces contribute
twice and the remaining faces are degenerate by sphericity.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.SquareProbe

open SimplicialEilenbergMacLane

variable {X Y : SSet.{0}}

/-- The six shuffles of two spherical 2-simplices annihilate every coboundary. -/
theorem boundary {x : X _⦋0⦌} {y : Y _⦋0⦌} {u : X _⦋2⦌} {v : Y _⦋2⦌}
    (hu : Spherical x u) (hv : Spherical y v) (c : X ⊗ Y ⟶ cochains (ZMod 2) 3) :
    ∑ i, emEval (c ≫ coboundaryToCocycles (ZMod 2) 3) (shuffle u v i) = 0 := by
  let term := fun i : Fin 6 × Fin 5 =>
    (c.app _ ((X ⊗ Y).δ i.2 (shuffle u v i.1))).1 (𝟙 _)
  have h : ∑ i, term i = 0 := by
    apply boundary_pair term flip involutive
    · intro i
      simp only [term, same]
    · intro i hi
      obtain ⟨θ, hn, he⟩ := fixed hu hv i hi
      exact normalized_evaluate c _ θ hn he
  simp only [boundary_evaluation]
  rw [Fintype.sum_prod_type] at h
  exact h

end HigherToposTheory.WielandTower.SquareProbe
