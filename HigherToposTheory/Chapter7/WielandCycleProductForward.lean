module

public import HigherToposTheory.Chapter7.WielandCycleProductData
import HigherToposTheory.Chapter7.WielandGridCycleForward

/-! # Evaluation of an external cup product on a finite sum of shuffles -/

public section

open CategoryTheory SSet Simplicial CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.CycleProduct

open SimplicialSteenrod

variable {X Y : SSet.{0}} {p q : ℕ}

/-- In projection order the shuffle sum factors, even without the cycle conditions. -/
theorem forward (s : Finset (X _⦋p⦌)) (t : Finset (Y _⦋q⦌))
    (f : X ⟶ EM p) (g : Y ⟶ EM q) :
    total s t (cupKCocycles (fst X Y ≫ f) (snd X Y ≫ g)) =
      (∑ u ∈ s, emEval f u) * ∑ v ∈ t, emEval g v := by
  rw [total, Finset.sum_mul]
  simp only [GridCycle.forward, Finset.mul_sum]

end HigherToposTheory.WielandTower.CycleProduct
