module

public import HigherToposTheory.Chapter7.WielandCycleProductData
public import HigherToposTheory.Chapter7.WielandGridCycleReverse

/-! # Reversed external products on finite shuffle sums -/

public section

open CategoryTheory SSet Simplicial CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.CycleProduct

open GridCycle SimplicialSteenrod

variable {X Y : SSet.{0}} {p : ℕ}

/-- In equal degrees, the reversed cup evaluates first on the second factor. -/
theorem reverse (s : Finset (X _⦋p⦌)) (t : Finset (Y _⦋p⦌))
    (f : Y ⟶ EM p) (g : X ⟶ EM p) :
    total s t (cupKCocycles (snd X Y ≫ f) (fst X Y ≫ g)) =
      (∑ v ∈ t, emEval f v) * ∑ u ∈ s, emEval g u := by
  unfold total
  simp_rw [GridCycle.reverse, ← Finset.sum_mul, ← Finset.mul_sum]

end HigherToposTheory.WielandTower.CycleProduct
