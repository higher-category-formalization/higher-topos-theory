module

public import HigherToposTheory.Chapter7.WielandCycleProductData
import HigherToposTheory.Chapter7.WielandGridCycleUnequal

/-! # Swapped cup products on finite sums of simplices of unequal degrees -/

public section

open CategoryTheory SSet Simplicial CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.CycleProduct

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X Y : SSet.{0}} {p q : ℕ}

/-- In unequal degrees the swapped cup product vanishes on each pair of
simplices, so the total vanishes even without assuming the sums are cycles. -/
theorem unequal (s : Finset (X _⦋p⦌)) (t : Finset (Y _⦋q⦌))
    (h : p ≠ q) (f : Y ⟶ EM p) (g : X ⟶ EM q) :
    total s t (cupKCocycles (snd X Y ≫ f) (fst X Y ≫ g)) = 0 := by
  unfold total
  exact Finset.sum_eq_zero fun u _ =>
    Finset.sum_eq_zero fun v _ => GridCycle.unequal h f g u v

end HigherToposTheory.WielandTower.CycleProduct
