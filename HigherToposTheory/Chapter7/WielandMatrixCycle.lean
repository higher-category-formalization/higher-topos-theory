module

public import HigherToposTheory.Chapter7.WielandDeletedSum

/-!
# The cocycle condition for a face matrix

In the realization step for HTT Warning 7.2.2.31, each facet tests the
parity of one deleted row. Normalization handles all degenerate simplices.
-/

@[expose] public noncomputable section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- A normalized cochain prescribed by even rows with zero diagonal is a cocycle. -/
theorem matrix_cycle {n : ℕ} (G : Fin (n + 3) → Fin (n + 3) → ZMod 2)
    (hd : ∀ i, G i i = 0) (he : ∀ i, ∑ j, G i j = 0)
    (c : (⦋n⦌ ⟶ ⦋n + 2⦌) → ZMod 2) (hc : IsNormalized (ZMod 2) c)
    (hv : ∀ (i : Fin (n + 3)) (j : Fin (n + 2)),
      c (SimplexCategory.δ j ≫ SimplexCategory.δ i) = deletedRow G i j) :
    cobdry c = 0 := by
  funext α
  by_cases hα : Mono α
  · obtain ⟨i, rfl⟩ := SimplexCategory.eq_δ_of_mono (n := n + 1) α
    simpa only [cobdry_zmod2_apply, hv, Pi.zero_apply] using deletedRow_sum G hd he i
  · exact isNormalized_cobdry hc α hα

end HigherToposTheory.WielandTower
