module

public import HigherToposTheory.Chapter7.WielandSignedCup
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Grouping signed boundary terms by their surviving faces

Adapted from the fiber decomposition in `SimplicialSteenrodSquares.lean`
(based on windshower’s Wieland calculations), retaining integral signs.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

variable {n k N : ℕ} (hN : n + n = N + k) {m : SimplexCategory}
  (a : (⦋n⦌ ⟶ m) → ℤ) (β : ⦋N + 1⦌ ⟶ m)

/-- Group deletions in the overlap by the ordered pair of remaining faces. -/
theorem signed_fiber :
    (∑ I : Finset (Fin (N + 2)), ∑ v : Fin (N + 2),
      if v ∈ I then signedA hN a β I v + signedB hN a β I v else 0) =
    ∑ EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)),
      ∑ I : Finset (Fin (N + 2)), ∑ v : Fin (N + 2),
        if v ∈ I then
          (if ((evenFaceSet I).erase v, oddFaceSet I) = EO then signedA hN a β I v else 0) +
          (if (evenFaceSet I, (oddFaceSet I).erase v) = EO then signedB hN a β I v else 0)
        else 0 := by
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ I <;> simp [hv, Finset.sum_add_distrib]

end HigherToposTheory.WielandTower
