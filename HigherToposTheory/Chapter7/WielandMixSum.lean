module

public import HigherToposTheory.Chapter7.WielandMixRow

/-!
# Cohomology classes of the diagonal rows
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The diagonal row represents the triangular sum on the universal class. -/
theorem mixRow_class (b n j : ℕ) :
    (show (ordinarySquares (EM n)).grade (n + b + 2) from
      Quotient.mk (cocycleSetoid (EM n) (n + b + 2)) (mixRow b n j)) =
    triSum (triEntry (ordinarySquares (EM n)) b n (emGenerator n)) j := by
  let cls : (EM n ⟶ EM (n + b + 2)) → (ordinarySquares (EM n)).grade (n + b + 2) :=
    Quotient.mk (cocycleSetoid (EM n) (n + b + 2))
  suffices ∀ r ≤ j + 1, cls (mixPartial b n j r) =
      ∑ s ∈ Finset.range r, (s.choose (j - s) : ZMod 2) •
        triEntry (ordinarySquares (EM n)) b n (emGenerator n) s from this _ le_rfl
  intro r hr
  induction r with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, mixPartial]
    rfl
  | succ s ih =>
    rw [mixPartial, Finset.sum_range_succ, ← ih (by omega), ← mixWeight_eq j s (by omega)]
    rcases ClassifyingSteenrod.zmod2_eq_zero_or_one (mixWeight j s) with h | h
    · rw [ite_eq_left h, h, zero_smul]
      rfl
    · rw [h, ite_eq_right one_ne_zero, one_smul, mixDiagonal_class]
      rfl

end HigherToposTheory.WielandTower
