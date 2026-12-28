module

public import HigherToposTheory.Chapter7.WielandStartTowerBounds
public import HigherToposTheory.Chapter7.WielandUnaryCriterionBinary
public import HigherToposTheory.Chapter7.WielandUnaryCriterionData

/-!
# Bounds for the unshifted Wieland tower

For HTT Warning 7.2.2.31, concentration alone supplies the two grade bounds
used in the relative nullhomotopy conclusion of the limit comparison.
-/

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.UnaryCriterion

open StartTower

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- The unshifted input has finite grades and vanishes above the support degree. -/
public theorem bounds (hc : Concentrated x) :
    (∀ k, Finite ((input x 0).grade k)) ∧
      ∃ d : ℕ, ∀ k, d < k → Subsingleton ((input x 0).grade k) := by
  constructor
  · apply input_finite
    intro k
    obtain ⟨u, hu⟩ := binary (hc.2 k)
    refine Finite.of_injective (fun a : PointH x k => a = 0) ?_
    intro a b h
    by_cases ha : a = 0
    · exact ha.trans ((Iff.of_eq h).mp ha).symm
    · have hb : b ≠ 0 := mt (Iff.of_eq h).mpr ha
      exact ((hu a).resolve_left ha).trans ((hu b).resolve_left hb).symm
  · obtain ⟨d, hd⟩ := hc.1
    exact ⟨d, input_bound x 0 (D := d) (fun k hk => hd k hk.ne')⟩

end HigherToposTheory.WielandTower.UnaryCriterion
