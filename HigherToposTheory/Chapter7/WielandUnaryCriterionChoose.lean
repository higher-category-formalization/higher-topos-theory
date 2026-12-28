module

public import HigherToposTheory.Chapter7.WielandUnaryCriterionData
import HigherToposTheory.Chapter7.WielandZeroGEMUnary

/-!
# Choosing a degree for the unshifted Wieland comparison

For HTT Warning 7.2.2.31, degree zero supplies unconditional unary generation
when all pointed cohomology groups vanish.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.UnaryCriterion

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- Choose a possible support degree with unary generation, even for empty support. -/
theorem choose_degree (hc : Concentrated x) (hu : SupportedUnary x) :
    ∃ d : ℕ, (∀ k : ℕ, k ≠ d → Subsingleton (PointH x k)) ∧ ∀ k a, UnaryGenerated d k a := by
  obtain ⟨d, hd⟩ := hc.1
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · exact ⟨0, hd, ZeroGEM.unary_zero⟩
  rcases subsingleton_or_nontrivial (PointH x d) with hs | hn
  · refine ⟨0, ?_, ZeroGEM.unary_zero⟩
    intro k _
    by_cases h : k = d
    · exact h.symm ▸ hs
    · exact hd k h
  · exact ⟨d, hd, hu d hpos hn⟩

end HigherToposTheory.WielandTower.UnaryCriterion
