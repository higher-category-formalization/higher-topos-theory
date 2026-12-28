module

public import HigherToposTheory.Chapter7.WielandUnaryCriterionData
import HigherToposTheory.Chapter7.WielandOneGenerated
import HigherToposTheory.Chapter7.WielandSingleInputBelow
import HigherToposTheory.Chapter7.WielandSingleInputClasses

/-!
# Higher degrees in the supported unary criterion

For HTT Warning 7.2.2.31, the unshifted comparison needs no unary
generation hypothesis when pointed cohomology vanishes above degree one.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.UnaryCriterion

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- It suffices to check generation strictly above each supported input degree
of at least two. -/
theorem of_above (h : ∀ d : ℕ, 2 ≤ d → Nontrivial (PointH x d) →
    ∀ k, d < k → ∀ a, UnaryGenerated d k a) : SupportedUnary x := by
  intro d hd hn k a
  rcases lt_trichotomy k d with hk | rfl | hk
  · rw [(SingleInput.below d k hk).elim a 0]
    exact .zero k
  · rcases SingleInput.dichotomy k a with rfl | rfl
    · exact .zero k
    · exact .fundamental
  · rcases (Nat.succ_le_of_lt hd).eq_or_lt with rfl | hd'
    · exact unary_generated_one k (Nat.zero_lt_of_lt hk) a
    · exact h d hd' hn k hk a

end HigherToposTheory.WielandTower.UnaryCriterion
