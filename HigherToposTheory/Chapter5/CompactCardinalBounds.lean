module

public import HigherToposTheory.Chapter5.KappaContinuity

public section

open CategoryTheory SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- A larger regular filtering bound may lie in a different universe
from the smaller bound used to construct the poset presentation. -/
theorem IsKappaFiltered.of_lift_le {K : SSet.{u}} {κ : Cardinal.{v}} {τ : Cardinal.{u}}
    (hK : IsKappaFiltered K κ) (hτ : τ.IsRegular)
    (h : Cardinal.lift.{v} τ ≤ Cardinal.lift.{u} κ) : IsKappaFiltered K τ :=
  (isKappaFiltered_lift_iff K τ).1
    (((isKappaFiltered_lift_iff K κ).2 hK).of_le hτ.lift h)

/-- A given small family fits below a regular bound in its own universe,
which in turn fits below the original regular cardinal after lifting. -/
theorem exists_smallRegularProductBound {I : Type u} {κ : Cardinal.{v}}
    (hI : HasCardinalLT I κ) (hκ : κ.IsRegular) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ HasCardinalLT I τ ∧
      Cardinal.lift.{v} τ ≤ Cardinal.lift.{u} κ := by
  let τ := max Cardinal.aleph0 (Order.succ (Cardinal.mk I))
  have hτ : τ.IsRegular := by
    rcases le_or_gt (Order.succ (Cardinal.mk I)) Cardinal.aleph0 with h | h
    · simpa only [τ, max_eq_left h] using Cardinal.isRegular_aleph0.{u}
    · have hInf : Cardinal.aleph0 ≤ Cardinal.mk I := by
        by_contra! hlt
        exact (not_le_of_gt h) (Order.succ_le_of_lt hlt)
      simpa only [τ, max_eq_right h.le] using Cardinal.isRegular_succ hInf
  have hIτ : HasCardinalLT I τ := by
    change Cardinal.lift.{u} (Cardinal.mk I) < Cardinal.lift.{u} τ
    exact Cardinal.lift_lt.2 ((Order.lt_succ (Cardinal.mk I)).trans_le (le_max_right _ _))
  have hτκ : Cardinal.lift.{v} τ ≤ Cardinal.lift.{u} κ := by
    rw [show Cardinal.lift.{v} τ = max Cardinal.aleph0 (Order.succ (Cardinal.lift.{v} (Cardinal.mk I))) by
      simp only [τ, Cardinal.lift_max, Cardinal.lift_aleph0, Cardinal.lift_succ]]
    exact max_le hκ.lift.aleph0_le (Order.succ_le_of_lt hI)
  exact ⟨τ, hτ, hIτ, hτκ⟩

/-- An uncountable regular bound supplies filtration at the first
uncountable cardinal in the simplicial universe. -/
theorem IsKappaFiltered.at_firstUncountable {K : SSet.{u}} {κ : Cardinal.{v}}
    (hK : IsKappaFiltered K κ) (hκ : Cardinal.aleph0 < κ) :
    IsKappaFiltered K (Order.succ Cardinal.aleph0.{u}) := by
  refine hK.of_lift_le (Cardinal.isRegular_succ le_rfl) ?_
  rw [Cardinal.lift_succ, Cardinal.lift_aleph0]
  exact Order.succ_le_of_lt (by simpa only [Cardinal.lift_aleph0] using Cardinal.lift_lt.2 hκ)

end HigherToposTheory
