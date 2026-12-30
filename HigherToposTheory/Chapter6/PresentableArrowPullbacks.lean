module

public import HigherToposTheory.Chapter5.PresentableSmallLimits

import HigherToposTheory.Chapter6.ArrowPullbacks

/-!
# Target evaluation in presentable quasicategories

Small limits give pullbacks in a presentable quasicategory, so target evaluation on its arrow
quasicategory is a Cartesian fibration.
-/

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u w

namespace HigherToposTheory

/-- **HTT Corollary 5.5.2.4, pullback specialization.** Every presentable ∞-category has
pullbacks, so target evaluation `Fun(Δ¹, X) ⟶ X` is a Cartesian fibration. -/
theorem IsPresentableQuasicategory.isCartesianFibration_arrowTarget
    {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, max (u + 1) w} X) :
    IsCartesianFibration (arrowEndpoint X 1) := by
  let : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{max (u + 1) w}) := by
    intro d
    change Small.{u} {x : (Δ[2] : SSet.{max (u + 1) w}).obj d // x ∈ (Λ[2, 2]).obj d}
    infer_instance
  refine isCartesianFibration_arrowTarget_iff_cospanLimits.2 fun p ↦ ?_
  obtain ⟨q, hq, hlim⟩ := hX.exists_limitDiagram p
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
  exact (isInfinityLimit_iff_isLimitDiagram p _).2 (by simpa [Equiv.apply_symm_apply] using hlim)

end HigherToposTheory
