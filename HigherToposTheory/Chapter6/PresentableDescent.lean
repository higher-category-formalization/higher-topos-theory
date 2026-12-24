module

public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SmallColimitDescent
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed

/-!
# Descent in presentable ∞-categories

[HTT Theorem 6.1.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=566), (1) ⇔ (4), for a
presentable ∞-category, April 9, 2017. `Chapter6/SmallColimitDescent` proves the equivalence for
∞-categories with pullbacks and small colimits. A presentable ∞-category has pullbacks, by
[HTT Corollary 5.5.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=482).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.SmallColimitDescent

/-- **HTT Theorem 6.1.3.9, (1) ⇔ (4).** Let `X` be a presentable ∞-category. Small colimits in `X`
are universal and Cartesian transformations are stable under pushouts in `Fun(Δ¹, X)` if and only
if `X` satisfies descent for small colimits: for every transformation `α : p ⟶ q` of cones over a
small `K` with `q` a colimit cone and `α|K` Cartesian, `p` is a colimit cone exactly when `α` is
Cartesian. -/
theorem universal_and_cartesianArrowPushouts_iff_descent_of_isPresentable
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, u + 1} X) :
    HasSmallUniversalColimits.{u + 1, u} X ∧ HasCartesianArrowPushouts X ↔
      ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
        (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X),
        IsColimitDiagram (α ≫ arrowEndpoint X 1) →
        IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
        (IsColimitDiagram (α ≫ arrowEndpoint X 0) ↔ IsCartesianTransformation α) :=
  universal_and_cartesianArrowPushouts_iff_descent
    (ElementaryToposCartesianClosed.isCartesianFibration_arrowTarget_of_isPresentable hX) hX.2

end HigherToposTheory.SmallColimitDescent
