module

public import HigherToposTheory.Chapter5.PresentableRepresentability.RepresentabilityAndLimits
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import HigherToposTheory.Chapter6.ToposRepresentability

/-!
# Representability on a presentable quasicategory

[HTT Proposition 5.5.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=481)
(April 9, 2017, printed p. 463).

The converse direction combines two results on main: a presentable quasicategory is a
reflective localization of a presheaf quasicategory
(`ElementaryToposCartesianClosed.exists_presheafLocalization_of_isPresentable`), and every
small-limit-preserving presheaf on such a localization is represented
(`exists_representingObject_of_localization`).
-/

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory.PresentableRepresentability

/-- HTT Proposition 5.5.2.2. A presheaf on a presentable
quasicategory is representable exactly when it preserves small limits. -/
theorem representable_iff_preservesSmallLimits {C : SSet.{u+1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u,u+1} C) (F : C.op ⟶ spaces.{u}) :
    IsRepresented F ↔ PreservesSmallLimits.{u} F := by
  refine ⟨IsRepresented.preservesSmallLimits, fun hF ↦ ?_⟩
  obtain ⟨A, _, L, G, hAdj, hG, _⟩ :=
    ElementaryToposCartesianClosed.exists_presheafLocalization_of_isPresentable hC
  exact exists_representingObject_of_localization hAdj hG F hF

end HigherToposTheory.PresentableRepresentability
