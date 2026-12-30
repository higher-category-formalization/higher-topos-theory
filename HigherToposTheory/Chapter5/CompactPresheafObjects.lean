module

public import HigherToposTheory.Chapter5.CompactPresheaves

/-!
# HTT Proposition 5.3.4.17 for `IsKappaCompactObject`

`CompactPresheaves` proves HTT Proposition 5.3.4.17 for the space-valued
compactness test `IsSmallKappaCompact`. The presheaf quasicategory admits small
`κ`-filtered colimits, so that test agrees with the Book's
`IsKappaCompactObject`. This file restates the proposition in that form.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsKappaSmall)
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- The presheaf quasicategory admits small `κ`-filtered colimits in the sense of
`HasSmallKappaFilteredColimits`, for every regular cardinal `κ`. -/
theorem HasSmallKappaFilteredColimits.printedPresheaves (A : SSet.{u})
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    HasSmallKappaFilteredColimits.{u+1, v, u} (printedPresheaves A) κ :=
  (CompactObjectsHomotopyPullbacks.hasSmallKappaFilteredColimits_iff hκ).2
    (hasSmallKappaFilteredColimits_printedPresheaves A κ)

/-- **HTT Proposition 5.3.4.17**, for `IsKappaCompactObject`. A presheaf is
`κ`-compact exactly when it is a retract of the colimit of a `κ`-small diagram
of literal representables. -/
theorem isKappaCompactObject_printedPresheaf_iff (A : SSet.{u}) [A.Quasicategory]
    (X : (printedPresheaves A) _⦋0⦌) {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaCompactObject.{u+1, v, u} κ X ↔ IsRetractOfSmallPrintedYonedaColimit A X κ := by
  have h := isSmallKappaCompact_iff_isKappaCompactObject
    (HasSmallKappaFilteredColimits.printedPresheaves A hκ)
    (SSet.const X : (Δ[0] : SSet.{u+1}) ⟶ printedPresheaves A)
  rw [SSet.yonedaEquiv_const] at h
  exact h.symm.trans (isSmallKappaCompact_printedPresheaf_iff A X hκ)

/-- **HTT Proposition 5.3.4.17**, for `IsKappaCompactObject`, with the
`κ`-small diagram indexed by a simplicial set of the original universe. -/
theorem isKappaCompactObject_printedPresheaf_iff_exists_small_diagram (A : SSet.{u})
    [A.Quasicategory] (X : (printedPresheaves A) _⦋0⦌) {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) :
    IsKappaCompactObject.{u+1, v, u} κ X ↔
      ∃ (K : SSet.{u}) (p : K ⟶ A)
        (q : simplicialRightCone ((SSet.uliftFunctor.{u+1,u}).obj K) ⟶ printedPresheaves A),
        IsKappaSmall K κ ∧ IsColimitDiagram q ∧
          simplicialRightConeDiagram.app _ ≫ q =
            (SSet.uliftFunctor.{u+1,u}).map p ≫ printedYonedaEmbedding A ∧
          Nonempty (Retract (SSet.HomotopyCategory.mk X)
            (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ q)))) :=
  (isKappaCompactObject_printedPresheaf_iff A X hκ).trans
    ((isSmallKappaCompact_printedPresheaf_iff A X hκ).symm.trans
      (isSmallKappaCompact_printedPresheaf_iff_exists_small_diagram A X hκ))

end HigherToposTheory
