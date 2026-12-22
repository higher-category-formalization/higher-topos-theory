module

public import HigherToposTheory.Chapter5.CompactPresheafInd
public import HigherToposTheory.Chapter5.CompactPresheafObjects

/-!
# HTT Proposition 5.3.5.12 for `IsKappaCompactObject`

`CompactPresheafInd` proves HTT Proposition 5.3.5.12 for the full subcategory
`printedCompactPresheaves`, whose vertices pass the space-valued compactness
test `IsSmallKappaCompact`. For a regular cardinal this subcategory is the full
subcategory on the Book's `IsKappaCompactObject` vertices, so the proposition
holds verbatim for that subcategory as well.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- A presheaf passes the space-valued `κ`-compactness test exactly when it is
`IsKappaCompactObject`, for every regular cardinal `κ`. -/
theorem isSmallKappaCompact_printedPresheaf_iff_isKappaCompactObject (A : SSet.{u})
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (X : (printedPresheaves A) _⦋0⦌) :
    IsSmallKappaCompact.{u+1, v, u}
        (SSet.const X : (Δ[0] : SSet.{u+1}) ⟶ printedPresheaves A) κ ↔
      IsKappaCompactObject.{u+1, v, u} κ X := by
  have h := isSmallKappaCompact_iff_isKappaCompactObject
    (HasSmallKappaFilteredColimits.printedPresheaves A hκ)
    (SSet.const X : (Δ[0] : SSet.{u+1}) ⟶ printedPresheaves A)
  rwa [SSet.yonedaEquiv_const] at h

/-- A vertex lies in `printedCompactPresheaves` exactly when it is
`IsKappaCompactObject`, for every regular cardinal `κ`. -/
theorem mem_printedCompactPresheaves_vertex_iff_isKappaCompactObject (A : SSet.{u})
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (X : (printedPresheaves A) _⦋0⦌) :
    X ∈ (printedCompactPresheaves A κ).obj (op ⦋0⦌) ↔ IsKappaCompactObject.{u+1, v, u} κ X :=
  (mem_printedCompactPresheaves_vertex A κ X).trans
    (isSmallKappaCompact_printedPresheaf_iff_isKappaCompactObject A hκ X)

/-- For a regular cardinal, `printedCompactPresheaves` is the full subcategory
on the `IsKappaCompactObject` vertices. Hence `printedPresheafInd` (HTT
Proposition 5.3.5.12) is a statement about that full subcategory. -/
theorem printedCompactPresheaves_eq_fullSubcategory_isKappaCompactObject (A : SSet.{u})
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    printedCompactPresheaves A κ =
      fullSubcategory (printedPresheaves A)
        fun X ↦ IsKappaCompactObject.{u+1, v, u} κ (HomotopyCategory.objEquiv X) := by
  unfold printedCompactPresheaves
  congr 1
  funext X
  exact propext (isSmallKappaCompact_printedPresheaf_iff_isKappaCompactObject A hκ _)

end HigherToposTheory
