module

import HigherToposTheory.Chapter5.PresheafPresentability

/-!
Narrow-import regression test for `HigherToposTheory.Chapter5.PresheafPresentability`
(HTT Example 5.4.2.7, Definition 5.5.0.1, and Example 5.5.1.8).
-/

open HigherToposTheory
open scoped Simplicial

universe u

section NarrowImportChecks

example (A : SSet.{u}) :
    IsLocallySmallQuasicategory.{u, u + 1} (printedPresheaves A) :=
  isLocallySmallQuasicategory_printedPresheaves A

example : IsLocallySmallQuasicategory.{u, u + 1} spaces.{u} :=
  isLocallySmallQuasicategory_spaces

example (A : SSet.{u}) :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (printedPresheaves A) :=
  admitsSmallColimits_printedPresheaves A

example : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} spaces.{u} :=
  admitsSmallColimits_spaces

example {C : SSet.{u + 1}} {κ : Cardinal.{u}} {x : C _⦋0⦌}
    (hC : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ)
    (hx : IsCompletelyCompact.{u, u + 1} x) :
    IsKappaCompactObject.{u + 1, u, u} κ x :=
  IsCompletelyCompact.isKappaCompactObject hC hx

example (A : SSet.{u}) {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaAccessibleQuasicategory.{u + 1, u, u} (printedPresheaves A) κ :=
  isKappaAccessibleQuasicategory_printedPresheaves A hκ

example (A : SSet.{u}) :
    IsAccessibleQuasicategory.{u, u + 1} (printedPresheaves A) :=
  isAccessibleQuasicategory_printedPresheaves A

example {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaAccessibleQuasicategory.{u + 1, u, u} spaces.{u} κ :=
  isKappaAccessibleQuasicategory_spaces hκ

example : IsAccessibleQuasicategory.{u, u + 1} spaces.{u} :=
  isAccessibleQuasicategory_spaces

example (A : SSet.{u}) :
    IsPresentableQuasicategory.{u, u + 1} (printedPresheaves A) :=
  isPresentableQuasicategory_printedPresheaves A

example : IsPresentableQuasicategory.{u, u + 1} spaces.{u} :=
  isPresentableQuasicategory_spaces

example (A : SSet.{u}) :
    IsAccessibleQuasicategory.{u, u + 2}
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj (printedPresheaves A)) :=
  isAccessibleQuasicategory_printedPresheaves_ulift A

example :
    IsAccessibleQuasicategory.{u, u + 2}
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}) :=
  isAccessibleQuasicategory_spaces_ulift

example (A : SSet.{u}) :
    IsPresentableQuasicategory.{u, u + 2}
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj (printedPresheaves A)) :=
  isPresentableQuasicategory_printedPresheaves_ulift A

example :
    IsPresentableQuasicategory.{u, u + 2}
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}) :=
  isPresentableQuasicategory_spaces_ulift

end NarrowImportChecks

section
open CategoryTheory HigherToposTheory SSet

/-- Multi-step narrow-import check: every completely compact object in `printedPresheaves A` is
`κ`-compact for every `u`-small regular cardinal `κ`, and `printedPresheaves A` is presentable
together with its one-step universe lift. -/
example (A : SSet.{u}) {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {x : (printedPresheaves A) _⦋0⦌} (hx : IsCompletelyCompact.{u, u + 1} x) :
    IsKappaCompactObject.{u + 1, u, u} κ x ∧
      IsPresentableQuasicategory.{u, u + 2}
        ((SSet.uliftFunctor.{u + 2, u + 1}).obj (printedPresheaves A)) :=
  ⟨hx.isKappaCompactObject (isKappaAccessibleQuasicategory_printedPresheaves A hκ).1,
    isPresentableQuasicategory_printedPresheaves_ulift A⟩

example : List Lean.Name := [
  ``HigherToposTheory.isLocallySmallQuasicategory_printedPresheaves,
  ``HigherToposTheory.isLocallySmallQuasicategory_spaces,
  ``HigherToposTheory.admitsSmallColimits_printedPresheaves,
  ``HigherToposTheory.admitsSmallColimits_spaces,
  ``HigherToposTheory.IsCompletelyCompact.isKappaCompactObject,
  ``HigherToposTheory.isKappaAccessibleQuasicategory_printedPresheaves,
  ``HigherToposTheory.isAccessibleQuasicategory_printedPresheaves,
  ``HigherToposTheory.isKappaAccessibleQuasicategory_spaces,
  ``HigherToposTheory.isAccessibleQuasicategory_spaces,
  ``HigherToposTheory.isPresentableQuasicategory_printedPresheaves,
  ``HigherToposTheory.isPresentableQuasicategory_spaces,
  ``HigherToposTheory.isAccessibleQuasicategory_printedPresheaves_ulift,
  ``HigherToposTheory.isAccessibleQuasicategory_spaces_ulift,
  ``HigherToposTheory.isPresentableQuasicategory_printedPresheaves_ulift,
  ``HigherToposTheory.isPresentableQuasicategory_spaces_ulift]

end
