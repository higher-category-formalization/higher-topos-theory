module

import HigherToposTheory.Chapter5.IndObjectCharacterizations

/-!
Import regression test for HTT Corollary 5.3.5.4 (`IndObjectCharacterizations`).
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

/-- Multi-step narrow-import check: on a `κ`-closed quasicategory `C`, any presheaf preserving
`κ`-small limits arises as a `u`-small `κ`-filtered colimit of representables. -/
example {C : SSet.{u}} {κ : Cardinal.{u}} (hC : IsKappaClosed C κ)
    (F : (printedPresheaves C) _⦋0⦌)
    (hLim : ∀ ⦃K : SSet.{u + 1}⦄, HasCardinalLT K.N κ →
      ∀ ⦃q : simplicialLeftCone K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C.op⦄,
        IsLimitDiagram q → IsLimitDiagram (q ≫ printedPresheafMap C F)) :
    ∃ (I : SSet.{u}) (p : I ⟶ C)
      (c : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj I) ⟶ printedPresheaves C),
      IsKappaFiltered I κ ∧
      simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj I) ≫ c =
        (SSet.uliftFunctor.{u + 1, u}).map p ≫ printedYonedaEmbedding C ∧
      IsColimitDiagram c ∧
      SSet.yonedaEquiv
        (simplicialRightConePoint.app ((SSet.uliftFunctor.{u + 1, u}).obj I) ≫ c) = F := by
  let : C.Quasicategory := hC.quasicategory
  exact (isIndObject_iff_exists_filteredYonedaColimit hC.isRegular F).1
    ((isIndObject_iff_preservesKappaSmallLimits hC F).2 hLim)

example : List Lean.Name := [
  ``HigherToposTheory.isIndObject_iff_exists_filteredYonedaColimit_small,
  ``HigherToposTheory.isIndObject_iff_exists_filteredYonedaColimit,
  ``HigherToposTheory.isIndObject_iff_preservesKappaSmallLimits]
