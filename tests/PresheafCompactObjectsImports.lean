module

import HigherToposTheory.Chapter5.PresheafCompactObjects

/-!
Narrow-import regression test for `HigherToposTheory.Chapter5.PresheafCompactObjects`
(HTT Propositions 5.3.4.17 and 5.3.4.18).
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsKappaSmall)
open scoped Simplicial

universe u

section NarrowImportChecks

/-- Multi-step derivation 1: combining HTT Proposition 5.3.4.17 with retract stability of
`κ`-compact objects, any retract of a `κ`-compact presheaf `X` in `printedPresheaves C` is itself
a retract of a `κ`-small colimit of representables `L.map p ≫ printedYonedaEmbedding C`. -/
example (C : SSet.{u}) {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {X Y : (printedPresheaves C) _⦋0⦌}
    (hRet : Retract (SSet.HomotopyCategory.mk Y) (SSet.HomotopyCategory.mk X))
    (hX : IsKappaCompactObject.{u + 1, u, u} κ X) :
    ∃ (K : SSet.{u}) (_ : IsKappaSmall K κ) (p : K ⟶ C)
      (q : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶ printedPresheaves C),
      simplicialRightConeDiagram.app _ ≫ q =
        (SSet.uliftFunctor.{u + 1, u}).map p ≫ printedYonedaEmbedding C ∧
        IsColimitDiagram q ∧
        Nonempty (Retract (SSet.HomotopyCategory.mk Y)
          (SSet.HomotopyCategory.mk (colimitConeApex q))) :=
  (isKappaCompactObject_printedPresheaves_iff C hκ Y).1 (hX.of_retract hRet)

/-- Multi-step derivation 2: for a small idempotent-complete `κ`-closed quasicategory `C`, the
corestricted Yoneda embedding `L.obj C ⟶ P_κ(C)` is simultaneously fully faithful and admits a
left adjoint, while every representable presheaf `printedYonedaVertex a` is `κ`-compact. -/
example (C : SSet.{u}) [C.Quasicategory] (hIdem : IsIdempotentComplete C)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hClosed : IsKappaClosed C κ) (a : C _⦋0⦌) :
    SimplicialMap.IsFullyFaithful (printedYonedaToKappaCompact C hκ) ∧
      (∃ L : (presheafKappaCompactObjects C κ : SSet.{u + 1}) ⟶
        (SSet.uliftFunctor.{u + 1, u}).obj C,
        IsQuasicategoryLeftAdjoint L (printedYonedaToKappaCompact C hκ)) ∧
      IsKappaCompactObject.{u + 1, u, u} κ (printedYonedaVertex a) :=
  ⟨printedYonedaToKappaCompact_isFullyFaithful C hκ,
    (isKappaClosed_iff_exists_leftAdjoint_printedYonedaToKappaCompact C hIdem hκ).1 hClosed,
    isKappaCompactObject_printedYonedaVertex hκ a⟩

def exportedDeclarations : List Lean.Name := [
  ``HigherToposTheory.presheafKappaCompactObjects,
  ``HigherToposTheory.hasSmallKappaFilteredColimits_printedPresheaves_of_regular,
  ``HigherToposTheory.isKappaCompactObject_printedYonedaVertex,
  ``HigherToposTheory.printedYonedaToKappaCompact,
  ``HigherToposTheory.printedYonedaToKappaCompact_ι,
  ``HigherToposTheory.printedYonedaToKappaCompact_isFullyFaithful,
  ``HigherToposTheory.isKappaCompactObject_printedPresheaves_iff,
  ``HigherToposTheory.isKappaCompactObject_printedPresheaves_iff_lifted,
  ``HigherToposTheory.isKappaClosed_of_exists_leftAdjoint_printedYonedaToKappaCompact,
  ``HigherToposTheory.exists_leftAdjoint_printedYonedaToKappaCompact_of_isKappaClosed,
  ``HigherToposTheory.isKappaClosed_iff_exists_leftAdjoint_printedYonedaToKappaCompact]

end NarrowImportChecks
