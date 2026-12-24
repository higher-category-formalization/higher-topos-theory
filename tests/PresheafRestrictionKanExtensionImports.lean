module

import HigherToposTheory.Chapter5.PresheafRestrictionKanExtension

open CategoryTheory MonoidalClosed SSet
open HigherToposTheory

universe u

example : List Lean.Name :=
  [``HigherToposTheory.presheafRestrictionKanExtension,
   ``HigherToposTheory.presheafRestrictionKanExtension_target,
   ``HigherToposTheory.prismIn_presheafRestrictionKanExtension_toCylinder,
   ``HigherToposTheory.isLeftKan_presheafRestrictionKanExtension,
   ``HigherToposTheory.exists_isLeftKan_presheafRestriction_comp]

example {C C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
    {X : SSet.{u + 1}} [X.Quasicategory]
    (f : C ⟶ C') (H : printedPresheaves C ⟶ X)
    (hH : PresheafUniversalProperty.PreservesSmallColimits H) :
    (presheafRestrictionKanExtension f H).IsLeftKan ∧
      (presheafRestrictionKanExtension f H).target =
        printedYonedaEmbedding C' ≫
          (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u} ≫ H ∧
      LeftExtensionCylinder.prismIn ((SSet.uliftFunctor.{u + 1, u}).map f) ≫
          (presheafRestrictionKanExtension f H).toCylinder =
        (printedYonedaNaturality f).h ≫ H ∧
      ∃ E : LeftExtension ((SSet.uliftFunctor.{u + 1, u}).map f) (printedYonedaEmbedding C ≫ H),
        E.target = printedYonedaEmbedding C' ≫
          (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u} ≫ H ∧
        E.IsLeftKan :=
  ⟨isLeftKan_presheafRestrictionKanExtension f H hH,
   presheafRestrictionKanExtension_target f H,
   prismIn_presheafRestrictionKanExtension_toCylinder f H,
   exists_isLeftKan_presheafRestriction_comp f H hH⟩
