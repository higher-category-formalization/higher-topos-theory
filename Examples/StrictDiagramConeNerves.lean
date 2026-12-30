module

import HigherToposTheory.Chapter4.StrictDiagramConeNerves
import HigherToposTheory.Chapter3.CatInfinity
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
A strict diagram on the walking arrow appears in both joined cones at its
literal pair of endpoints. The indexing nerve is small in the input universe
of the fixed Cat∞ target.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

private abbrev point : SmallQuasicategory.{0} :=
  ⟨(discreteKan.{0} Unit).obj, inferInstance⟩

private abbrev twoPoints : SmallQuasicategory.{0} :=
  ⟨(discreteKan.{0} Bool).obj, inferInstance⟩

private abbrev target := ForgetEnrichment SSet.{1} SmallQuasicategory.{0}

private noncomputable def arrowDiagram : Fin 2 ⥤ target :=
  ComposableArrows.mk₁ (ForgetEnrichment.homOf SSet.{1}
    (catInfinity.homPointEquiv point twoPoints
      (discreteKanFunctor.{0}.map (↾fun (_ : Unit) ↦ false)).hom))

private def initialVertex : IsInitial (0 : Fin 2) :=
  IsInitial.ofUniqueHom (fun _ ↦ homOfLE (Fin.zero_le _)) (fun _ _ ↦ Subsingleton.elim _ _)

private def terminalVertex : IsTerminal (1 : Fin 2) :=
  IsTerminal.ofUniqueHom (fun _ ↦ homOfLE (Fin.le_last _)) (fun _ _ ↦ Subsingleton.elim _ _)

private noncomputable def readVertex
    (p : (SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2)) ⟶ catInfinity.{0}) (i : Fin 2) :
    SmallQuasicategory.{0} :=
  (p.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm i))).obj ⟨⟨0⟩⟩

set_option backward.isDefEq.respectTransparency false in
example :
    readVertex (simplicialRightConeDiagram.app ((SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2))) ≫
      strictCoconeNerve (coconeOfDiagramTerminal terminalVertex arrowDiagram)) 0 = point ∧
    readVertex (simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{1, 0}).obj (nerve (Fin 2))) ≫
      strictConeNerve (coneOfDiagramInitial initialVertex arrowDiagram)) 1 = twoPoints := by
  constructor
  · exact (congrArg (fun p ↦ readVertex p 0)
      (strictCoconeNerve_base (coconeOfDiagramTerminal terminalVertex arrowDiagram))).trans
        (liftedStrictDiagramNerve_vertex arrowDiagram 0)
  · exact (congrArg (fun p ↦ readVertex p 1)
      (strictConeNerve_base (coneOfDiagramInitial initialVertex arrowDiagram))).trans
        (liftedStrictDiagramNerve_vertex arrowDiagram 1)

example : point ≠ twoPoints := by
  intro h
  have e : Unit ≃ Bool := Equiv.cast
    (congrArg (fun C : SmallQuasicategory.{0} ↦ C.1 _⦋0⦌) h)
  exact Bool.false_ne_true (e.symm.injective (Subsingleton.elim (e.symm false) (e.symm true)))
