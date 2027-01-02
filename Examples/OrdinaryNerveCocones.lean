module

import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement

/-!
# Cocones on a walking arrow

For the inclusion `0 → 1` in the three-element chain, the cocone with apex
`1` is colimiting and the cocone with apex `2` fails to be colimiting.
Their nonidentity cocone morphism projects to the edge `1 → 2`.
-/

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (uliftStdIso)
open scoped Simplicial

namespace OrdinaryNerveCoconesExamples

private def walkingInclusion : Fin 2 ⥤ Fin 3 :=
  Fin.castSuccFunctor 2

private theorem included_le_one (i : Fin 2) : walkingInclusion.obj i ≤ 1 := by
  fin_cases i <;> decide

private def atVertex (k : Fin 3) (hk : 1 ≤ k) : Cocone walkingInclusion where
  pt := k
  ι :=
    { app := fun i ↦ homOfLE ((included_le_one i).trans hk)
      naturality := by intros; apply Subsingleton.elim }

private abbrev atOne : Cocone walkingInclusion := atVertex 1 (by decide)
private abbrev atTwo : Cocone walkingInclusion := atVertex 2 (by decide)

private def atOne_isColimit : IsColimit atOne where
  desc s := s.ι.app (1 : Fin 2)
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

example : walkingInclusion.obj (0 : Fin 2) ≠ walkingInclusion.obj (1 : Fin 2) := by
  decide

example : IsColimitDiagram (nerveCoconeDiagram atOne) :=
  (isColimitDiagram_nerveCoconeDiagram_iff _).2 ⟨atOne_isColimit⟩

example : ¬ IsColimitDiagram (nerveCoconeDiagram atTwo) := by
  intro h
  obtain ⟨hc⟩ := (isColimitDiagram_nerveCoconeDiagram_iff _).1 h
  have hle : (2 : Fin 3) ≤ 1 := leOfHom (hc.desc atOne)
  exact (by decide : ¬ (2 : Fin 3) ≤ 1) hle

example : SSet.yonedaEquiv (ordinaryNerveCoconeLeg 0 ≫ nerveCoconeDiagram atOne) =
    ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 3) ≤ 1)) :=
  nerveCoconeDiagram_leg atOne 0

private def oneToTwo : atOne ⟶ atTwo where
  hom := homOfLE (by decide : (1 : Fin 3) ≤ 2)
  w _ := Subsingleton.elim _ _

example :
    (simplicialUndercategoryProjection (nerveMap walkingInclusion)).app (op ⦋1⦌)
      ((nerveCoconeComparison walkingInclusion).app (op ⦋1⦌)
        (ComposableArrows.mk₁ oneToTwo)) =
      ComposableArrows.mk₁ (homOfLE (by decide : (1 : Fin 3) ≤ 2)) := by
  change ((nerveCoconeComparison walkingInclusion ≫
      simplicialUndercategoryProjection (nerveMap walkingInclusion)).app (op ⦋1⦌))
      (ComposableArrows.mk₁ oneToTwo) = _
  rw [nerveCoconeComparison_projection, nerveMap_app_mk₁]
  rfl

private noncomputable abbrev enlargement := oppositeYonedaEnlargement (nerve (Fin 3))

-- The actual enlargement used below is fully faithful.
example : SimplicialMap.IsFullyFaithful enlargement :=
  oppositeYonedaEnlargement_isFullyFaithful (nerve (Fin 3))

-- The two original cocones still have different colimit behavior after the
-- same opposite Yoneda embedding.
example :
    IsColimitDiagram (IndAmbient.liftCone.{0,1} (nerveCoconeDiagram atOne) ≫ enlargement) ∧
      ¬ IsColimitDiagram (IndAmbient.liftCone.{0,1} (nerveCoconeDiagram atTwo) ≫ enlargement) := by
  constructor
  · exact (isColimitDiagram_oppositeYonedaEnlargement_lift_iff _).2
      ((isColimitDiagram_nerveCoconeDiagram_iff _).2 ⟨atOne_isColimit⟩)
  · intro h
    have h' := (isColimitDiagram_oppositeYonedaEnlargement_lift_iff _).1 h
    obtain ⟨hc⟩ := (isColimitDiagram_nerveCoconeDiagram_iff _).1 h'
    exact (by decide : ¬ (2 : Fin 3) ≤ 1) (leOfHom (hc.desc atOne))

-- This is the literal lifted walking-arrow diagram at the base of the new cocone.
example :
    simplicialRightConeDiagram.app ((SSet.uliftFunctor.{1,0}).obj (nerve (Fin 2))) ≫
      (IndAmbient.liftCone.{0,1} (nerveCoconeDiagram atOne) ≫ enlargement) =
        (SSet.uliftFunctor.{1,0}).map (nerveMap walkingInclusion) ≫ enlargement := by
  rw [← Category.assoc]
  exact congrArg (· ≫ enlargement)
    ((IndAmbient.liftCone_diagram.{0,1} (K := nerve (Fin 2)) (nerveCoconeDiagram atOne)).trans
      (congrArg (SSet.uliftFunctor.{1,0}).map (nerveCoconeDiagram_inl atOne)))

example :
    simplicialJoinInr ((SSet.uliftFunctor.{1,0}).obj (nerve (Fin 2))) Δ[0] ≫
      (IndAmbient.liftCone.{0,1} (nerveCoconeDiagram atOne) ≫ enlargement) =
        (uliftStdIso.{0,1} ⦋0⦌).inv ≫
          (SSet.uliftFunctor.{1,0}).map (SSet.yonedaEquiv.symm (nerveEquiv.symm (1 : Fin 3))) ≫
          enlargement := by
  rw [← Category.assoc]
  exact congrArg (· ≫ enlargement)
    ((IndAmbient.liftCone_point.{0,1} (K := nerve (Fin 2)) (nerveCoconeDiagram atOne)).trans
      (congrArg (fun f ↦ (uliftStdIso.{0,1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{1,0}).map f)
        (nerveCoconeDiagram_inr atOne)))

end OrdinaryNerveCoconesExamples
