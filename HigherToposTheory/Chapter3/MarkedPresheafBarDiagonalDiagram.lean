module

public import HigherToposTheory.Chapter3.MarkedPresheafBarLabelAction
import all HigherToposTheory.Chapter3.MarkedPresheafBarLabelAction
import all HigherToposTheory.Chapter3.MarkedPresheafBarMarkedDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafBarDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationNerves
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers
import all HigherToposTheory.Chapter3.MarkedPresheafPointwiseLimits
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all Mathlib.AlgebraicTopology.SimplexCategory.Basic

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory
  Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B)

private abbrev barChain (x : B) (d : SimplexCategoryᵒᵖ) :=
  ComposableArrows (MarkedBarEvaluationCategory F x d) d.unop.len

private theorem barDiagonal_map (x : B) {d e : SimplexCategoryᵒᵖ} (k : d ⟶ e)
    (a : barChain F x d) :
    (markedBarEvaluationDiagonal F x).map k a =
      ((SimplexCategory.toCat.map k.unop).toFunctor ⋙ a) ⋙ markedBarEvaluationDegreeMap F x k :=
  rfl

private def barUnderlyingAction (x y : B) :
    (x ⟶[SSet.{u}] y) ⊗ markedBarEvaluationDiagonal F y ⟶ markedBarEvaluationDiagonal F x where
  app d := ↾fun a ↦ markedBarEvaluationDiagonalAction F a.1 a.2
  naturality d e k := by
    apply ConcreteCategory.hom_ext
    rintro ⟨g, a⟩
    let t := (SimplexCategory.toCat.map k.unop).toFunctor
    let R := markedBarEvaluationPrecompose F g ⋙ markedBarEvaluationDegreeMap F x k
    let L := markedBarEvaluationDegreeMap F y k ⋙
      markedBarEvaluationPrecompose F ((x ⟶[SSet.{u}] y).map k g)
    change t ⋙ a ⋙ L = t ⋙ a ⋙ R
    exact congrArg (fun f ↦ t ⋙ a ⋙ f) (markedBarEvaluationPrecompose_naturality F k g).symm

private def barMarkedAction (x y : B) :
    sharpHom x y ⊗ markedBarEvaluationDiagonalMarked F y ⟶ markedBarEvaluationDiagonalMarked F x where
  hom := barUnderlyingAction F x y
  map_mem {e} he := by
    let z := SSet.yonedaEquiv e
    let a : barChain F y (op ⦋1⦌) := z.2
    let j := a.obj 1
    have h := he.2
    change SSet.yonedaEquiv.symm (markedBarFinalFactorization F y (e ≫ snd _ _)).2.value ∈
      F.marked (markedBarFinalFactorization F y (e ≫ snd _ _)).2.label at h
    change SSet.yonedaEquiv.symm (markedBarFinalFactorization F x (e ≫ barUnderlyingAction F x y)).2.value ∈
      F.marked (markedBarFinalFactorization F x (e ≫ barUnderlyingAction F x y)).2.label
    unfold markedBarFinalFactorization at h ⊢
    rw [SSet.yonedaEquiv_comp] at h ⊢
    exact h

private theorem barMarkedAction_id (x : B) :
    (λ_ (markedBarEvaluationDiagonalMarked F x)).inv ≫
        sharpId x ▷ markedBarEvaluationDiagonalMarked F x ≫ barMarkedAction F x x = 𝟙 _ := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  change a ⋙ markedBarEvaluationPrecompose F ((eId SSet.{u} x).app d PUnit.unit) = a
  exact (congrArg (a ⋙ ·) (markedBarEvaluationPrecompose_id F x d)).trans a.comp_id

private theorem barMarkedAction_comp (x y z : B) :
    (α_ (sharpHom x y) (sharpHom y z) (markedBarEvaluationDiagonalMarked F z)).inv ≫
      sharpComp x y z ▷ markedBarEvaluationDiagonalMarked F z ≫ barMarkedAction F x z =
    sharpHom x y ◁ barMarkedAction F y z ≫ barMarkedAction F x y := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨g, h, a⟩
  change a ⋙ markedBarEvaluationPrecompose F (barLabelComp g h) =
    a ⋙ markedBarEvaluationPrecompose F h ⋙ markedBarEvaluationPrecompose F g
  exact congrArg (a ⋙ ·) (markedBarEvaluationPrecompose_comp F g h)

/-- The original marked bar diagram whose marked values are the evaluated
diagonals and whose label actions are the original precomposition actions. -/
def markedBarDiagonalDiagram : MarkedSimplicialPresheafDiagram B :=
  diagramOfMarkedActions (markedBarEvaluationDiagonalMarked F) (barMarkedAction F)
    (barMarkedAction_id F) (barMarkedAction_comp F)

private theorem markedBarDiagonalDiagram_action (x y : B) :
    (markedBarDiagonalDiagram F).action x y = barMarkedAction F x y :=
  diagramOfMarkedActions_action _ _ _ _ x y

/-- The augmentation of original marked diagrams. Its components are the
marked diagonal augmentations from evaluating the original actions. -/
def markedBarDiagonalDiagramAugmentation : markedBarDiagonalDiagram F ⟶ F :=
  ofMarkedComponents (markedBarEvaluationDiagonalAugmentationMarked F) (fun x y ↦ by
    rw [markedBarDiagonalDiagram_action]
    apply MarkedSSet.hom_ext
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨g, a⟩
    rfl)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
