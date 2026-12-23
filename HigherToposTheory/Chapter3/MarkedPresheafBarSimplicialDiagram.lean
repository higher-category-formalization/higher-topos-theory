module

public import HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalEvaluation
public import HigherToposTheory.Chapter3.MarkedPresheafBarLabelAction
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarLabelAction
import all HigherToposTheory.Chapter3.MarkedPresheafPointwiseLimits
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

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

private def horizontalBarUnderlyingAction (q : SimplexCategoryᵒᵖ) (x y : B) :
    (x ⟶[SSet.{u}] y) ⊗ markedBarHorizontalEvaluation F y q ⟶ markedBarHorizontalEvaluation F x q where
  app d := ↾fun t ↦ (show hChain F y q d from t.2) ⋙ markedBarEvaluationPrecompose F t.1
  naturality d e k := by
    apply ConcreteCategory.hom_ext
    rintro ⟨g, t⟩
    let a : hChain F y q d := t
    change a ⋙ markedBarEvaluationDegreeMap F y k ⋙
        markedBarEvaluationPrecompose F ((x ⟶[SSet.{u}] y).map k g) =
      a ⋙ markedBarEvaluationPrecompose F g ⋙ markedBarEvaluationDegreeMap F x k
    exact congrArg (a ⋙ ·) (markedBarEvaluationPrecompose_naturality F k g).symm

private def horizontalBarMarkedAction (q : SimplexCategoryᵒᵖ) (x y : B) :
    sharpHom x y ⊗ markedBarHorizontalEvaluationMarked F y q ⟶
      markedBarHorizontalEvaluationMarked F x q where
  hom := horizontalBarUnderlyingAction F q x y
  map_mem {e} he := by
    have h := he.2
    change SSet.yonedaEquiv.symm (horizontalFinalFactorization F y q (e ≫ snd _ _)).2.value ∈
      F.marked (horizontalFinalFactorization F y q (e ≫ snd _ _)).2.label at h
    change SSet.yonedaEquiv.symm
        (horizontalFinalFactorization F x q (e ≫ horizontalBarUnderlyingAction F q x y)).2.value ∈
      F.marked (horizontalFinalFactorization F x q (e ≫ horizontalBarUnderlyingAction F q x y)).2.label
    unfold horizontalFinalFactorization at h ⊢
    rw [SSet.yonedaEquiv_comp] at h ⊢
    exact h

private theorem horizontalBarMarkedAction_id (q : SimplexCategoryᵒᵖ) (x : B) :
    (λ_ (markedBarHorizontalEvaluationMarked F x q)).inv ≫
        sharpId x ▷ markedBarHorizontalEvaluationMarked F x q ≫ horizontalBarMarkedAction F q x x = 𝟙 _ := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro t
  let a : hChain F x q d := t
  change a ⋙ markedBarEvaluationPrecompose F ((eId SSet.{u} x).app d PUnit.unit) = a
  exact (congrArg (a ⋙ ·) (markedBarEvaluationPrecompose_id F x d)).trans a.comp_id

private theorem horizontalBarMarkedAction_comp (q : SimplexCategoryᵒᵖ) (x y z : B) :
    (α_ (sharpHom x y) (sharpHom y z) (markedBarHorizontalEvaluationMarked F z q)).inv ≫
      sharpComp x y z ▷ markedBarHorizontalEvaluationMarked F z q ≫ horizontalBarMarkedAction F q x z =
    sharpHom x y ◁ horizontalBarMarkedAction F q y z ≫ horizontalBarMarkedAction F q x y := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨g, h, t⟩
  let a : hChain F z q d := t
  change a ⋙ markedBarEvaluationPrecompose F (barLabelComp g h) =
    a ⋙ markedBarEvaluationPrecompose F h ⋙ markedBarEvaluationPrecompose F g
  exact congrArg (a ⋙ ·) (markedBarEvaluationPrecompose_comp F g h)

/-- A horizontal bar degree as an original marked presheaf, with the
original enriched label action on all simplices of every marked value. -/
def markedBarHorizontalDiagram (q : SimplexCategoryᵒᵖ) : MarkedSimplicialPresheafDiagram B :=
  diagramOfMarkedActions (fun x ↦ markedBarHorizontalEvaluationMarked F x q)
    (horizontalBarMarkedAction F q) (horizontalBarMarkedAction_id F q) (horizontalBarMarkedAction_comp F q)

private theorem markedBarHorizontalDiagram_action (q : SimplexCategoryᵒᵖ) (x y : B) :
    (markedBarHorizontalDiagram F q).action x y = horizontalBarMarkedAction F q x y :=
  diagramOfMarkedActions_action _ _ _ _ x y

private def markedBarHorizontalDiagramMap {q r : SimplexCategoryᵒᵖ} (k : q ⟶ r) :
    markedBarHorizontalDiagram F q ⟶ markedBarHorizontalDiagram F r :=
  ofMarkedComponents (fun x ↦ markedBarHorizontalEvaluationMapMarked F x k) (fun x y ↦ by
    rw [markedBarHorizontalDiagram_action, markedBarHorizontalDiagram_action]
    apply MarkedSSet.hom_ext
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨g, a⟩
    rfl)

private theorem markedBarHorizontalDiagramMap_component {q r : SimplexCategoryᵒᵖ} (k : q ⟶ r) (x : B) :
    component (markedBarHorizontalDiagramMap F k) x = markedBarHorizontalEvaluationMapMarked F x k :=
  component_ofMarkedComponents _ _ x

/-- All horizontal operators assemble into the actual simplicial bar of
the original marked presheaf diagram. -/
def markedBarSimplicialDiagram : SimplexCategoryᵒᵖ ⥤ MarkedSimplicialPresheafDiagram B where
  obj := markedBarHorizontalDiagram F
  map := markedBarHorizontalDiagramMap F
  map_id q := by
    apply marked_component_ext
    intro x
    let E := evaluate x
    change component (markedBarHorizontalDiagramMap F (𝟙 q)) x = E.map (𝟙 _)
    rw [markedBarHorizontalDiagramMap_component, E.map_id]
    exact (markedBarHorizontalEvaluationSimplicialObject F x).map_id q
  map_comp k l := by
    apply marked_component_ext
    intro x
    let E := evaluate x
    change component (markedBarHorizontalDiagramMap F (k ≫ l)) x =
      E.map (markedBarHorizontalDiagramMap F k ≫ markedBarHorizontalDiagramMap F l)
    rw [E.map_comp]
    change component (markedBarHorizontalDiagramMap F (k ≫ l)) x =
      component (markedBarHorizontalDiagramMap F k) x ≫ component (markedBarHorizontalDiagramMap F l) x
    rw [markedBarHorizontalDiagramMap_component, markedBarHorizontalDiagramMap_component,
      markedBarHorizontalDiagramMap_component]
    exact (markedBarHorizontalEvaluationSimplicialObject F x).map_comp k l

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
