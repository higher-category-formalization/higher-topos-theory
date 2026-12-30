module

public import HigherToposTheory.Chapter3.MarkedPresheafBarCoefficientTransport
public import HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialAugmentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarCoefficientTransport
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialAugmentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarLabelAction
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all Mathlib.AlgebraicTopology.SimplexCategory.Basic

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} {F G : MarkedSimplicialPresheafDiagram B} (f : F ⟶ G)

private def markedBarHorizontalTransportUnderlying (x : B) (q : SimplexCategoryᵒᵖ) :
    markedBarHorizontalEvaluation F x q ⟶ markedBarHorizontalEvaluation G x q where
  app d := ↾fun a ↦ (show hChain F x q d from a) ⋙ markedBarTransportEvaluation f x d
  naturality d e k := by
    apply ConcreteCategory.hom_ext
    intro a
    let c : hChain F x q d := a
    exact congrArg (c ⋙ ·) (markedBarTransportEvaluation_vertical f x k).symm

/-- Transport the marked final coefficient of an evaluated bar chain
by the original marked natural transformation. -/
def markedBarHorizontalTransportValue (x : B) (q : SimplexCategoryᵒᵖ) :
    markedBarHorizontalEvaluationMarked F x q ⟶ markedBarHorizontalEvaluationMarked G x q where
  hom := markedBarHorizontalTransportUnderlying f x q
  map_mem {e} he := by
    let a : hChain F x q (op ⦋1⦌) := SSet.yonedaEquiv e
    let y := (a.obj (Fin.last q.unop.len)).2.label
    let w := (a.obj (Fin.last q.unop.len)).2.value
    have hm : SSet.yonedaEquiv.symm w ∈ F.marked y := he
    have hn := (component f y).map_mem hm
    change SSet.yonedaEquiv.symm
        (horizontalFinalFactorization G x q (e ≫ markedBarHorizontalTransportUnderlying f x q)).2.value ∈
      G.marked (horizontalFinalFactorization G x q (e ≫ markedBarHorizontalTransportUnderlying f x q)).2.label
    unfold horizontalFinalFactorization
    rw [SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv.symm ((component f y).hom.app (op ⦋1⦌) w) ∈ G.marked y
    have heq : SSet.yonedaEquiv (SSet.yonedaEquiv.symm w ≫ (component f y).hom) =
      (component f y).hom.app (op ⦋1⦌) w := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    rwa [← heq, Equiv.symm_apply_apply]

private theorem markedBarHorizontalTransportValue_naturality (x : B)
    {q r : SimplexCategoryᵒᵖ} (k : q ⟶ r) :
    markedBarHorizontalEvaluationMapMarked F x k ≫ markedBarHorizontalTransportValue f x r =
      markedBarHorizontalTransportValue f x q ≫ markedBarHorizontalEvaluationMapMarked G x k := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  rfl

/-- Coefficient transport in the actual original marked bar degree. -/
def markedBarHorizontalTransport (q : SimplexCategoryᵒᵖ) :
    markedBarHorizontalDiagram F q ⟶ markedBarHorizontalDiagram G q :=
  ofMarkedComponents (fun x ↦ markedBarHorizontalTransportValue f x q) (fun x y ↦ by
    rw [markedBarHorizontalDiagram_action, markedBarHorizontalDiagram_action]
    apply MarkedSSet.hom_ext
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨g, a⟩
    let c : hChain F y q d := a
    change c ⋙ markedBarEvaluationPrecompose F g ⋙ markedBarTransportEvaluation f x d =
      c ⋙ markedBarTransportEvaluation f y d ⋙ markedBarEvaluationPrecompose G g
    exact congrArg (c ⋙ ·) (markedBarTransportEvaluation_action f x g).symm)

private theorem markedBarHorizontalTransport_component (q : SimplexCategoryᵒᵖ) (x : B) :
    component (markedBarHorizontalTransport f q) x = markedBarHorizontalTransportValue f x q :=
  component_ofMarkedComponents _ _ x

/-- The map of actual marked simplicial bars induced by an original
marked transformation. -/
def markedBarSimplicialTransport : markedBarSimplicialDiagram F ⟶ markedBarSimplicialDiagram G where
  app := markedBarHorizontalTransport f
  naturality q r k := by
    apply marked_component_ext
    intro x
    let E := evaluate x
    change E.map (_ ≫ _) = E.map (_ ≫ _)
    rw [E.map_comp, E.map_comp]
    change component (markedBarHorizontalDiagramMap F k) x ≫
        component (markedBarHorizontalTransport f r) x =
      component (markedBarHorizontalTransport f q) x ≫ component (markedBarHorizontalDiagramMap G k) x
    rw [markedBarHorizontalTransport_component, markedBarHorizontalTransport_component,
      markedBarHorizontalDiagramMap_component, markedBarHorizontalDiagramMap_component]
    exact markedBarHorizontalTransportValue_naturality f x k

/-- The actual augmentation commutes with coefficient transport. -/
theorem markedBarSimplicialTransport_augmentation (q : SimplexCategoryᵒᵖ) :
    (markedBarSimplicialTransport f).app q ≫ (markedBarSimplicialAugmentation G).app q =
      (markedBarSimplicialAugmentation F).app q ≫ f := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  change E.map (_ ≫ _) = E.map (_ ≫ _)
  rw [E.map_comp, E.map_comp]
  change component (markedBarHorizontalTransport f q) x ≫ component (markedBarHorizontalAugmentation G q) x =
    component (markedBarHorizontalAugmentation F q) x ≫ component f x
  rw [markedBarHorizontalTransport_component, markedBarHorizontalAugmentation_component,
    markedBarHorizontalAugmentation_component]
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  rfl

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
