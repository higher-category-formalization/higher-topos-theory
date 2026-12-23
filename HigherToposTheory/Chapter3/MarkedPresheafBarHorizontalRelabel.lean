module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelabelEvaluation
public import HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialAugmentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelabelEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialAugmentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarLabelAction
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all Mathlib.AlgebraicTopology.SimplexCategory.Basic

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
  (F : MarkedSimplicialPresheafDiagram D)

private def markedBarHorizontalRelabelUnderlying (x : B) (q : SimplexCategoryᵒᵖ) :
    markedBarHorizontalEvaluation ((restrict i).obj F) x q ⟶ markedBarHorizontalEvaluation F (i.obj x) q where
  app d := ↾fun a ↦ (show hChain ((restrict i).obj F) x q d from a) ⋙ markedBarRelabelEvaluation i F x d
  naturality d e k := by
    apply ConcreteCategory.hom_ext
    intro a
    let c : hChain ((restrict i).obj F) x q d := a
    exact congrArg (c ⋙ ·) (markedBarRelabelEvaluation_vertical i F x k).symm

/-- Relabeling the actual evaluated horizontal degree retains its
final coefficient and hence its original marking. -/
def markedBarHorizontalRelabelValue (x : B) (q : SimplexCategoryᵒᵖ) :
    markedBarHorizontalEvaluationMarked ((restrict i).obj F) x q ⟶
      markedBarHorizontalEvaluationMarked F (i.obj x) q where
  hom := markedBarHorizontalRelabelUnderlying i F x q
  map_mem {e} he := by
    change SSet.yonedaEquiv.symm
        (horizontalFinalFactorization F (i.obj x) q (e ≫ markedBarHorizontalRelabelUnderlying i F x q)).2.value ∈
      F.marked (horizontalFinalFactorization F (i.obj x) q (e ≫ markedBarHorizontalRelabelUnderlying i F x q)).2.label
    unfold horizontalFinalFactorization
    rw [SSet.yonedaEquiv_comp]
    exact he

private theorem markedBarHorizontalRelabelValue_naturality (x : B)
    {q r : SimplexCategoryᵒᵖ} (k : q ⟶ r) :
    markedBarHorizontalEvaluationMapMarked ((restrict i).obj F) x k ≫ markedBarHorizontalRelabelValue i F x r =
      markedBarHorizontalRelabelValue i F x q ≫ markedBarHorizontalEvaluationMapMarked F (i.obj x) k := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  rfl

/-- The actual horizontal degree comparison as a map of the original
enriched marked diagrams. -/
def markedBarHorizontalRelabel (q : SimplexCategoryᵒᵖ) :
    markedBarHorizontalDiagram ((restrict i).obj F) q ⟶ (restrict i).obj (markedBarHorizontalDiagram F q) :=
  ofMarkedComponents (fun x ↦ markedBarHorizontalRelabelValue i F x q) (fun x y ↦ by
    rw [markedBarHorizontalDiagram_action, markedAction_restrict, markedBarHorizontalDiagram_action]
    apply MarkedSSet.hom_ext
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨g, a⟩
    let c : hChain ((restrict i).obj F) y q d := a
    change c ⋙ markedBarEvaluationPrecompose ((restrict i).obj F) g ⋙ markedBarRelabelEvaluation i F x d =
      c ⋙ markedBarRelabelEvaluation i F y d ⋙ markedBarEvaluationPrecompose F (relabelBarHom i g)
    exact congrArg (c ⋙ ·) (markedBarRelabelEvaluation_action i F x g).symm)

private theorem markedBarHorizontalRelabel_component (q : SimplexCategoryᵒᵖ) (x : B) :
    component (markedBarHorizontalRelabel i F q) x = markedBarHorizontalRelabelValue i F x q :=
  component_ofMarkedComponents _ _ x

private theorem markedRestrict_component {A C : MarkedSimplicialPresheafDiagram D}
    (f : A ⟶ C) (x : B) :
    component ((restrict i).map f) x = component f (i.obj x) := by
  apply MarkedSSet.hom_ext
  exact SimplicialPresheafDiagram.restrict_component i f.hom x

/-- The relabeling comparison of the actual simplicial marked bar,
with every horizontal operator and the original label actions. -/
def markedBarSimplicialRelabel :
    markedBarSimplicialDiagram ((restrict i).obj F) ⟶ markedBarSimplicialDiagram F ⋙ restrict i where
  app := markedBarHorizontalRelabel i F
  naturality q r k := by
    apply marked_component_ext
    intro x
    let E := evaluate x
    change E.map (_ ≫ _) = E.map (_ ≫ _)
    rw [E.map_comp, E.map_comp]
    change component (markedBarHorizontalDiagramMap ((restrict i).obj F) k) x ≫
        component (markedBarHorizontalRelabel i F r) x =
      component (markedBarHorizontalRelabel i F q) x ≫
        component ((restrict i).map (markedBarHorizontalDiagramMap F k)) x
    rw [markedBarHorizontalRelabel_component, markedBarHorizontalRelabel_component,
      markedRestrict_component, markedBarHorizontalDiagramMap_component, markedBarHorizontalDiagramMap_component]
    exact markedBarHorizontalRelabelValue_naturality i F x k

/-- The actual bar degree comparison commutes with the original marked
augmentation before localization. -/
theorem markedBarHorizontalRelabel_augmentation (q : SimplexCategoryᵒᵖ) :
    (markedBarSimplicialRelabel i F).app q ≫ (restrict i).map ((markedBarSimplicialAugmentation F).app q) =
      (markedBarSimplicialAugmentation ((restrict i).obj F)).app q := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  change E.map (_ ≫ _) = E.map _
  rw [E.map_comp]
  change component (markedBarHorizontalRelabel i F q) x ≫
      component ((restrict i).map (markedBarHorizontalAugmentation F q)) x =
    component (markedBarHorizontalAugmentation ((restrict i).obj F) q) x
  rw [markedBarHorizontalRelabel_component, markedRestrict_component,
    markedBarHorizontalAugmentation_component, markedBarHorizontalAugmentation_component]
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  rfl

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
