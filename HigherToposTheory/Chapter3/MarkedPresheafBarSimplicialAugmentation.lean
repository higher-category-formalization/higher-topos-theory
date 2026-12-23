module

public import HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationNerves
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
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

private theorem horizontalEvaluationIndex_eq (x : B) {d : SimplexCategoryᵒᵖ}
    {a b : MarkedBarEvaluationCategory F x d} (f : a ⟶ b) : a.1 = b.1 := by
  change Sigma.SigmaHom a b at f
  cases f
  rfl

private def markedBarHorizontalAugmentationValue (x : B) (q : SimplexCategoryᵒᵖ) :
    markedBarHorizontalEvaluation F x q ⟶ F.diagram.presheaf.value x where
  app _ := ↾fun a ↦ (a.obj 0).1
  naturality _ _ _ := rfl

/-- At every horizontal degree the actual evaluated bar augments by the
original marked action of the initial arrow on its coefficient. -/
def markedBarHorizontalAugmentationValueMarked (x : B) (q : SimplexCategoryᵒᵖ) :
    markedBarHorizontalEvaluationMarked F x q ⟶ F.value x where
  hom := markedBarHorizontalAugmentationValue F x q
  map_mem {e} he := by
    let a : hChain F x q (op ⦋1⦌) := SSet.yonedaEquiv e
    let j := Fin.last q.unop.len
    let z := a.obj j
    let g : (Δ[1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] z.2.label) := SSet.yonedaEquiv.symm z.2.arrow
    let u : (Δ[1] : SSet.{u}) ⟶ (F.diagram.presheaf.value z.2.label) := SSet.yonedaEquiv.symm z.2.value
    have hu : u ∈ F.marked z.2.label := he
    have h := F.action_mem g hu
    have hidx : (a.obj 0).1 = z.1 := horizontalEvaluationIndex_eq F x (a.map (homOfLE (Fin.zero_le j)))
    have heq : SSet.yonedaEquiv (e ≫ markedBarHorizontalAugmentationValue F x q) = z.1 := by
      rw [SSet.yonedaEquiv_comp]
      exact hidx
    have hr : SSet.yonedaEquiv (F.diagram.presheaf.translateSimplex g u) = z.1 := by
      rw [SimplicialPresheaf.translateSimplex_eq, SSet.yonedaEquiv_comp]
      change (F.diagram.presheaf.action x z.2.label).app (op ⦋1⦌)
        (SSet.yonedaEquiv g, SSet.yonedaEquiv u) = z.1
      rw [show SSet.yonedaEquiv g = z.2.arrow from Equiv.apply_symm_apply _ _,
        show SSet.yonedaEquiv u = z.2.value from Equiv.apply_symm_apply _ _]
      exact z.2.augmentation
    exact (SSet.yonedaEquiv.injective (heq.trans hr.symm)).symm ▸ h

private theorem markedBarHorizontalAugmentationValue_naturality (x : B)
    {q r : SimplexCategoryᵒᵖ} (k : q ⟶ r) :
    markedBarHorizontalEvaluationMapMarked F x k ≫ markedBarHorizontalAugmentationValueMarked F x r =
      markedBarHorizontalAugmentationValueMarked F x q := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  let a' : hChain F x q d := a
  let j : Fin (q.unop.len + 1) := k.unop.toOrderHom 0
  change (a'.obj j).1 = (a'.obj 0).1
  exact (horizontalEvaluationIndex_eq F x (a'.map (homOfLE (Fin.zero_le j)))).symm

private def markedBarHorizontalAugmentation (q : SimplexCategoryᵒᵖ) :
    markedBarHorizontalDiagram F q ⟶ F :=
  ofMarkedComponents (fun x ↦ markedBarHorizontalAugmentationValueMarked F x q) (fun x y ↦ by
    rw [markedBarHorizontalDiagram_action]
    apply MarkedSSet.hom_ext
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨g, a⟩
    rfl)

private theorem markedBarHorizontalAugmentation_component (q : SimplexCategoryᵒᵖ) (x : B) :
    component (markedBarHorizontalAugmentation F q) x = markedBarHorizontalAugmentationValueMarked F x q :=
  component_ofMarkedComponents _ _ x

/-- The original simplicial bar diagram is augmented to the original
marked diagram. This augmentation acts on every horizontal degree. -/
def markedBarSimplicialAugmentation :
    markedBarSimplicialDiagram F ⟶ (Functor.const SimplexCategoryᵒᵖ).obj F where
  app := markedBarHorizontalAugmentation F
  naturality q r k := by
    apply marked_component_ext
    intro x
    let E := evaluate x
    change E.map (markedBarHorizontalDiagramMap F k ≫ markedBarHorizontalAugmentation F r) =
      E.map (markedBarHorizontalAugmentation F q ≫ 𝟙 F)
    rw [Category.comp_id, E.map_comp]
    change component (markedBarHorizontalDiagramMap F k) x ≫
      component (markedBarHorizontalAugmentation F r) x = component (markedBarHorizontalAugmentation F q) x
    rw [markedBarHorizontalDiagramMap_component, markedBarHorizontalAugmentation_component,
      markedBarHorizontalAugmentation_component]
    exact markedBarHorizontalAugmentationValue_naturality F x k

/-- The original augmented simplicial object of marked presheaf diagrams. -/
def markedAugmentedSimplicialBar :
    SimplicialObject.Augmented (MarkedSimplicialPresheafDiagram B) where
  left := markedBarSimplicialDiagram F
  right := F
  hom := markedBarSimplicialAugmentation F

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
