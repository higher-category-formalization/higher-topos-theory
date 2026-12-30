module

public import HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
public import HigherToposTheory.Chapter3.MarkedPresheafBarLabelAction
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationNerves
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers
import all HigherToposTheory.Chapter3.MarkedPresheafBarLabelAction
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory SSet Opposite
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} {F G : MarkedSimplicialPresheafDiagram B}
  (f : F ⟶ G) (x : B)

private theorem barAct_transport {y z : B} {d : SimplexCategoryᵒᵖ}
    (h : (y ⟶[SSet.{u}] z).obj d) (w : (F.diagram.presheaf.value z).obj d) :
    barValueAct G h ((component f z).hom.app d w) =
      (component f y).hom.app d (barValueAct F h w) := by
  let H := marked_component_action f y z
  exact (congrArg (fun m ↦ m.hom.app d (h, w)) H).symm

private def markedBarTransportFiber (d : SimplexCategoryᵒᵖ) (v : (F.diagram.presheaf.value x).obj d) :
    MarkedBarEvaluationFiber F x d v ⥤ MarkedBarEvaluationFiber G x d ((component f x).hom.app d v) where
  obj a :=
    ⟨a.label, a.arrow, (component f a.label).hom.app d a.value,
      (barAct_transport f a.arrow a.value).trans (congrArg ((component f x).hom.app d) a.augmentation)⟩
  map {a b} g :=
    ⟨g.val, g.property.1,
      (barAct_transport f g.val b.value).trans (congrArg ((component f a.label).hom.app d) g.property.2)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Transport each coefficient of the original evaluated bar along the
actual marked natural transformation, leaving its label arrows fixed. -/
def markedBarTransportEvaluation (d : SimplexCategoryᵒᵖ) :
    MarkedBarEvaluationCategory F x d ⥤ MarkedBarEvaluationCategory G x d :=
  Sigma.desc (fun v ↦ markedBarTransportFiber f x d v ⋙ Sigma.incl _)

/-- Coefficient transport commutes with the original vertical operators. -/
theorem markedBarTransportEvaluation_vertical {d e : SimplexCategoryᵒᵖ} (k : d ⟶ e) :
    markedBarTransportEvaluation f x d ⋙ markedBarEvaluationDegreeMap G x k =
      markedBarEvaluationDegreeMap F x k ⋙ markedBarTransportEvaluation f x e := by
  refine barEvaluationFunctor_ext G x ?_ (fun _ ↦ rfl) ?_
  · intro a
    apply barEvaluationObject_ext G x
    · exact ((component f x).hom.naturality_apply k a.1).symm
    · rfl
    · rfl
    · change (G.diagram.presheaf.value a.2.label).map k ((component f a.2.label).hom.app d a.2.value) ≍
        (component f a.2.label).hom.app e ((F.diagram.presheaf.value a.2.label).map k a.2.value)
      exact heq_of_eq (((component f a.2.label).hom.naturality_apply k a.2.value).symm)
  · intro a b g
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    change Sigma.SigmaHom a b at g
    cases g
    rfl

/-- Coefficient transport is strictly compatible with every original
enriched label action. -/
theorem markedBarTransportEvaluation_action {d : SimplexCategoryᵒᵖ} {y : B}
    (g : (x ⟶[SSet.{u}] y).obj d) :
    markedBarTransportEvaluation f y d ⋙ markedBarEvaluationPrecompose G g =
      markedBarEvaluationPrecompose F g ⋙ markedBarTransportEvaluation f x d := by
  refine barEvaluationFunctor_ext G x ?_ (fun _ ↦ rfl) ?_
  · intro a
    apply barEvaluationObject_ext G x
    · exact barAct_transport f g a.1
    · rfl
    · rfl
    · rfl
  · intro a b t
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    change Sigma.SigmaHom a b at t
    cases t
    rfl

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
