module

public import HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
public import HigherToposTheory.Chapter3.MarkedPresheafBarRestriction
public import HigherToposTheory.Chapter3.MarkedPresheafBarLabelAction
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationNerves
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafBarLabelAction
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
  (F : MarkedSimplicialPresheafDiagram D) (x : B)

private abbrev restrictF := (restrict i).obj F

private abbrev relabelBarHom {d : SimplexCategoryᵒᵖ} {y z : B}
    (g : (y ⟶[SSet.{u}] z).obj d) := (i.map y z).app d g

private theorem relabelBarAct {d : SimplexCategoryᵒᵖ} {y z : B}
    (g : (y ⟶[SSet.{u}] z).obj d) (a : (F.diagram.presheaf.value (i.obj z)).obj d) :
    barValueAct (restrictF i F) g a = barValueAct F (relabelBarHom i g) a := by
  let h := SimplicialPresheafDiagram.restrict_action i F.diagram y z
  exact congrArg (fun m ↦ m.app d (g, a)) h

/-- The literal arrow and coefficient transport on each original
factorization fibre across a change of labels. -/
private def markedBarRelabelFiber (d : SimplexCategoryᵒᵖ) (v : (F.diagram.presheaf.value (i.obj x)).obj d) :
    MarkedBarEvaluationFiber ((restrict i).obj F) x d v ⥤ MarkedBarEvaluationFiber F (i.obj x) d v where
  obj a :=
    ⟨i.obj a.label, relabelBarHom i a.arrow, a.value,
      (relabelBarAct i F a.arrow a.value).symm.trans a.augmentation⟩
  map {a b} t :=
    ⟨relabelBarHom i t.val,
      ((degreeFunctor i d).map_comp a.arrow t.val).symm.trans (congrArg (relabelBarHom i) t.property.1),
      (relabelBarAct i F t.val b.value).symm.trans t.property.2⟩
  map_id a := Subtype.ext ((degreeFunctor i d).map_id a.label)
  map_comp s t := Subtype.ext ((degreeFunctor i d).map_comp s.val t.val)

/-- Relabel an actual evaluated chain while retaining the original
evaluated simplex and every coefficient. -/
def markedBarRelabelEvaluation (d : SimplexCategoryᵒᵖ) :
    MarkedBarEvaluationCategory ((restrict i).obj F) x d ⥤ MarkedBarEvaluationCategory F (i.obj x) d :=
  Sigma.desc (fun v ↦ markedBarRelabelFiber i F x d v ⋙ Sigma.incl v)

/-- Relabeling commutes with the vertical operators of the original
evaluated simplicial bar. -/
theorem markedBarRelabelEvaluation_vertical {d e : SimplexCategoryᵒᵖ} (k : d ⟶ e) :
    markedBarRelabelEvaluation i F x d ⋙ markedBarEvaluationDegreeMap F (i.obj x) k =
      markedBarEvaluationDegreeMap ((restrict i).obj F) x k ⋙ markedBarRelabelEvaluation i F x e := by
  refine barEvaluationFunctor_ext F (i.obj x) ?_ (fun _ ↦ rfl) ?_
  · intro a
    apply barEvaluationObject_ext F (i.obj x)
    · rfl
    · rfl
    · change ((i.obj x ⟶[SSet.{u}] i.obj a.2.label).map k (relabelBarHom i a.2.arrow)) ≍
        relabelBarHom i ((x ⟶[SSet.{u}] a.2.label).map k a.2.arrow)
      exact heq_of_eq (((i.map x a.2.label).naturality_apply k a.2.arrow).symm)
    · rfl
  · intro a b t
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change Sigma.SigmaHom a b at t
    cases t with
    | mk t =>
      exact ((i.map _ _).naturality_apply k t.val).symm

/-- Relabeling commutes with the actual enriched action of an arbitrary
original label simplex. -/
theorem markedBarRelabelEvaluation_action {d : SimplexCategoryᵒᵖ} {y : B}
    (g : (x ⟶[SSet.{u}] y).obj d) :
    markedBarRelabelEvaluation i F y d ⋙ markedBarEvaluationPrecompose F ((i.map x y).app d g) =
      markedBarEvaluationPrecompose ((restrict i).obj F) g ⋙ markedBarRelabelEvaluation i F x d := by
  refine barEvaluationFunctor_ext F (i.obj x) ?_ (fun _ ↦ rfl) ?_
  · intro a
    apply barEvaluationObject_ext F (i.obj x)
    · exact (relabelBarAct i F g a.1).symm
    · rfl
    · exact heq_of_eq ((degreeFunctor i d).map_comp g a.2.arrow).symm
    · rfl
  · intro a b t
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change Sigma.SigmaHom a b at t
    cases t
    rfl

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
