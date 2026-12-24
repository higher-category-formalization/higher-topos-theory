module

public import HigherToposTheory.Chapter3.MarkedPresheafBarMarkedDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationNerves
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B)
  {x y : B} {d : SimplexCategoryᵒᵖ}

/-- Precomposition by an original enriched label simplex acts on every bar
factorization, by precomposing its initial arrow. -/
def markedBarEvaluationFiberPrecompose (g : (x ⟶[SSet.{u}] y).obj d)
    (v : (F.diagram.presheaf.value y).obj d) :
    MarkedBarEvaluationFiber F y d v ⥤ MarkedBarEvaluationFiber F x d (barValueAct F g v) where
  obj a :=
    { label := a.label
      arrow := barLabelComp g a.arrow
      value := a.value
      augmentation := (MarkedBarEvaluationFiber.barAct_comp g a.arrow a.value).trans
        (congrArg (barValueAct F g) a.augmentation) }
  map {a b} h :=
    ⟨h.val, (@Category.assoc B (homCategoryAtDegree B d) x y a.label b.label g a.arrow h.val).trans
      (congrArg (barLabelComp g) h.property.1), h.property.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The actual label action on the total evaluation category. -/
def markedBarEvaluationPrecompose (g : (x ⟶[SSet.{u}] y).obj d) :
    MarkedBarEvaluationCategory F y d ⥤ MarkedBarEvaluationCategory F x d :=
  Sigma.desc fun v ↦ markedBarEvaluationFiberPrecompose F g v ⋙ Sigma.incl (barValueAct F g v)

/-- The identity of an original label acts by the identity on bar evaluations. -/
theorem markedBarEvaluationPrecompose_id (x : B) (d : SimplexCategoryᵒᵖ) :
    markedBarEvaluationPrecompose F ((eId SSet.{u} x).app d PUnit.unit) =
      𝟭 (MarkedBarEvaluationCategory F x d) := by
  refine barEvaluationFunctor_ext F x ?_ (fun _ ↦ rfl) ?_
  · intro a
    refine barEvaluationObject_ext F x (MarkedBarEvaluationFiber.barAct_id x a.1) rfl ?_ (by rfl)
    change (barLabelComp ((eId SSet.{u} x).app d PUnit.unit) a.2.arrow) ≍ a.2.arrow
    exact heq_of_eq (@Category.id_comp B (homCategoryAtDegree B d) x a.2.label a.2.arrow)
  · intro a b f
    let := homCategoryAtDegree B d
    let T := markedBarEvaluationPrecompose F ((eId SSet.{u} x).app d PUnit.unit)
    let p : a.2.label ⟶ b.2.label :=
      (barEvaluationLabels F x d).map (X := T.obj a) (Y := T.obj b) (T.map f)
    let q : a.2.label ⟶ b.2.label := (barEvaluationLabels F x d).map f
    change p = 𝟙 a.2.label ≫ q ≫ 𝟙 b.2.label
    have h : p = q := by
      change Sigma.SigmaHom a b at f
      cases f
      rfl
    exact h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Composition of original label simplices acts contravariantly on the
factorization categories. -/
theorem markedBarEvaluationPrecompose_comp {z : B} (g : (x ⟶[SSet.{u}] y).obj d)
    (h : (y ⟶[SSet.{u}] z).obj d) :
    markedBarEvaluationPrecompose F (barLabelComp g h) =
      markedBarEvaluationPrecompose F h ⋙ markedBarEvaluationPrecompose F g := by
  refine barEvaluationFunctor_ext F x ?_ (fun _ ↦ rfl) ?_
  · intro a
    refine barEvaluationObject_ext F x (MarkedBarEvaluationFiber.barAct_comp g h a.1) rfl ?_ (by rfl)
    change (barLabelComp (barLabelComp g h) a.2.arrow) ≍ barLabelComp g (barLabelComp h a.2.arrow)
    exact heq_of_eq (@Category.assoc B (homCategoryAtDegree B d) x y z a.2.label g h a.2.arrow)
  · intro a b f
    let := homCategoryAtDegree B d
    let T := markedBarEvaluationPrecompose F (barLabelComp g h)
    let U := markedBarEvaluationPrecompose F h ⋙ markedBarEvaluationPrecompose F g
    let p : a.2.label ⟶ b.2.label := (barEvaluationLabels F x d).map (T.map f)
    let q : a.2.label ⟶ b.2.label := (barEvaluationLabels F x d).map (U.map f)
    change p = 𝟙 a.2.label ≫ q ≫ 𝟙 b.2.label
    have h : p = q := by
      change Sigma.SigmaHom a b at f
      cases f
      rfl
    exact h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The label action on factorization categories commutes with the original
simplicial operators on labels and diagram values. -/
theorem markedBarEvaluationPrecompose_naturality {e : SimplexCategoryᵒᵖ} (k : d ⟶ e)
    (g : (x ⟶[SSet.{u}] y).obj d) :
    markedBarEvaluationPrecompose F g ⋙ markedBarEvaluationDegreeMap F x k =
      markedBarEvaluationDegreeMap F y k ⋙ markedBarEvaluationPrecompose F ((x ⟶[SSet.{u}] y).map k g) := by
  refine barEvaluationFunctor_ext F x ?_ (fun _ ↦ rfl) ?_
  · intro a
    refine barEvaluationObject_ext F x
      (MarkedBarEvaluationFiber.barValueAct_map F x k g a.1) rfl ?_ (by rfl)
    let b := a.2.label
    change ((x ⟶[SSet.{u}] b).map k (barLabelComp g a.2.arrow)) ≍
      barLabelComp ((x ⟶[SSet.{u}] y).map k g) ((y ⟶[SSet.{u}] b).map k a.2.arrow)
    exact heq_of_eq (SimplicialPresheafDiagram.comp_map k g a.2.arrow)
  · intro a b f
    let := homCategoryAtDegree B e
    let T := markedBarEvaluationPrecompose F g ⋙ markedBarEvaluationDegreeMap F x k
    let U := markedBarEvaluationDegreeMap F y k ⋙ markedBarEvaluationPrecompose F ((x ⟶[SSet.{u}] y).map k g)
    let p : a.2.label ⟶ b.2.label := (barEvaluationLabels F x e).map (T.map f)
    let q : a.2.label ⟶ b.2.label := (barEvaluationLabels F x e).map (U.map f)
    change p = 𝟙 a.2.label ≫ q ≫ 𝟙 b.2.label
    have h : p = q := by
      change Sigma.SigmaHom a b at f
      cases f
      rfl
    exact h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The degreewise label action on a chain in the evaluated diagonal bar. -/
def markedBarEvaluationDiagonalAction (g : (x ⟶[SSet.{u}] y).obj d)
    (a : ComposableArrows (MarkedBarEvaluationCategory F y d) d.unop.len) :
    ComposableArrows (MarkedBarEvaluationCategory F x d) d.unop.len :=
  a ⋙ markedBarEvaluationPrecompose F g

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
