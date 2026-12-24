module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelabelEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelabelEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationNerves
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
  (F : MarkedSimplicialPresheafDiagram D) (x : D) (d : SimplexCategoryᵒᵖ)

/-- A factorization with its initial connector in the full label and
its coefficient at a label of the chosen subdiagram. This is the data
at the first vertex of the evaluated extended bar. -/
@[ext]
structure MarkedBarRelativeFactorization (v : (F.diagram.presheaf.value x).obj d) where
  label : B
  connector : (x ⟶[SSet.{u}] i.obj label).obj d
  coefficient : (F.diagram.presheaf.value (i.obj label)).obj d
  augmentation : barValueAct F connector coefficient = v

variable {i F x d} {v : (F.diagram.presheaf.value x).obj d}

namespace MarkedBarRelativeFactorization

local notation "C" => MarkedBarRelativeFactorization i F x d v

/-- Forget the restriction on intermediate labels. The connector and
the coefficient remain unchanged. -/
def toFull (a : C) : MarkedBarEvaluationFiber F x d v :=
  ⟨i.obj a.label, a.connector, a.coefficient, a.augmentation⟩

/-- A relative factorization map uses an arrow of the smaller label
category and the original compatibility in the full label category. -/
@[expose]
def Hom (a b : C) :=
  { g : (a.label ⟶[SSet.{u}] b.label).obj d //
    barLabelComp a.connector ((i.map a.label b.label).app d g) = b.connector ∧
      barValueAct F ((i.map a.label b.label).app d g) b.coefficient = a.coefficient }

private def fullHom {a b : C} (g : Hom a b) : a.toFull ⟶ b.toFull :=
  ⟨((i.map a.label b.label).app d g.val), g.property⟩

instance : Category.{u} C where
  Hom := Hom
  id a := by
    let := homCategoryAtDegree B d
    refine ⟨𝟙 a.label, ?_⟩
    have h : ((i.map a.label a.label).app d (𝟙 a.label)) = (eId SSet.{u} (i.obj a.label)).app d PUnit.unit :=
      (degreeFunctor i d).map_id a.label
    change barLabelComp a.connector (((i.map a.label a.label).app d (𝟙 a.label))) = a.connector ∧
      barValueAct F (((i.map a.label a.label).app d (𝟙 a.label))) a.coefficient = a.coefficient
    rw [h]
    exact ⟨@Category.comp_id D (homCategoryAtDegree D d) x (i.obj a.label) a.connector,
      MarkedBarEvaluationFiber.barAct_id (i.obj a.label) a.coefficient⟩
  comp {a b c} g h := by
    let := homCategoryAtDegree B d
    refine ⟨barLabelComp g.val h.val, ?_⟩
    rw [show ((i.map a.label c.label).app d (barLabelComp g.val h.val)) = barLabelComp (((i.map a.label b.label).app d g.val)) (((i.map b.label c.label).app d h.val))
      from (degreeFunctor i d).map_comp g.val h.val]
    let g' := (i.map a.label b.label).app d g.val
    let h' := (i.map b.label c.label).app d h.val
    constructor
    · exact (@Category.assoc D (homCategoryAtDegree D d) x (i.obj a.label) (i.obj b.label)
        (i.obj c.label) a.connector g' h').symm.trans
        ((congrArg (fun k ↦ barLabelComp k h') g.property.1).trans h.property.1)
    · exact (MarkedBarEvaluationFiber.barAct_comp g' h' c.coefficient).trans
        ((congrArg (barValueAct F g') h.property.2).trans g.property.2)
  id_comp {a b} g := Subtype.ext (@Category.id_comp B (homCategoryAtDegree B d) a.label b.label g.val)
  comp_id {a b} g := Subtype.ext (@Category.comp_id B (homCategoryAtDegree B d) a.label b.label g.val)
  assoc {a b c e} f g h := Subtype.ext
    (@Category.assoc B (homCategoryAtDegree B d) a.label b.label c.label e.label f.val g.val h.val)

/-- The exact functor to the full marked bar factorization category. -/
def toFullFunctor : C ⥤ MarkedBarEvaluationFiber F x d v where
  obj := toFull
  map {a b} g := by
    change Hom a b at g
    exact fullHom g
  map_id a := Subtype.ext ((degreeFunctor i d).map_id a.label)
  map_comp {a b c} g h := by
    change Hom a b at g
    change Hom b c at h
    exact Subtype.ext ((degreeFunctor i d).map_comp g.val h.val)

/-- In the identity-label case this relative factorization category is
the original category, with precisely its original factors and arrows. -/
def ofFullIdentity (a : MarkedBarEvaluationFiber F x d v) :
    MarkedBarRelativeFactorization (𝟙 D) F x d v :=
  ⟨a.label, a.arrow, a.value, a.augmentation⟩

end MarkedBarRelativeFactorization

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
