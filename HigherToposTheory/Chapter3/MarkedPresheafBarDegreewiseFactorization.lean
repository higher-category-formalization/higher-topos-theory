module

public import HigherToposTheory.Chapter3.MarkedPresheafBarFamilyRepresentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarFamilyRepresentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarFamilyRelative
import all HigherToposTheory.Chapter3.MarkedPresheafBarFamilyArrows
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFactorization
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers

public section

open CategoryTheory CategoryTheory.EnrichedCategory Opposite SSet
open scoped Simplicial

universe u w

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MarkedBarFamily

variable {D : SmallSimplicialCategory.{u}} {F : MarkedSimplicialPresheafDiagram D}
  {x : D} {d : SimplexCategoryᵒᵖ} {v : (F.diagram.presheaf.value x).obj d}
  {K L : Type u} [Category.{w} K] [Category.{w} L]

/-- Relative evaluation over a fixed simplicial degree, for any
ordinary map into that degree's full labels. This includes the family
category's projection to the full labels. -/
@[ext]
structure DegreeFactorization (J : K ⥤ degreeCat D d) (F : MarkedSimplicialPresheafDiagram D)
    (x : D) (v : (F.diagram.presheaf.value x).obj d) where
  label : K
  decoration : Decoration F x d v (J.obj label)

namespace DegreeFactorization

variable {J : K ⥤ degreeCat D d}

local notation "C" => DegreeFactorization J F x v

/-- Relative factorization maps are carried by their native label arrow
and satisfy the original connector and coefficient equations. -/
@[expose]
def Hom (a b : C) :=
  { g : a.label ⟶ b.label //
    a.decoration.connector ≫ J.map g = b.decoration.connector ∧
      barValueAct F (J.map g) b.decoration.coefficient = a.decoration.coefficient }

instance : Category.{w} C where
  Hom := Hom
  id a := ⟨𝟙 a.label, by
    rw [J.map_id]
    exact ⟨Category.comp_id _, MarkedBarEvaluationFiber.barAct_id (J.obj a.label) a.decoration.coefficient⟩⟩
  comp {a b c} g h := by
    refine ⟨g.val ≫ h.val, ?_⟩
    rw [J.map_comp]
    exact ⟨(Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ J.map h.val) g.property.1).trans h.property.1),
      (MarkedBarEvaluationFiber.barAct_comp _ _ _).trans
        ((congrArg (barValueAct F (J.map g.val)) h.property.2).trans g.property.2)⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- Forget the decoration while retaining the native label arrow. -/
@[expose]
def labels : C ⥤ K where
  obj := DegreeFactorization.label
  map {a b} f := (show Hom a b from f).val
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (labels (J := J) (F := F) (x := x) (v := v)).Faithful where
  map_injective h := Subtype.ext h

/-- Change only the intermediate labels of the native degreewise
factorization. The original connector and coefficient stay fixed. -/
def precompose (J : L ⥤ degreeCat D d) (I : K ⥤ L) :
    DegreeFactorization (I ⋙ J) F x v ⥤ DegreeFactorization J F x v where
  obj a := ⟨I.obj a.label, a.decoration⟩
  map {a b} f := by
    change Hom a b at f
    exact ⟨I.map f.val, f.property⟩
  map_id a := Subtype.ext (I.map_id a.label)
  map_comp f g := Subtype.ext (I.map_comp _ _)

/-- A native arrow is one of the original allowed decorations for its
image in the full label. -/
def arrowDecoration {a b : C} (g : a ⟶ b) :
    ArrowDecoration F x d v (J.map ((labels (J := J)).map g)) :=
  let f : Hom a b := g
  ⟨a.decoration.connector, b.decoration.coefficient,
    (congrArg (barValueAct F a.decoration.connector) f.property.2).trans a.decoration.augmentation⟩

theorem arrowDecoration_source {a b : C} (g : a ⟶ b) : (arrowDecoration g).source = a.decoration :=
  Decoration.ext rfl (show Hom a b from g).property.2

theorem arrowDecoration_target {a b : C} (g : a ⟶ b) : (arrowDecoration g).target = b.decoration :=
  Decoration.ext (show Hom a b from g).property.1 rfl

private theorem arrowDecoration_map_id (a : C) :
    (arrowDecoration (𝟙 a)).changeArrow (J.map_id a.label) =
      ⟨a.decoration.connector, a.decoration.coefficient,
        (congrArg (barValueAct F a.decoration.connector) (MarkedBarEvaluationFiber.barAct_id _ _)).trans
          a.decoration.augmentation⟩ :=
  ArrowDecoration.ext rfl rfl

private theorem arrowDecoration_comp_left {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    ArrowDecoration.leftPart (J.map (labels.map f)) (J.map (labels.map g))
      ((arrowDecoration (f ≫ g)).changeArrow (J.map_comp (labels.map f) (labels.map g))) =
        arrowDecoration f :=
  ArrowDecoration.ext rfl (show Hom b c from g).property.2

private theorem arrowDecoration_comp_right {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    ArrowDecoration.rightPart (J.map (labels.map f)) (J.map (labels.map g))
      ((arrowDecoration (f ≫ g)).changeArrow (J.map_comp (labels.map f) (labels.map g))) =
        arrowDecoration g :=
  ArrowDecoration.ext (show Hom a b from f).property.1 rfl

end DegreeFactorization

end MarkedBarFamily

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
