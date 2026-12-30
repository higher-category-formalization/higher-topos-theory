module

public import HigherToposTheory.Chapter3.MarkedPresheafBarFamilyArrows
import all HigherToposTheory.Chapter3.MarkedPresheafBarFamilyArrows
import all HigherToposTheory.Chapter3.MarkedPresheafBarDecoratedFactorization
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFactorization
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers

public section

open CategoryTheory CategoryTheory.EnrichedCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MarkedBarFamily

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
  {F : MarkedSimplicialPresheafDiagram D} {x : D} {d : SimplexCategoryᵒᵖ}
  {v : (F.diagram.presheaf.value x).obj d}

local notation "C" => MarkedBarRelativeFactorization i F x d v

/-- Read the decoration at a smaller label as an actual relative
factorization. -/
def decorationRelativeObject (b : B) (z : Decoration F x d v (i.obj b)) : C :=
  ⟨b, z.connector, z.coefficient, z.augmentation⟩

/-- Read a lift of an original smaller label arrow as an actual
relative factorization arrow. -/
def decorationRelativeArrow {b c : B} (g : (b ⟶[SSet.{u}] c).obj d)
    (z : ArrowDecoration F x d v ((i.map b c).app d g)) :
    decorationRelativeObject i b z.source ⟶ decorationRelativeObject i c z.target :=
  ⟨g, rfl, rfl⟩

private def relativeObjectDecoration (a : C) : Decoration F x d v (i.obj a.label) :=
  ⟨a.connector, a.coefficient, a.augmentation⟩

private theorem decorationRelativeObject_inverse (a : C) :
    decorationRelativeObject i a.label (relativeObjectDecoration i a) = a := by
  cases a
  rfl

private def relativeArrowDecoration {a b : C} (g : MarkedBarRelativeFactorization.Hom a b) :
    ArrowDecoration F x d v ((i.map a.label b.label).app d g.val) :=
  ⟨a.connector, b.coefficient,
    (congrArg (barValueAct F a.connector) g.property.2).trans a.augmentation⟩

private theorem relativeArrowDecoration_source {a b : C} (g : MarkedBarRelativeFactorization.Hom a b) :
    decorationRelativeObject i a.label (relativeArrowDecoration i g).source = a :=
  MarkedBarRelativeFactorization.ext rfl (heq_of_eq rfl) (heq_of_eq g.property.2)

private theorem relativeArrowDecoration_target {a b : C} (g : MarkedBarRelativeFactorization.Hom a b) :
    decorationRelativeObject i b.label (relativeArrowDecoration i g).target = b :=
  MarkedBarRelativeFactorization.ext rfl (heq_of_eq g.property.1) (heq_of_eq rfl)

private theorem eqToHom_relative_val {a b : C} (h : a = b) :
    (show MarkedBarRelativeFactorization.Hom a b from eqToHom h).val =
      @eqToHom B (homCategoryAtDegree B d).toCategoryStruct a.label b.label (congrArg MarkedBarRelativeFactorization.label h) := by
  cases h
  rfl

private theorem relativeArrowDecoration_inverse {a b : C} (g : MarkedBarRelativeFactorization.Hom a b) :
    eqToHom (relativeArrowDecoration_source i g).symm ≫
      decorationRelativeArrow i g.val (relativeArrowDecoration i g) ≫
      eqToHom (relativeArrowDecoration_target i g) = (show a ⟶ b from g) := by
  apply Subtype.ext
  let CatB := homCategoryAtDegree B d
  let := CatB
  change @CategoryStruct.comp _ CatB.toCategoryStruct _ _ _
      (show (a.label ⟶[SSet.{u}] a.label).obj d from
        (show MarkedBarRelativeFactorization.Hom _ _ from eqToHom (relativeArrowDecoration_source i g).symm).val)
      (g.val ≫ (show MarkedBarRelativeFactorization.Hom _ _ from eqToHom (relativeArrowDecoration_target i g)).val) =
    g.val
  rw [eqToHom_relative_val, eqToHom_relative_val]
  change (𝟙 a.label) ≫ g.val ≫ (𝟙 b.label) = g.val
  exact (Category.id_comp _).trans (Category.comp_id _)

end MarkedBarFamily

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
