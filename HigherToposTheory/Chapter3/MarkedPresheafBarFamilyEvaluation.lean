module

public import HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseFactorization
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseFactorization
import all HigherToposTheory.Chapter3.MarkedPresheafBarFamilyArrows

public section

open CategoryTheory CategoryTheory.EnrichedCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MarkedBarFamily

variable {D : SmallSimplicialCategory.{u}} {F : MarkedSimplicialPresheafDiagram D}
  {x : D} {d : SimplexCategoryᵒᵖ} {v : (F.diagram.presheaf.value x).obj d}
  {Z : Type u} [SmallCategory Z]

local notation "J" => Family.labelFunctor (F := F) (x := x) (d := d) (v := v) (Z := Z)

local notation "C" => DegreeFactorization J F x v

private def evaluationObj (a : C) : Z := a.label.obj a.decoration

private def evaluationMap {a b : C} (g : a ⟶ b) : evaluationObj a ⟶ evaluationObj b :=
  let g' : DegreeFactorization.Hom a b := g
  eqToHom (congrArg a.label.obj (DegreeFactorization.arrowDecoration_source g).symm) ≫
    g'.val.2 (DegreeFactorization.arrowDecoration g) ≫
      eqToHom (congrArg b.label.obj (DegreeFactorization.arrowDecoration_target g))

private theorem evaluationMap_id (a : C) : evaluationMap (𝟙 a) = 𝟙 (evaluationObj a) := by
  let z := DegreeFactorization.arrowDecoration (𝟙 a)
  change eqToHom (congrArg a.label.obj (DegreeFactorization.arrowDecoration_source (𝟙 a)).symm) ≫
    eqToHom (congrArg a.label.obj z.source_id) ≫
      eqToHom (congrArg a.label.obj (DegreeFactorization.arrowDecoration_target (𝟙 a))) = 𝟙 (evaluationObj a)
  simp only [eqToHom_trans, eqToHom_refl]
  rfl

private theorem evaluationMap_comp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    evaluationMap (f ≫ g) = evaluationMap f ≫ evaluationMap g := by
  let f' : DegreeFactorization.Hom a b := f
  let g' : DegreeFactorization.Hom b c := g
  let t := DegreeFactorization.arrowDecoration (f ≫ g)
  let l := ArrowDecoration.leftPart f'.val.1 g'.val.1 t
  let r := ArrowDecoration.rightPart f'.val.1 g'.val.1 t
  have hl : l = DegreeFactorization.arrowDecoration f := ArrowDecoration.ext rfl g'.property.2
  have hr : r = DegreeFactorization.arrowDecoration g := ArrowDecoration.ext f'.property.1 rfl
  change eqToHom (congrArg a.label.obj (DegreeFactorization.arrowDecoration_source (f ≫ g)).symm) ≫
    (eqToHom (congrArg a.label.obj (ArrowDecoration.source_prefix f'.val.1 g'.val.1 t).symm) ≫
      f'.val.2 l ≫ g'.val.2 r ≫
      eqToHom (congrArg c.label.obj (ArrowDecoration.target_suffix f'.val.1 g'.val.1 t))) ≫
    eqToHom (congrArg c.label.obj (DegreeFactorization.arrowDecoration_target (f ≫ g))) = _
  rw [Family.hom_apply_congr f'.val hl, Family.hom_apply_congr g'.val hr]
  simp only [evaluationMap, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rfl

/-- Evaluate a family on the original connector and coefficient,
with its arrow components evaluated on the exact decorated arrow. -/
def evaluation : C ⥤ Z where
  obj := evaluationObj
  map := evaluationMap
  map_id := evaluationMap_id
  map_comp := evaluationMap_comp

end MarkedBarFamily

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
