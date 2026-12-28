module

public import HigherToposTheory.Chapter7.HypercoverDegreewiseComponents
import all HigherToposTheory.Chapter7.HypercoverDegreewiseComponents

/-!
# Comparing given geometric component labels

An ordinary site comparison supplies the actual maps from the levels of the
hypercover to the discrete sets of geometric components. The per-degree
colimit condition is sufficient to identify the whole simplicial diagram.
-/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality

universe u
noncomputable section

open HypercoverFiniteRefinement HypercoverIndex

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

/-- A given diagram of geometric component labels for the original split hypercovers, together
with its actual component maps and their degreewise universal properties. -/
public structure ComponentRealization (D : Index (ObjectClass.split J X) ⥤ SSet.{u}) where
  /-- Send local simplices of each original hypercover to their component labels. -/
  legs (a : Index (ObjectClass.split J X)) :
    a.obj.left ⟶ (Functor.const Cᵒᵖ).obj (D.obj a)
  /-- The original refinement commutes with the label maps. -/
  naturality {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    r.hom.left ≫ legs b = legs a ≫ (Functor.const Cᵒᵖ).map (D.map r)
  /-- Each vertex set of labels exhibits the colimit of the indicated presheaf degree. -/
  isColimitDegree (a : Index (ObjectClass.split J X)) (n : SimplexCategoryᵒᵖ) :
    IsColimit (((evaluation SimplexCategoryᵒᵖ (Type u)).obj n).mapCocone
      (Cocone.mk (D.obj a) (legs a)))

namespace ComponentRealization

variable {D : Index (ObjectClass.split J X) ⥤ SSet.{u}}

private def stageIso (R : ComponentRealization D) (a : Index (ObjectClass.split J X)) :
    colimit a.obj.left ≅ D.obj a :=
  colimit.isoColimitCocone ⟨Cocone.mk _ (R.legs a),
    evaluationJointlyReflectsColimits _ (R.isColimitDegree a)⟩

private theorem stageIso_leg (R : ComponentRealization D) (a : Index (ObjectClass.split J X))
    (V : Cᵒᵖ) :
    colimit.ι a.obj.left V ≫ (R.stageIso a).hom = (R.legs a).app V :=
  colimit.isoColimitCocone_ι_hom _ _

private theorem stageIso_naturality (R : ComponentRealization D)
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    colimMap r.hom.left ≫ (R.stageIso b).hom = (R.stageIso a).hom ≫ D.map r := by
  apply colimit.hom_ext
  intro V
  rw [← Category.assoc, ι_colimMap, Category.assoc, R.stageIso_leg, ← Category.assoc,
    R.stageIso_leg]
  exact NatTrans.congr_app (R.naturality r) V

set_option backward.isDefEq.respectTransparency false in
/-- A comparison with geometric labels identifies the diagrams on every original refinement. -/
public def diagramIso (R : ComponentRealization D) : strictComponentDiagram J X ≅ D :=
  NatIso.ofComponents (fun a ↦ (degreewiseComponentsIso a.obj.left).symm ≪≫ R.stageIso a)
    (fun {a b} r ↦ by
      let e := degreewiseComponentsIso a.obj.left
      let f := degreewiseComponentsIso b.obj.left
      change degreewiseComponentsMap r.hom.left ≫ (f.inv ≫ (R.stageIso b).hom) =
        (e.inv ≫ (R.stageIso a).hom) ≫ D.map r
      apply (cancel_epi e.hom).1
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      rw [← degreewiseComponentsIso_naturality]
      simp only [Category.assoc]
      change colimMap r.hom.left ≫ f.hom ≫ f.inv ≫ (R.stageIso b).hom = _
      rw [Iso.hom_inv_id_assoc]
      exact R.stageIso_naturality r)

end ComponentRealization

/-- Evaluating at a terminal object of the opposite site gives an explicit diagram of labels. -/
@[expose] public def terminalComponentDiagram (T : Cᵒᵖ) :
    Index (ObjectClass.split J X) ⥤ SSet.{u} where
  obj a := a.obj.left.obj T
  map r := r.hom.left.app T
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The terminal evaluation is a component realization. The maps are restriction along
the original site arrows to the terminal object of the indexing category. -/
public def terminalComponentRealization {T : Cᵒᵖ} (hT : IsTerminal T) :
    ComponentRealization (terminalComponentDiagram (J := J) (X := X) T) where
  legs a := (coconeOfDiagramTerminal hT a.obj.left).ι
  naturality r := by
    apply NatTrans.ext
    funext V
    exact (r.hom.left.naturality (hT.from V)).symm
  isColimitDegree a n :=
    isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj n)
      (colimitOfDiagramTerminal hT a.obj.left)

end
end HigherToposTheory.HypercoverInitiality
