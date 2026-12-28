module

public import HigherToposTheory.Chapter7.BoundedHypercoverColimit
public import HigherToposTheory.Chapter7.HypercoverFiniteRefinement
import all HigherToposTheory.Chapter7.HypercoverFiniteRefinement

/-!
# Degreewise components of the original split hypercover

Here components are taken separately in each presheaf degree. For a
connected étale presentation, the labels must be the actual components of
the étale schemes in that degree.
-/

open CategoryTheory CategoryTheory.Functor Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality

universe u
noncomputable section

open HypercoverFiniteRefinement
open HypercoverIndex

variable {C : Type u} [SmallCategory C]

/-- Apply the presheaf colimit in each simplicial degree. -/
@[expose] public def degreewiseComponents (W : Cᵒᵖ ⥤ SSet.{u}) : SSet.{u} :=
  levels W ⋙ colim

private abbrev levelEvaluation (n : SimplexCategoryᵒᵖ) :=
  (evaluation SimplexCategoryᵒᵖ (Type u)).obj n

private abbrev levelMap {W V : Cᵒᵖ ⥤ SSet.{u}} (f : W ⟶ V)
    (n : SimplexCategoryᵒᵖ) :
    (levels W).obj n ⟶ (levels V).obj n :=
  (whiskeringRight _ _ _).obj (levelEvaluation n) |>.map f

set_option backward.isDefEq.respectTransparency false in
/-- The component map induced by the given refinement in every degree. -/
public def degreewiseComponentsMap {W V : Cᵒᵖ ⥤ SSet.{u}} (f : W ⟶ V) :
    degreewiseComponents W ⟶ degreewiseComponents V where
  app n := colimMap (levelMap f n)
  naturality n m g := by
    change colim.map ((levels W).map g) ≫ colim.map (levelMap f m) =
      colim.map (levelMap f n) ≫ colim.map ((levels V).map g)
    rw [← Functor.map_comp colim, ← Functor.map_comp colim]
    apply congrArg (fun t ↦ (colim : (Cᵒᵖ ⥤ Type u) ⥤ Type u).map t)
    apply NatTrans.ext
    funext T
    exact (f.app T).naturality g

set_option backward.isDefEq.respectTransparency false in
/-- Degreewise components give the chosen strict simplicial colimit, with the same operators. -/
public def degreewiseComponentsIso (W : Cᵒᵖ ⥤ SSet.{u}) :
    colimit W ≅ degreewiseComponents W :=
  NatIso.ofComponents (colimitObjIsoColimitCompEvaluation W) (fun g ↦
    colimit_map_colimitObjIsoColimitCompEvaluation_hom W g)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison carries the original colimit of an arrow to its degreewise component map. -/
public theorem degreewiseComponentsIso_naturality {W V : Cᵒᵖ ⥤ SSet.{u}} (f : W ⟶ V) :
    colimMap f ≫ (degreewiseComponentsIso V).hom =
      (degreewiseComponentsIso W).hom ≫ degreewiseComponentsMap f := by
  ext n : 1
  apply colimit_obj_ext
  intro T
  simp only [NatTrans.comp_app]
  rw [← Category.assoc ((colimit.ι W T).app n), ← NatTrans.comp_app, ι_colimMap,
    NatTrans.comp_app, Category.assoc]
  change (f.app T).app n ≫ (colimit.ι V T).app n ≫
      (colimitObjIsoColimitCompEvaluation V n).hom =
    ((colimit.ι W T).app n ≫ (colimitObjIsoColimitCompEvaluation W n).hom) ≫
      colimMap (levelMap f n)
  rw [colimitObjIsoColimitCompEvaluation_ι_app_hom, colimitObjIsoColimitCompEvaluation_ι_app_hom,
    ι_colimMap]
  rfl

/-- The ordinary diagram of degreewise components and strict refinement maps. -/
@[expose] public def strictComponentDiagram (J : GrothendieckTopology C) (X : C) :
    Index (ObjectClass.split J X) ⥤ SSet.{u} where
  obj a := degreewiseComponents a.obj.left
  map r := degreewiseComponentsMap r.hom.left
  map_id a := by
    ext n : 1
    change colim.map (𝟙 ((levels a.obj.left).obj n)) = 𝟙 _
    exact colim.map_id _
  map_comp r s := by
    ext n : 1
    change colim.map (levelMap r.hom.left n ≫ levelMap s.hom.left n) = _
    exact colim.map_comp _ _

end
end HigherToposTheory.HypercoverInitiality
