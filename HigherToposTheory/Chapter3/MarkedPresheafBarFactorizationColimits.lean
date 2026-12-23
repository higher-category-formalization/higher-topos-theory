module

public import HigherToposTheory.Chapter3.MarkedPresheafBarDegreewisePushout
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegreewisePushout
import all HigherToposTheory.Chapter3.MarkedPresheafBarFamilyUniversalProperty
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseFactorization
import Mathlib.CategoryTheory.Limits.Over

public section

open CategoryTheory Limits Opposite

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {D : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram D)
  (x : D) (d : SimplexCategoryᵒᵖ) (v : (F.diagram.presheaf.value x).obj d)

private abbrev labelsOver := Over (degreeCat D d)

private theorem overLabel_eq {A B : labelsOver (D := D) d} (j : A ⟶ B) :
    A.hom.toFunctor = j.left.toFunctor ⋙ B.hom.toFunctor :=
  (congrArg Cat.Hom.toFunctor j.w).symm

/-- The degreewise relative factorization category is functorial on
ordinary label categories over the original full label category. -/
@[expose, reducible] def degreeFactorizationFunctor : Over (degreeCat D d) ⥤ Cat.{u, u} where
  obj A := Cat.of (DegreeFactorization A.hom.toFunctor F x v)
  map {A B} j :=
    (eqToHom (congrArg (fun R : A.left ⥤ degreeCat D d ↦ Cat.of (DegreeFactorization R F x v))
      (congrArg Cat.Hom.toFunctor j.w).symm) :
        Cat.of (DegreeFactorization A.hom.toFunctor F x v) ⟶ _) ≫
      (DegreeFactorization.precompose B.hom.toFunctor j.left.toFunctor).toCatHom
  map_id A := by
    apply Cat.ext
    let U := A.hom.toFunctor
    let C := DegreeFactorization U F x v
    have h₀ : overLabel_eq d (𝟙 A) = rfl := Subsingleton.elim _ _
    change degreeFactorizationRelabel (F := F) (x := x) (v := v) (𝟭 A.left)
      (overLabel_eq d (𝟙 A)) = 𝟭 C
    rw [h₀]
    change (𝟭 C) ⋙ DegreeFactorization.precompose U (𝟭 A.left) = 𝟭 C
    rw [Functor.id_comp]
    refine CategoryTheory.Functor.ext (fun a ↦ by cases a; rfl) (fun _ _ _ ↦ ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  map_comp f g := by
    apply Cat.ext
    exact (degreeFactorizationRelabel_comp f.left.toFunctor g.left.toFunctor
      (overLabel_eq d f) (overLabel_eq d g)).symm

private theorem degreeFactorizationFunctor_map_families
    {A B : labelsOver (D := D) d} (j : A ⟶ B) {Z : Cat.{u, u}}
    (U : (degreeFactorizationFunctor F x d v).obj B ⟶ Z) :
    degreeFactorizationFamilies A.hom.toFunctor
        (((degreeFactorizationFunctor F x d v).map j ≫ U).toFunctor) =
      j.left.toFunctor ⋙ degreeFactorizationFamilies B.hom.toFunctor U.toFunctor :=
  degreeFactorizationRelabel_natural j.left.toFunctor (overLabel_eq d j) U.toFunctor

private def degreeFactorizationFunctor_isColimit {I : Type u} [Category.{u} I]
    {Q : I ⥤ Over (degreeCat D d)} {c : Cocone Q} (hc : IsColimit c) :
    IsColimit ((degreeFactorizationFunctor F x d v).mapCocone c) := by
  let E := degreeFactorizationFunctor F x d v
  let P := Over.forget (degreeCat D d)
  let lc := isColimitOfPreserves P hc
  let FC (s : Cocone (Q ⋙ E)) : Cocone (Q ⋙ P) :=
    { pt := Cat.of (Family F x d v s.pt)
      ι := {
        app := fun j ↦ (degreeFactorizationFamilies (Q.obj j).hom.toFunctor
          (s.ι.app j).toFunctor).toCatHom
        naturality := fun a b g ↦ by
          change (Q.map g).left ≫ _ = _ ≫ 𝟙 _
          rw [Category.comp_id]
          apply Cat.ext
          change (Q.map g).left.toFunctor ⋙ degreeFactorizationFamilies _ (s.ι.app b).toFunctor =
            degreeFactorizationFamilies _ (s.ι.app a).toFunctor
          rw [← degreeFactorizationFunctor_map_families F x d v]
          exact congrArg (fun f ↦ degreeFactorizationFamilies _ f.toFunctor)
            ((s.ι.naturality g).trans (Category.comp_id _)) } }
  let U (s : Cocone (Q ⋙ E)) := (lc.desc (FC s)).toFunctor
  have hU (s : Cocone (Q ⋙ E)) :
      U s ⋙ (Family.labelFunctor (F := F) (x := x) (d := d) (v := v) (Z := s.pt)) =
        c.pt.hom.toFunctor := by
    apply congrArg Cat.Hom.toFunctor
    apply lc.hom_ext
    intro j
    have hh := congrArg Cat.Hom.toFunctor (lc.fac (FC s) j)
    apply Cat.ext
    change (c.ι.app j).left.toFunctor ⋙ U s ⋙ Family.labelFunctor =
      (c.ι.app j).left.toFunctor ⋙ c.pt.hom.toFunctor
    change (c.ι.app j).left.toFunctor ⋙ U s = degreeFactorizationFamilies _ (s.ι.app j).toFunctor at hh
    rw [← Functor.assoc, hh, degreeFactorizationFamilies_over]
    exact overLabel_eq d (c.ι.app j)
  let L (s : Cocone (Q ⋙ E)) := (degreeFactorizationFamilyDescent (U s) c.pt.hom.toFunctor (hU s)).toCatHom
  refine IsColimit.mk L (fun s j ↦ ?_) (fun s m hm ↦ ?_)
  · apply Cat.ext
    apply degreeFactorizationFamilies_injective
    change degreeFactorizationFamilies _ ((E.map (c.ι.app j) ≫ L s).toFunctor) = _
    rw [degreeFactorizationFunctor_map_families]
    change (c.ι.app j).left.toFunctor ⋙
      degreeFactorizationFamilies _ (degreeFactorizationFamilyDescent (U s) _ (hU s)) = _
    rw [degreeFactorizationFamilies_descent]
    exact congrArg Cat.Hom.toFunctor (lc.fac (FC s) j)
  · apply Cat.ext
    apply degreeFactorizationFamilies_injective
    change _ = degreeFactorizationFamilies _ (degreeFactorizationFamilyDescent (U s) _ (hU s))
    rw [degreeFactorizationFamilies_descent]
    apply congrArg Cat.Hom.toFunctor
    apply lc.hom_ext
    intro j
    change _ = (P.mapCocone c).ι.app j ≫ lc.desc (FC s)
    rw [lc.fac]
    apply Cat.ext
    change (c.ι.app j).left.toFunctor ⋙ degreeFactorizationFamilies _ m.toFunctor =
      degreeFactorizationFamilies _ (s.ι.app j).toFunctor
    have hn := (degreeFactorizationFunctor_map_families F x d v (c.ι.app j) m).symm
    exact hn.trans (congrArg (fun f ↦ degreeFactorizationFamilies _ f.toFunctor) (hm j))

/-- Relative factorization preserves ordinary colimits over the full
degreewise label category. This uses the exact families represented by
the unaltered connector and coefficient equations. -/
instance degreeFactorizationFunctor_preservesColimitsOfSize :
    PreservesColimitsOfSize.{u, u} (degreeFactorizationFunctor F x d v) where
  preservesColimitsOfShape := {
    preservesColimit := { preserves := fun hc ↦ ⟨degreeFactorizationFunctor_isColimit F x d v hc⟩ } }

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
