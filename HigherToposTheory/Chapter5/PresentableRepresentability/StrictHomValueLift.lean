module

import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictModelValueLift
import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictNerveYoneda
import all HigherToposTheory.Chapter5.PresentableRepresentability.FullyFaithfulYonedaRestriction
import all HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter3.CovariantMappingSimplexComparisons

open CategoryTheory BraidedCategory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.EnrichedEquivalence (congr_id congr_comp)
open HigherToposTheory.NativeCoherentOpposite (opHom)
open scoped Simplicial MonoidalClosed

universe u

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

private abbrev V := SSet.uliftFunctor.{u+2,u+1}
private abbrev U := SSet.uliftFunctor.{u+1,u}

private def presheafOfKanFunctor {D : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} (NativeCoherentOpposite.O D) KanCat.{u}) : SimplicialPresheaf D where
  obj x := (F.obj x).obj
  map x y := F.map x y
  map_id x := F.map_id x
  map_comp x y z := by
    have h := F.map_comp x y z
    rw [RelativeNerve.kanComposition] at h
    exact h

private theorem kanLabel_presheafOfKanFunctor {D : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} (NativeCoherentOpposite.O D) KanCat.{u}) :
    kanLabel (presheafOfKanFunctor F) (fun x ↦ (F.obj (op x)).property) = F :=
  EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun _ _ ↦ Category.comp_id _)

private def conjugateKanLabel {D : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} (NativeCoherentOpposite.O D) KanCat.{u}) (B : NativeCoherentOpposite.O D → KanCat.{u})
    (e : ∀ x, F.obj x ≅ B x) : EnrichedFunctor SSet.{u} (NativeCoherentOpposite.O D) KanCat.{u} where
  obj := B
  map x y := F.map x y ≫ (Iso.eHomCongr SSet.{u} (e x) (e y)).hom
  map_id x := by
    rw [← Category.assoc, F.map_id, congr_id]
  map_comp x y z := by
    rw [← Category.assoc, F.map_comp, Category.assoc, congr_comp,
      tensorHom_comp_tensorHom_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem simplicial_eHomEquiv_eq_curry {X Y : SSet.{u}} (f : X ⟶ Y) :
    eHomEquiv SSet.{u} f = curry' f := by
  apply MonoidalClosed.curryHomEquiv'.symm.injective
  rw [show MonoidalClosed.curryHomEquiv'.symm (curry' f) = f from uncurry'_curry' f]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem conjugateKanLabel_homotopic {D : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} (NativeCoherentOpposite.O D) KanCat.{u}) (B : NativeCoherentOpposite.O D → KanCat.{u})
    (e : ∀ x, F.obj x ≅ B x) :
    AreHomotopic (liftedSimplicialNerveMap F) (liftedSimplicialNerveMap (conjugateKanLabel F B e)) := by
  let G := conjugateKanLabel F B e
  let P := presheafOfKanFunctor F
  let Q := presheafOfKanFunctor G
  let e' (x : D) : P.value x ≅ Q.value x := (ObjectProperty.ι SSet.KanComplex).mapIso (e (op x))
  have hAct (x y : D) : Q.action x y =
      (x ⟶[SSet.{u}] y) ◁ (e' y).inv ≫ P.action x y ≫ (e' x).hom := by
    let X := P.value y
    let Y := P.value x
    let X' := Q.value y
    let m : (x ⟶[SSet.{u}] y) ⟶ (ihom X).obj Y := F.map (op y) (op x)
    change (β_ _ _).hom ≫ MonoidalClosed.uncurry (m ≫
      (Iso.eHomCongr SSet.{u} (e (op y)) (e (op x))).hom) = _
    have he : (Iso.eHomCongr SSet.{u} (e (op y)) (e (op x))).hom =
        (MonoidalClosed.pre (e' y).inv).app Y ≫ (ihom X').map (e' x).hom := by
      change eHomWhiskerRight SSet.{u} (e' y).inv Y ≫
        eHomWhiskerLeft SSet.{u} X' (e' x).hom = _
      have hr : eHomWhiskerRight SSet.{u} (e' y).inv Y = (pre (e' y).inv).app Y := by
        with_unfolding_all change (λ_ ((ihom X).obj Y)).inv ≫
          (eHomEquiv SSet.{u} (e' y).inv) ▷ ((ihom X).obj Y) ≫
            MonoidalClosed.comp X' X Y = _
        rw [simplicial_eHomEquiv_eq_curry]
        rw [curry'_whiskerRight_comp, Iso.inv_hom_id_assoc]
      have hl : eHomWhiskerLeft SSet.{u} X' (e' x).hom = (ihom X').map (e' x).hom := by
        with_unfolding_all change (ρ_ ((ihom X').obj Y)).inv ≫
          ((ihom X').obj Y) ◁ (eHomEquiv SSet.{u} (e' x).hom) ≫
            MonoidalClosed.comp X' Y (Q.value x) = _
        rw [simplicial_eHomEquiv_eq_curry]
        rw [whiskerLeft_curry'_comp, Iso.inv_hom_id_assoc]
      rw [hr, hl]
    have hu := uncurry_natural_right (m ≫ (pre (e' y).inv).app Y) (e' x).hom
    have hp := uncurry_pre_app (e' y).inv m
    rw [he, ← Category.assoc m, hu, hp]
    simp only [Category.assoc]
    rw [← braiding_naturality_right_assoc]
    rfl
  let t : P.Transformation Q := SimplicialPresheaf.Transformation.ofAction (fun x ↦ (e' x).hom)
    (fun x y ↦ by
      rw [hAct, ← Category.assoc (_ ◁ (e' y).hom), ← whiskerLeft_comp, Iso.hom_inv_id,
        whiskerLeft_id, Category.id_comp])
  have ht := kanLabelPrism_homotopic (fun y ↦ (F.obj (op y)).property)
    (fun y ↦ (G.obj (op y)).property) t (fun y ↦ by
      change simplicialGeometricWeakEquivalences (SimplicialPresheaf.Transformation.mapValue
        (SimplicialPresheaf.Transformation.ofAction _ _) y)
      rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
      exact MorphismProperty.of_isIso _ _)
  rw [kanLabel_presheafOfKanFunctor F, kanLabel_presheafOfKanFunctor G] at ht
  exact ht

set_option backward.isDefEq.respectTransparency false in
private theorem strictHomLabel_lift_map {B : SmallSimplicialCategory.{u}}
    (a : B) (h : ∀ x, (x ⟶[SSet.{u}] a).KanComplex)
    (x y : NativeCoherentOpposite.O (coherentYonedaLift B)) :
    U.map ((kanLabel (coherentRepresentableDiagram a).presheaf h).map
        (op x.unop.down) (op y.unop.down)) ≫
      simplicialULiftExpComparison (x.unop.down ⟶[SSet.{u}] a) (y.unop.down ⟶[SSet.{u}] a) =
      (kanLabel (coherentRepresentableDiagram (coherentYonedaLiftObject a)).presheaf
        (fun t ↦ (kanComplex_ulift_iff _).2 (h t.down))).map x y := by
  let S := (x.unop.down ⟶[SSet.{u}] a)
  let T := (y.unop.down ⟶[SSet.{u}] x.unop.down)
  let R := eComp SSet.{u} y.unop.down x.unop.down a
  apply uncurry_injective
  change uncurry (U.map (MonoidalClosed.curry ((β_ S T).hom ≫ (𝟙 T) ▷ S ≫ R)) ≫
    simplicialULiftExpComparison S (y.unop.down ⟶[SSet.{u}] a)) =
    uncurry (MonoidalClosed.curry ((β_ (U.obj S) (U.obj T)).hom ≫
      (𝟙 (U.obj T)) ▷ U.obj S ≫ (Functor.LaxMonoidal.μ U T S ≫ U.map R)))
  rw [uncurry_map_simplicialULiftExpComparison, uncurry_curry, uncurry_curry,
    id_whiskerRight, Category.id_comp, id_whiskerRight, Category.id_comp,
    Functor.map_comp]
  have hμ : (β_ (U.obj S) (U.obj T)).hom ≫ Functor.LaxMonoidal.μ U T S =
      Functor.LaxMonoidal.μ U S T ≫ U.map (β_ S T).hom := by
    rw [← cancel_mono (Functor.Monoidal.μIso U T S).inv]
    apply CartesianMonoidalCategory.hom_ext <;> simp [← Functor.map_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ U.map R) hμ.symm).trans (Category.assoc _ _ _))

end
end HigherToposTheory.PresentableRepresentability
