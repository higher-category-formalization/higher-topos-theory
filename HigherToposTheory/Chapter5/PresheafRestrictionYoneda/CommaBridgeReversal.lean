module

import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaBridgeEnrichedCoordinate
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import all HigherToposTheory.Chapter4.PointedMappingFibration
import all LeanFormalizations.Quasicategories.RelativeSliceOpposite
import all LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange
import LeanFormalizations.Quasicategories.PointUndercategoryInitial

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.presheaves

noncomputable section

private abbrev V := (Δ[0] : SSet.{u})

private abbrev actualUnderIdentity {C : SSet.{u}} (x : C _⦋0⦌) :
    V ⟶ simplicialUndercategory (SSet.const (X := V) x) :=
  SSet.const (pointUndercategoryIdentity x) ≫ (simplicialUndercategoryIsoShared _).inv

set_option backward.isDefEq.respectTransparency false in
private theorem ambientOvercategoryIso_identity {C D : SSet.{u}} (e : C ≅ D)
    (x : C _⦋0⦌) (y : D _⦋0⦌) (h : (SSet.const (X := V) x) ≫ e.hom = SSet.const y) :
    (SSet.const (X := V) (pointOvercategoryIdentity x)) ≫
        (ambientOvercategoryIso e (SSet.const x) (SSet.const y) h).hom =
      SSet.const (pointOvercategoryIdentity y) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  apply Under.UnderMorphism.ext
  rw [ambientOvercategoryIso_hom e _ _ h, NatTrans.comp_app, ConcreteCategory.comp_apply,
    leftJoinExtensions_eqToHom_app_right, leftJoinExtensionsPostcomp_app_right,
    pointOvercategoryIdentity_right, pointOvercategoryIdentity_right, SSet.const_comp]
  have he : e.hom.app (op ⦋0⦌) x = y := by
    have hh := congrArg SSet.yonedaEquiv ((SSet.const_comp (X := V) x e.hom).symm.trans h)
    simpa only [SSet.yonedaEquiv_const] using hh
  all_goals
    first
    | exact h
    | exact congrArg (SSet.const (X := simplicialJoin V V)) he

set_option backward.isDefEq.respectTransparency false in
/-- Reversing the actual undercategory slice carries its chosen identity to
the chosen identity of the ambient overcategory. -/
theorem pointSliceOppositeIso_identity {C : SSet.{u}} (x : C _⦋0⦌) :
    (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map (actualUnderIdentity (opObjEquiv.symm x)) ≫
      (pointSliceOppositeIso x).hom = actualPointOvercategoryIdentity x := by
  let y := opObjEquiv.symm x
  have h : (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
      opFunctor.map (SSet.const (X := V) (pointUndercategoryIdentity y)) =
        SSet.const (opObjEquiv.symm (pointUndercategoryIdentity y)) := by
    rw [opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
  have ht : SSet.const (X := V) (opObjEquiv.symm (pointUndercategoryIdentity y)) ≫
      (oppositePointUndercategoryIso y).hom =
      SSet.const (pointOvercategoryIdentity (opObjEquiv.symm y)) := by
    rw [SSet.const_comp, oppositePointUndercategoryIso_app_identity]
  let e := simplicialUndercategoryIsoShared (SSet.const (X := V) y)
  have he : opFunctor.map (actualUnderIdentity y) ≫ opFunctor.map e.hom =
      opFunctor.map (SSet.const (X := V) (pointUndercategoryIdentity y)) := by
    rw [← opFunctor.map_comp]
    change opFunctor.map ((SSet.const (X := V) (pointUndercategoryIdentity y) ≫ e.inv) ≫ e.hom) = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [pointSliceOppositeIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [reassoc_of% he, reassoc_of% h, reassoc_of% ht]
  have ha := ambientOvercategoryIso_identity (opFunctorCompOpFunctorIso.app C)
    (opObjEquiv.symm y) x (oppositeVertexPoint x)
  rw [reassoc_of% ha]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem reversePullbackIso_pointed {X S T : SSet.{u}} (p : X ⟶ T) (i : S ⟶ T) :
    (reversePullbackIso p i).hom.left ≫ pullback.fst p i =
      opFunctor.map (pullback.fst (opFunctor.map p) (opFunctor.map i)) ≫
        (opFunctorCompOpFunctorIso.app X).hom := by
  unfold reversePullbackIso
  exact IsPullback.isoPullback_hom_fst _

set_option backward.isDefEq.respectTransparency false in
private theorem reversePullbackIso_unwind {X S T W : SSet.{u}} (p : X ⟶ T) (i : S ⟶ T)
    (m : W ⟶ pullback p i) :
    opFunctor.map (m ≫ (reversePullbackIso p i).inv.left) ≫
        (opFunctorCompOpFunctorIso.app (pullback (opFunctor.map p) (opFunctor.map i))).hom ≫
        pullback.fst (opFunctor.map p) (opFunctor.map i) =
      opFunctor.map (m ≫ pullback.fst p i) := by
  let U := opFunctorCompOpFunctorIso.{u}
  let R := pullback (opFunctor.map p) (opFunctor.map i)
  let e := reversePullbackIso p i
  let a := pullback.fst (opFunctor.map p) (opFunctor.map i)
  let b := pullback.fst p i
  have ht : e.inv.left ≫ opFunctor.map a = b ≫ (U.app X).inv := by
    apply (cancel_mono (U.app X).hom).1
    rw [Category.assoc, ← reversePullbackIso_pointed p i, ← Category.assoc,
      show e.inv.left ≫ e.hom.left = 𝟙 _ from congrArg Over.Hom.left e.inv_hom_id,
      Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hU : opFunctor.map (U.app X).inv ≫ (U.app X.op).hom = 𝟙 X.op := by
    ext d x
    rfl
  change opFunctor.map (m ≫ e.inv.left) ≫ (U.app R).hom ≫ a =
    opFunctor.map (m ≫ b)
  have hnat : (U.app R).hom ≫ a = opFunctor.map (opFunctor.map a) ≫ (U.app X.op).hom :=
    (U.hom.naturality a).symm
  rw [hnat, ← CategoryTheory.Functor.map_comp_assoc, Category.assoc,
    ht, ← Category.assoc m, CategoryTheory.Functor.map_comp, Category.assoc, hU, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem modelSliceIso_pointed {C : SmallSimplicialCategory.{u}} {S : SSet.{u + 1}}
    (i : S ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift C)).op) (a : C) :
    (modelSliceIso i a).hom.left ≫
        pullback.fst (simplicialOvercategoryProjection
          (coherentUnstraighteningNervePoint (coherentYonedaLiftObject a)))
          ((coherentRealizationAdjunction.homEquiv S.op _) (covariantLabel i)) =
      pullback.fst (opFunctor.map (simplicialUndercategoryProjection
          (SSet.const (X := Δ[0]) (coherentCovariantYonedaVertex a)))) (opFunctor.map i) ≫
        (pointSliceOppositeIso ((coherentNerveVertexEquiv _).symm (coherentYonedaLiftObject a))).hom := by
  unfold modelSliceIso
  exact IsPullback.isoPullback_hom_fst _

set_option backward.isDefEq.respectTransparency false in
/-- The actual identity probe enters the representable unstraightening as
the identity in the point overcategory after reversing its base. -/
theorem modelSliceIso_identity {C : SmallSimplicialCategory.{u}} {S : SSet.{u + 1}}
    (i : S ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift C)).op) (a : C)
    (m : (Δ[0] : SSet.{u + 1}) ⟶ pullback
      (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) (coherentCovariantYonedaVertex a))) i)
    (hm : m ≫ pullback.fst _ _ = actualUnderIdentity (coherentCovariantYonedaVertex a)) :
    let p := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) (coherentCovariantYonedaVertex a))
    let R := pullback (opFunctor.map p) (opFunctor.map i)
    (stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫ opFunctor.map (m ≫ (reversePullbackIso p i).inv.left) ≫
      (opFunctorCompOpFunctorIso.app R).hom ≫ (modelSliceIso i a).hom.left ≫
        pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint (coherentYonedaLiftObject a)))
          ((coherentRealizationAdjunction.homEquiv S.op _) (covariantLabel i)) =
      actualPointOvercategoryIdentity ((coherentNerveVertexEquiv _).symm (coherentYonedaLiftObject a)) := by
  intro p R
  rw [modelSliceIso_pointed]
  rw [reassoc_of% reversePullbackIso_unwind p i m]
  rw [hm]
  exact pointSliceOppositeIso_identity _

end
end HigherToposTheory.presheaves
