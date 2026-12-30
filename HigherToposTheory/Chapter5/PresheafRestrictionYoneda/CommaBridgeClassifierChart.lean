module

import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaBridgeReversal
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaBridgePointProbe
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaBridgeEnrichedCoordinate
import all HigherToposTheory.Chapter2.CoherentUnstraighteningFiber
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaIdentitySource
import all HigherToposTheory.Chapter5.PrintedYonedaMapping

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.presheaves

noncomputable section

private abbrev W := (Δ[0] : SSet.{u})

set_option backward.isDefEq.respectTransparency false in
private theorem reverseSliceIso_vertex {S : SSet.{u}} {P Q : Over S.op} (e : P ≅ Q)
    (m : W ⟶ (reverseSlice P).left) :
    (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map (m ≫ (reverseSliceIso e).hom.left) ≫
      (opFunctorCompOpFunctorIso.app Q.left).hom =
    (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map m ≫
      (opFunctorCompOpFunctorIso.app P.left).hom ≫ e.hom.left := by
  let m' : W ⟶ P.left.op := m
  change _ ≫ opFunctor.map (m' ≫ opFunctor.map e.hom.left) ≫ _ =
    _ ≫ opFunctor.map m' ≫ _ ≫ _
  have he : opFunctor.map (opFunctor.map e.hom.left) ≫ (opFunctorCompOpFunctorIso.app Q.left).hom =
      (opFunctorCompOpFunctorIso.app P.left).hom ≫ e.hom.left :=
    opFunctorCompOpFunctorIso.hom.naturality e.hom.left
  rw [opFunctor.map_comp, Category.assoc, he]

set_option backward.isDefEq.respectTransparency false in
private theorem reversedComparison_projection {S X T : SSet.{u}} (p : X ⟶ T) (b : S ⟶ T)
    {b' : S.op ⟶ T.op} (h : opFunctor.map b = b') {E : Over S.op}
    (e : E ≅ Over.mk (pullback.snd (opFunctor.map p) b')) (v : W ⟶ (reverseSlice E).left) :
    let r : reverseSlice (Over.mk (pullback.snd (opFunctor.map p) b')) ≅
        Over.mk (pullback.snd p b) := h ▸ reversePullbackIso p b
    (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
      opFunctor.map (v ≫ (reverseSliceIso e).hom.left ≫ r.hom.left ≫ pullback.fst p b) =
    (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map v ≫
      (opFunctorCompOpFunctorIso.app E.left).hom ≫ e.hom.left ≫ pullback.fst (opFunctor.map p) b' := by
  subst b'
  dsimp only [eq_rec_constant]
  let n := v ≫ (reverseSliceIso e).hom.left
  have h' := reversePullbackIso_unwind p b (n ≫ (reversePullbackIso p b).hom.left)
  rw [Category.assoc n, show (reversePullbackIso p b).hom.left ≫
      (reversePullbackIso p b).inv.left = 𝟙 _ from congrArg Over.Hom.left (reversePullbackIso p b).hom_inv_id,
    Category.comp_id, Category.assoc n] at h'
  calc
    _ = (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map n ≫
          (opFunctorCompOpFunctorIso.app (pullback (opFunctor.map p) (opFunctor.map b))).hom ≫
          pullback.fst (opFunctor.map p) (opFunctor.map b) := by
      simpa only [n, Category.assoc] using congrArg ((stdSimplex.opIso.{u} ⦋0⦌).inv ≫ ·) h'.symm
    _ = _ := (reassoc_of% reverseSliceIso_vertex e v) _

variable {C : SmallSimplicialCategory.{u}} {S : SSet.{u + 1}}

private abbrev VV := (Δ[0] : SSet.{u + 1})

private abbrev modelProbeBase (_i : S ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift C)).op)
    (z : S _⦋0⦌) : VV ⟶ S.op := SSet.const (opObjEquiv.symm z)

private abbrev modelProbeInput (_i : S ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift C)).op) (a : C) :=
  simplicialUndercategoryProjection (SSet.const (X := VV) (coherentCovariantYonedaVertex a))

set_option backward.isDefEq.respectTransparency false in
private theorem modelProbe_rev_base (i : S ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift C)).op)
    (a : C) (z : S _⦋0⦌) (m : VV ⟶ pullback (modelProbeInput i a) i)
    (hz : m ≫ pullback.snd (modelProbeInput i a) i = SSet.const z) :
    let p := modelProbeInput i a
    let R := pullback (opFunctor.map p) (opFunctor.map i)
    (stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫ opFunctor.map (m ≫ (reversePullbackIso p i).inv.left) ≫
      (opFunctorCompOpFunctorIso.app R).hom ≫ pullback.snd (opFunctor.map p) (opFunctor.map i) =
    modelProbeBase i z := by
  intro p R
  let U := opFunctorCompOpFunctorIso.{u + 1}
  let e := reversePullbackIso p i
  let q := pullback.snd (opFunctor.map p) (opFunctor.map i)
  let h := pullback.snd p i
  have hw : e.inv.left ≫ opFunctor.map q ≫ (U.app S).hom = h := Over.w e.inv
  have ht : e.inv.left ≫ opFunctor.map q = h ≫ (U.app S).inv := by
    apply (cancel_mono (U.app S).hom).1
    rw [Category.assoc, hw, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hU : opFunctor.map (U.app S).inv ≫ (U.app S.op).hom = 𝟙 S.op := by
    ext j x
    rfl
  have hn : (U.app R).hom ≫ q = opFunctor.map (opFunctor.map q) ≫ (U.app S.op).hom :=
    (U.hom.naturality q).symm
  change (stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫ opFunctor.map (m ≫ e.inv.left) ≫
    (U.app R).hom ≫ q = _
  rw [hn, ← CategoryTheory.Functor.map_comp_assoc, Category.assoc m, ht, ← Category.assoc m,
    CategoryTheory.Functor.map_comp, Category.assoc, hU, Category.comp_id]
  rw [hz, opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]

private def modelProbe (i : S ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift C)).op)
    (a : C) (z : S _⦋0⦌) (m : VV ⟶ pullback (modelProbeInput i a) i)
    (hz : m ≫ pullback.snd (modelProbeInput i a) i = SSet.const z) :
    Over.mk (modelProbeBase i z) ⟶ coherentUnstraightening (covariantLabel i) (coherentYonedaLiftObject a) := by
  let p := modelProbeInput i a
  let R := pullback (opFunctor.map p) (opFunctor.map i)
  let n := (stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫
    opFunctor.map (m ≫ (reversePullbackIso p i).inv.left) ≫ (opFunctorCompOpFunctorIso.app R).hom
  let H : Over.mk (modelProbeBase i z) ⟶ Over.mk (pullback.snd (opFunctor.map p) (opFunctor.map i)) :=
    Over.homMk n (modelProbe_rev_base i a z m hz)
  exact H ≫ (modelSliceIso i a).hom

set_option backward.isDefEq.respectTransparency false in
private theorem classifierChart_reverse (i : S ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift C)).op)
    (a : C) (k : ∀ y : C, (y ⟶[SSet.{u}] a).KanComplex) (z : S _⦋0⦌)
    (m : VV ⟶ pullback (modelProbeInput i a) i)
    (hz : m ≫ pullback.snd (modelProbeInput i a) i = SSet.const z) :
    let b := coherentCovariantYonedaDiagram i a k
    let ψ := covariantLabel i
    let e := coherentRepresentableOppositeSpacesDiagramIso ψ a k
    (stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫ opFunctor.map
      (m ≫ (coherentCovariantYonedaDiagramIso i a k).hom.left ≫ pullback.fst pointedSpacesProjection b) =
    (modelProbe i a z m hz ≫ e.hom).left ≫
      pullback.fst (opFunctor.map pointedSpacesProjection) (coherentRepresentableOppositeSpacesDiagram ψ a k) := by
  intro b ψ e
  let pp := pointedSpacesProjection.{u}
  let n := m ≫ (reversePullbackIso (modelProbeInput i a) i).inv.left
  let e₁ := modelSliceIso i a
  let : opFunctor.{u + 1}.IsEquivalence := opEquivalence.isEquivalence_functor
  let h : opFunctor.map b = coherentRepresentableOppositeSpacesDiagram ψ a k := opFunctor.map_preimage _
  have he := reversedComparison_projection pp b h e (n ≫ (reverseSliceIso e₁).hom.left)
  calc
    _ = ((stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫
        opFunctor.map (n ≫ (reverseSliceIso e₁).hom.left) ≫
        (opFunctorCompOpFunctorIso.app (coherentUnstraightening ψ (coherentYonedaLiftObject a)).left).hom ≫
        e.hom.left ≫ pullback.fst (opFunctor.map pp) (coherentRepresentableOppositeSpacesDiagram ψ a k)) := by
      simpa only [coherentCovariantYonedaDiagramIso, Iso.trans_hom, Iso.symm_hom, Over.comp_left,
        Category.assoc, n, e₁, b, e, ψ] using he
    _ = _ := by
      rw [reassoc_of% reverseSliceIso_vertex e₁]
      simp only [modelProbe, Over.comp_left, Over.homMk_left, Category.assoc, n, e₁]
      rfl

set_option backward.isDefEq.respectTransparency false in
private theorem modelProbe_label (i : S ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift C)).op)
    (a : C) (z : S _⦋0⦌) (hz : i.app (op ⦋0⦌) z = coherentCovariantYonedaVertex a) :
    label (modelProbeBase i z) (covariantLabel i) = coherentYonedaLiftObject a := by
  let E := coherentNerveVertexEquiv (coherentYonedaLift C)
  apply E.symm.injective
  let ψ := covariantLabel i
  let w := opObjEquiv.symm z
  change E.symm (coherentUnstraighteningLabel ψ (SSet.yonedaEquiv (SSet.const (X := VV) w))) = _
  rw [SSet.yonedaEquiv_const]
  have h := congrArg SSet.yonedaEquiv (coherentTranspose_point ψ w)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  rw [← h]
  have hi : (coherentRealizationAdjunction.homEquiv S.op _) ψ =
      opFunctor.map i ≫ (opFunctorCompOpFunctorIso.app _).hom :=
    Equiv.apply_symm_apply _ _
  rw [hi, NatTrans.comp_app, ConcreteCategory.comp_apply]
  change opObjEquiv (i.app (op ⦋0⦌) z) = _
  rw [hz]
  exact opObjEquiv.apply_symm_apply _

set_option backward.isDefEq.respectTransparency false in
private theorem pointProbeIdentity_cast {D : SmallSimplicialCategory.{u}} {S : SSet.{u}}
    (p : (Δ[0] : SSet.{u}) ⟶ S) (ψ : coherentRealization.obj S ⟶ D) (a : D)
    (m : Over.mk p ⟶ coherentUnstraightening ψ a)
    (hm : m.left ≫ pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
        ((coherentRealizationAdjunction.homEquiv S _) ψ) =
      actualPointOvercategoryIdentity ((coherentNerveVertexEquiv D).symm a)) :
    let m' := m ≫ (eqToIso (congrArg (fun θ ↦ coherentUnstraightening θ a)
      (Category.comp_id ψ).symm)).hom
    m'.left ≫ pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
        ((coherentRealizationAdjunction.homEquiv S _) (ψ ≫ 𝟙 D)) =
      actualPointOvercategoryIdentity ((coherentNerveVertexEquiv D).symm a) := by
  intro m'
  have h (θ : coherentRealization.obj S ⟶ D) (e : ψ = θ) :
      (m ≫ (eqToIso (congrArg (fun θ ↦ coherentUnstraightening θ a) e)).hom).left ≫
        pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
          ((coherentRealizationAdjunction.homEquiv S _) θ) =
      actualPointOvercategoryIdentity ((coherentNerveVertexEquiv D).symm a) := by
    subst θ
    simpa only [eqToHom_refl, eqToIso.hom, Category.comp_id] using hm
  exact h (ψ ≫ 𝟙 _) (Category.comp_id ψ).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- The specified point of the classifier, expressed in the lifted opposite
point slice, is the nerve edge of the original enriched identity. -/
theorem classifierChart_identity (i : S ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift C)).op)
    (a : C) (h : ∀ y : C, (y ⟶[SSet.{u}] a).KanComplex) (z : S _⦋0⦌)
    (hz : i.app (op ⦋0⦌) z = coherentCovariantYonedaVertex a)
    (m : VV ⟶ pullback (modelProbeInput i a) i)
    (hm₀ : m ≫ pullback.fst (modelProbeInput i a) i = actualUnderIdentity (coherentCovariantYonedaVertex a))
    (hm₁ : m ≫ pullback.snd (modelProbeInput i a) i = SSet.const z) :
    let b := coherentCovariantYonedaDiagram i a h
    let c := m ≫ (coherentCovariantYonedaDiagramIso i a h).hom.left ≫ pullback.fst pointedSpacesProjection b
    let v := (stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫ opFunctor.map c ≫ liftedSliceToOpposite.inv
    (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
      (simplicialOvercategoryHomEquiv liftedPoint VV v).val =
      (coherentNerveEdgeOfPoint (b := (coherentRepresentableKanLabel a h).obj (coherentYonedaLiftObject a))
        (c := coherentOppositeSpacesPoint) (eId SSet.{u + 1} (coherentYonedaLiftObject a) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (unitNatIso.app (a ⟶[SSet.{u}] a)).hom)).val := by
  intro b c v
  let p := modelProbeBase i z
  let ψ := covariantLabel i
  have ha : (label p ψ).down = a := congrArg ULift.down (modelProbe_label i a z hz)
  subst a
  let a := (label p ψ).down
  let M := modelProbe i a z m hm₁
  let m' := M ≫ (eqToIso (congrArg (fun θ ↦ coherentUnstraightening θ (coherentYonedaLiftObject a))
      (Category.comp_id ψ).symm)).hom
  have hM : M.left ≫ pullback.fst (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coherentYonedaLiftObject a)))
      ((coherentRealizationAdjunction.homEquiv S.op _) ψ) =
    actualPointOvercategoryIdentity ((coherentNerveVertexEquiv _).symm (coherentYonedaLiftObject a)) := by
    exact modelSliceIso_identity i a m hm₀
  have hv : v = (classifierProbeCore p ψ a h m').left ≫ pullback.fst
        (simplicialOvercategoryProjection liftedPoint)
        ((coherentRealizationAdjunction.homEquiv S.op _) (ψ ≫ coherentRepresentableKanLabel a h)) := by
    dsimp only [v, c, b]
    rw [← Category.assoc, classifierChart_reverse i a h z m hm₁]
    erw [representableOpposite_projectCore p ψ a h M]
    change (_ ≫ _ ≫ liftedSliceToOpposite.hom) ≫ liftedSliceToOpposite.inv = _
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  erw [hv]
  exact congrArg Subtype.val (classifierProbeEdge_identity p ψ h m'
    (pointProbeIdentity_cast p ψ (coherentYonedaLiftObject a) M hM))

private theorem actualUnderIdentity_projection {D : SSet.{u}} (z : D _⦋0⦌) :
    actualUnderIdentity z ≫ simplicialUndercategoryProjection (SSet.const (X := W) z) =
      SSet.const z := by
  rw [actualUnderIdentity, ← simplicialUndercategoryIsoShared_projection (SSet.const (X := W) z),
    Category.assoc, Iso.inv_hom_id_assoc]
  exact pointUndercategoryIdentity_comp_projection z

private def modelIdentity (i : S ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift C)).op)
    (z : S _⦋0⦌) (t : ((simplicialNerveFunctor.obj (coherentYonedaLift C)).op) _⦋0⦌)
    (ht : i.app (op ⦋0⦌) z = t) :
    VV ⟶ pullback (simplicialUndercategoryProjection (SSet.const (X := VV) t)) i :=
  pullback.lift (actualUnderIdentity t) (SSet.const z) (by
    rw [actualUnderIdentity_projection, SSet.const_comp, ht])

set_option backward.isDefEq.respectTransparency false in
private theorem classifierChart_point_cast (i : S ⟶ (simplicialNerveFunctor.obj (coherentYonedaLift C)).op)
    (a : C) (h : ∀ y : C, (y ⟶[SSet.{u}] a).KanComplex) (z : S _⦋0⦌)
    (t : ((simplicialNerveFunctor.obj (coherentYonedaLift C)).op) _⦋0⦌)
    (ht : i.app (op ⦋0⦌) z = t)
    (he : t = coherentCovariantYonedaVertex a)
    (b : S ⟶ spaces.{u}) (hb : b = coherentCovariantYonedaDiagram i a h) :
    let e : Over.mk (pullback.snd (simplicialUndercategoryProjection (SSet.const (X := VV) t)) i) ≅
        Over.mk (pullback.snd pointedSpacesProjection b) :=
      he.symm ▸ hb.symm ▸ coherentCovariantYonedaDiagramIso i a h
    modelIdentity i z t ht ≫ e.hom.left ≫ pullback.fst pointedSpacesProjection b =
      modelIdentity i z (coherentCovariantYonedaVertex a) (ht.trans he) ≫
        (coherentCovariantYonedaDiagramIso i a h).hom.left ≫
          pullback.fst pointedSpacesProjection (coherentCovariantYonedaDiagram i a h) := by
  subst b
  revert ht
  cases he
  intro ht
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- Under the exact reversed classifier chart the actual printed identity
is the edge of the original realization–singular unit point. -/
theorem printedClassifierPoint_reverse_identity {A : SSet.{u}} (x : A _⦋0⦌) :
    let a := printedYonedaObject x
    let h := fun y ↦ rsKan A y a
    let v := (stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫ opFunctor.map (targetClassifierPoint x) ≫
      liftedSliceToOpposite.inv
    (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
      (simplicialOvercategoryHomEquiv liftedPoint VV v).val =
      (coherentNerveEdgeOfPoint (b := (coherentRepresentableKanLabel a h).obj (coherentYonedaLiftObject a))
        (c := coherentOppositeSpacesPoint) (eId SSet.{u + 1} (coherentYonedaLiftObject a) ≫
          (SSet.uliftFunctor.{u + 1, u}).map (unitNatIso.app (a ⟶[SSet.{u}] a)).hom)).val := by
  intro a h v
  let i := printedYonedaPresheafPresentation A
  let z := printedYonedaEvaluationVertex x
  let m := modelIdentity i z (coherentCovariantYonedaVertex a) (printedYonedaPresheafPresentation_vertex x)
  have hp : targetClassifierPoint x =
      m ≫ (coherentCovariantYonedaDiagramIso i a h).hom.left ≫
        pullback.fst pointedSpacesProjection (coherentCovariantYonedaDiagram i a h) := by
    simp only [targetClassifierPoint]
    rw [← Category.assoc (printedYonedaStrictIdentity x), printedYonedaStrictToPullback_identity, Category.assoc]
    exact classifierChart_point_cast i a h z (i.app (op ⦋0⦌) z) rfl
      (printedYonedaPresheafPresentation_vertex x) (printedYonedaPresheaf x) (printedYonedaPresheaf_eq x)
  dsimp only [v]
  rw [hp]
  exact classifierChart_identity i a h z (printedYonedaPresheafPresentation_vertex x) m
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end
end HigherToposTheory.presheaves
