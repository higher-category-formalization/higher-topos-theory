module

public import HigherToposTheory.Chapter5.PrintedYonedaChangeOfSite
public import HigherToposTheory.Chapter5.PrintedPresheafEvaluation
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy
import all HigherToposTheory.Chapter5.PrintedYonedaEvaluationCollage
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollagePrismComparison
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageKan
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.RepresentableCollage
import all HigherToposTheory.Chapter5.PrintedYonedaChangeOfSite
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import all HigherToposTheory.Chapter5.CartesianParametrizedOvercategories

/-!
# The original identity in Yoneda evaluation

The identity normalization from the representable collage makes the
homotopy-category evaluation bijections commute with the literal
restriction of presheaves.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

local notation "ho" => SSet.mapHomotopyCategory
local notation "hobj" => SSet.HomotopyCategory.mk

section OriginalEvaluation

open EnrichedCategory

private theorem homMk_transport_interval {X : SSet.{v}} {a b c d : X _⦋0⦌}
    (e : Edge a b) (f : Edge c d) (h₀ : a = c) (h₁ : b = d) (h : interval e = interval f) :
    eqToHom (congrArg hobj h₀.symm) ≫ homMk e ≫ eqToHom (congrArg hobj h₁) = homMk f := by
  subst c d
  have he : e = f := Edge.ext (SSet.yonedaEquiv.symm.injective h)
  simp only [he, eqToHom_refl, Category.comp_id, Category.id_comp]

private theorem ordinarySpaceVertex (X : KanCat.{u}) :
    (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋0⦌) (nerveEquiv.symm X) = spaces.ofKan X := by
  apply spaces.vertexEquiv.injective
  rw [spaces.vertexEquiv_ofKan]
  rfl

private def ordinarySpaceEdge {X Y : KanCat.{u}} (f : X ⟶ Y) :
    Edge (spaces.ofKan X) (spaces.ofKan Y) :=
  ((CategoryTheory.nerve.edgeMk f).map (ordinaryToSimplicialNerve KanCat.{u})).ofEq
    (ordinarySpaceVertex X) (ordinarySpaceVertex Y)

private theorem interval_ordinarySpaceEdge {X Y : KanCat.{u}} (f : X ⟶ Y) :
    interval (ordinarySpaceEdge f) = ordinarySpaceInterval f := rfl

private abbrev ordinarySpaceHom {X Y : KanCat.{u}} (f : X ⟶ Y) :=
  homMk (ordinarySpaceEdge f)

@[reassoc]
private theorem ordinarySpaceHom_comp {X Y Z : KanCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ordinarySpaceHom f ≫ ordinarySpaceHom g = ordinarySpaceHom (f ≫ g) := by
  obtain ⟨t⟩ := (CategoryTheory.nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  exact HomotopyCategory.homMk_comp_homMk
    ((t.map (ordinaryToSimplicialNerve KanCat.{u})).ofEq rfl rfl rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem ordinarySpaceHom_eqToHom {X Y : KanCat.{u}} (h : X = Y) :
    ordinarySpaceHom (eqToHom h) = eqToHom (congrArg (fun z ↦ hobj (spaces.ofKan z)) h) := by
  subst Y
  have h : ordinarySpaceEdge (𝟙 X) = Edge.id (spaces.ofKan X) := by
    apply Edge.ext
    change ((CategoryTheory.nerve.edgeMk (𝟙 X)).map (ordinaryToSimplicialNerve KanCat.{u})).edge = _
    rw [CategoryTheory.nerve.edgeMk_id, Edge.map_id]
    have hVertex := ordinarySpaceVertex X
    exact congrArg (fun v ↦ (Edge.id v).edge) hVertex
  change homMk (ordinarySpaceEdge (𝟙 X)) = 𝟙 _
  rw [h, HomotopyCategory.homMk_id]

private abbrev printedEval {A : SSet.{u}} (x : A _⦋0⦌) :=
  evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}

private abbrev originalModelObject {A : SSet.{u}} (x : A _⦋0⦌) : D A :=
  op (printedYonedaObject x)

private abbrev originalValue {A : SSet.{u}} (x : A _⦋0⦌) :=
  (covariantHomLabel (originalModelObject x) (RSop A)).obj (originalModelObject x)

private abbrev originalPresentationMap (A : SSet.{u}) :=
  ((pre (oldPresentation A)).app spaces.{u})

private theorem originalPresentation_eval {A : SSet.{u}} (x : A _⦋0⦌) :
    originalPresentationMap A ≫ printedEval x = modelEval (originalModelObject x) := by
  rw [ParametrizedFatOvercategory.pre_eval, oldPresentation_at_vertex]

private theorem modelEval_representable {D : SmallSimplicialCategory.{u}} (x : D)
    (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex) :
    (modelEval x).app (op ⦋0⦌) (modelRepresentable x hD) =
      spaces.ofKan ((covariantHomLabel x hD).obj x) := by
  rw [eval_functionSpaceVertex]
  exact liftedNerveMap_vertex _ x

private theorem printedEval_representable {A : SSet.{u}} (x : A _⦋0⦌) :
    (printedEval x).app (op ⦋0⦌) (printedYonedaVertex x) = spaces.ofKan (originalValue x) := by
  have h := congrArg (fun k : modelPresheaves (D := D A) ⟶ spaces.{u} ↦
    k.app (op ⦋0⦌) (modelRepresentable (originalModelObject x) (RSop A)))
    (originalPresentation_eval x)
  change (printedEval x).app (op ⦋0⦌) ((originalPresentationMap A).app (op ⦋0⦌)
    (modelRepresentable (originalModelObject x) (RSop A))) = _ at h
  rw [restriction_modelRepresentable x] at h
  exact h.trans (modelEval_representable _ _)

private def originalIdentityHom {A : SSet.{u}} (x : A _⦋0⦌) :
    hobj (spaces.ofKan onePointSpace.{u}) ⟶ hobj ((printedEval x).app (op ⦋0⦌)
      (printedYonedaVertex x)) :=
  ordinarySpaceHom (modelIdentityMap (originalModelObject x) (RSop A)) ≫
    eqToHom (congrArg hobj (printedEval_representable x).symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem collageModelUniversalPoint_eq {D : SmallSimplicialCategory.{u}} (x : D)
    (hD : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex) :
    eqToHom (congrArg hobj (newEvaluation_representable x hD).symm) ≫
      collageModelUniversalPoint x hD =
      ordinarySpaceHom (modelIdentityMap x hD) ≫ eqToHom (congrArg hobj
        ((congrArg ((modelEval x).app (op ⦋0⦌)) (oldRestriction_representable x hD)).trans
          (modelEval_representable x hD)).symm) := by
  let e := component (evalAlong (Z := spaces.{u}) (collageBridgeEdge x)) (extendedRepresentable x hD)
  have he : interval e = ordinarySpaceInterval (modelIdentityMap x hD) := by
    rw [evalAlong_component, interval_collageBridgeEdge, liftedCover_bridge]
  have hOld : (oldEvaluation x).app (op ⦋0⦌) (extendedRepresentable x hD) =
      spaces.ofKan ((covariantHomLabel x hD).obj x) :=
    (congrArg (fun k : collagePresheaves x ⟶ spaces.{u} ↦
      k.app (op ⦋0⦌) (extendedRepresentable x hD)) (oldEval_eq x)).trans
      ((congrArg ((modelEval x).app (op ⦋0⦌)) (oldRestriction_representable x hD)).trans
        (modelEval_representable x hD))
  let f := modelIdentityMap x hD
  have h := homMk_transport_interval e (ordinarySpaceEdge f)
    (newEvaluation_representable x hD) hOld (he.trans (interval_ordinarySpaceEdge f).symm)
  let j := eqToHom (congrArg hobj
    ((congrArg ((modelEval x).app (op ⦋0⦌)) (oldRestriction_representable x hD)).trans
      (modelEval_representable x hD)).symm)
  have hi : (oldEvalIso x).hom.app (hobj (extendedRepresentable x hD)) =
      eqToHom (congrArg hobj hOld) ≫ j := by
    simp only [oldEvalIso, eqToIso.hom, eqToHom_app, j, eqToHom_trans]
  change _ ≫ homMk e ≫ (oldEvalIso x).hom.app (hobj (extendedRepresentable x hD)) =
    ordinarySpaceHom f ≫ j
  rw [hi, ← Category.assoc (homMk e), ← Category.assoc, h]

private theorem transport_evaluation
    {P V : Type v} [Category P] [Category V] (T : P ⥤ V) {a b Q : P} {p₀ : V}
    (j : a ≅ b) (p : p₀ ⟶ T.obj a)
    (h : Function.Bijective (fun f : a ⟶ Q ↦ p ≫ T.map f)) :
    Function.Bijective (fun f : b ⟶ Q ↦ (p ≫ T.map j.hom) ≫ T.map f) := by
  let j' : (b ⟶ Q) ≃ (a ⟶ Q) :=
    ⟨fun f ↦ j.hom ≫ f, fun f ↦ j.inv ≫ f, by intro f; simp, by intro f; simp⟩
  have hb := h.comp j'.bijective
  change Function.Bijective (fun f : b ⟶ Q ↦ p ≫ T.map (j.hom ≫ f)) at hb
  simpa only [Functor.map_comp, Category.assoc] using hb

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
private theorem originalIdentityHom_bijective {A : SSet.{u}} (x : A _⦋0⦌)
    (Q : printedPresheaves A _⦋0⦌) :
    Function.Bijective (fun f : hobj (printedYonedaVertex x) ⟶ hobj Q ↦
      originalIdentityHom x ≫ (ho (printedEval x)).map f) := by
  let s := originalModelObject x
  let a := (oldRestriction s).app (op ⦋0⦌) (extendedRepresentable s (RSop A))
  let J := ho (originalPresentationMap A)
  let E := ho (modelEval s)
  let T := ho (printedEval x)
  let : J.IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences
    ((SSet.categoricalEquivalences_iff_pre (oldPresentation A)).1
      (oldPresentation_isCategoricalEquivalence A) spaces.{u})
  let e : J ⋙ T ≅ E := eqToIso ((ho_comp _ _).symm.trans (congrArg ho (originalPresentation_eval x)))
  let p := eqToHom (congrArg hobj (newEvaluation_representable s (RSop A)).symm) ≫
    collageModelUniversalPoint s (RSop A)
  have hp (q : (modelPresheaves (D := D A)).HomotopyCategory) :
      Function.Bijective (fun f : hobj a ⟶ q ↦ p ≫ E.map f) := by
    induction q using HomotopyCategory.rec with
    | mk q =>
      let i := (eqToIso (congrArg hobj (newEvaluation_representable s (RSop A)))).homCongr
        (Iso.refl (E.obj (hobj q)))
      have h := i.bijective.comp (collageModelUniversalPoint_bijective s (RSop A) q)
      change Function.Bijective (fun f : hobj a ⟶ hobj q ↦
        eqToHom (congrArg hobj (newEvaluation_representable s (RSop A)).symm) ≫
          (collageModelUniversalPoint s (RSop A) ≫ E.map f) ≫ 𝟙 _) at h
      simpa only [Category.comp_id, p, Category.assoc] using h
  have hJ : (originalPresentationMap A).app (op ⦋0⦌) a = printedYonedaVertex x :=
    (congrArg ((originalPresentationMap A).app (op ⦋0⦌)) (oldRestriction_representable s (RSop A))).trans
      (restriction_modelRepresentable x)
  let j : J.obj (hobj a) ≅ hobj (printedYonedaVertex x) := eqToIso (congrArg hobj hJ)
  have h := bijective_evaluation_of_equivalence J E T e (hobj a) _ p hp (hobj Q)
  have he : (p ≫ e.inv.app (hobj a)) ≫ T.map j.hom = originalIdentityHom x := by
    rw [Category.assoc]
    change (eqToHom (congrArg hobj (newEvaluation_representable s (RSop A)).symm) ≫
      collageModelUniversalPoint s (RSop A)) ≫ _ = _
    rw [collageModelUniversalPoint_eq]
    simp only [e, j, eqToIso.inv, eqToIso.hom, eqToHom_app, originalIdentityHom, eqToHom_map,
      Category.assoc, eqToHom_trans]
    rfl
  have hh : Function.Bijective (fun f : J.obj (hobj a) ⟶ hobj Q ↦
      (p ≫ e.inv.app (hobj a)) ≫ T.map f) := by
    simpa only [Category.assoc] using h
  have hb := transport_evaluation T j (p ≫ e.inv.app (hobj a)) hh
  rwa [he] at hb


/-- Precomposition on the original space-valued presheaves. -/
public abbrev printedRestriction {A B' : SSet.{u}} (g : A ⟶ B') :=
  ((pre ((SSet.uliftFunctor.{u+1,u}).map (opFunctor.map g))).app spaces.{u})

/-- The vertex edge in the original change-of-site prism. -/
@[expose] public def printedYonedaChangeOfSiteEdge {A B' : SSet.{u}} (g : A ⟶ B') (x : A _⦋0⦌) :
    Edge (printedYonedaVertex x)
      ((printedRestriction g).app (op ⦋0⦌) (printedYonedaVertex (g.app (op ⦋0⦌) x))) :=
  Edge.ofSimplicialObjectHomotopy (printedYonedaChangeOfSite g).toSimplicialObjectHomotopy (ULift.up x)

private theorem printedRestriction_eval {A B' : SSet.{u}} (g : A ⟶ B') (x : A _⦋0⦌) :
    printedRestriction g ≫ printedEval x = printedEval (g.app (op ⦋0⦌) x) := by
  rw [ParametrizedFatOvercategory.pre_eval]
  rfl

private theorem changeTargetValue_eq {A B' : SSet.{u}} (g : A ⟶ B') (x : A _⦋0⦌) :
    (Hmap g).obj (diagonalObject x) = originalValue (g.app (op ⦋0⦌) x) :=
  congrArg (fun a : realizationSingularCategory B' ↦ (siteHomLabel B').obj (op a, a))
    (originalObject_map g x)

private theorem eId_comp_eqToHom {B : SmallSimplicialCategory.{u}} {a b : B} (e : a = b) :
    eId SSet.{u} a ≫ eqToHom (congrArg (fun z : B ↦ z ⟶[SSet.{u}] z) e) = eId SSet.{u} b := by
  subst b
  rw [eqToHom_refl, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem changeValueMap_identity {A B' : SSet.{u}} (g : A ⟶ B') (x : A _⦋0⦌) :
    modelIdentityMap (originalModelObject x) (RSop A) ≫
        changeValueMap g (diagonalObject x) ≫ eqToHom (changeTargetValue_eq g x) =
      modelIdentityMap (originalModelObject (g.app (op ⦋0⦌) x)) (RSop B') := by
  apply ObjectProperty.hom_ext
  let a := printedYonedaObject x
  let b := printedYonedaObject (g.app (op ⦋0⦌) x)
  have heq := originalObject_map g x
  change eId SSet.{u} a ≫ (rsMap g).map a a ≫
      ((ObjectProperty.ι _).map (eqToHom (changeTargetValue_eq g x))) = eId SSet.{u} b
  rw [← Category.assoc, EnrichedFunctor.map_id, eqToHom_map]
  exact eId_comp_eqToHom heq

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem changeOfSite_preservesIdentity {A B' : SSet.{u}} (g : A ⟶ B') (x : A _⦋0⦌) :
    let R := ho (printedRestriction g)
    let E := ho (printedEval x)
    let T := ho (printedEval (g.app (op ⦋0⦌) x))
    let i : R ⋙ E ≅ T := eqToIso ((ho_comp _ _).symm.trans (congrArg ho (printedRestriction_eval g x)))
    originalIdentityHom x ≫ E.map (homMk (printedYonedaChangeOfSiteEdge g x)) ≫
      i.hom.app (hobj (printedYonedaVertex (g.app (op ⦋0⦌) x))) =
        originalIdentityHom (g.app (op ⦋0⦌) x) := by
  let y := g.app (op ⦋0⦌) x
  let θ := printedYonedaChangeOfSiteEdge g x
  let f := changeValueMap g (diagonalObject x)
  let e := θ.map (printedEval x)
  have he : interval e = interval (ordinarySpaceEdge f) := by
    change SSet.yonedaEquiv.symm ((printedEval x).app (op ⦋1⦌) θ.edge) = _
    have h := congrArg SSet.yonedaEquiv.symm (SSet.yonedaEquiv_comp (interval θ) (printedEval x))
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h
    exact h.symm.trans ((changeOfSite_diagonalInterval g x).trans (interval_ordinarySpaceEdge f).symm)
  have hy : (printedEval x).app (op ⦋0⦌)
      ((printedRestriction g).app (op ⦋0⦌) (printedYonedaVertex y)) =
        (printedEval y).app (op ⦋0⦌) (printedYonedaVertex y) :=
    congrArg (fun k : printedPresheaves B' ⟶ spaces.{u} ↦
      k.app (op ⦋0⦌) (printedYonedaVertex y)) (printedRestriction_eval g x)
  have hv : (printedEval x).app (op ⦋0⦌)
      ((printedRestriction g).app (op ⦋0⦌) (printedYonedaVertex y)) = spaces.ofKan ((Hmap g).obj (diagonalObject x)) :=
    hy.trans ((printedEval_representable y).trans (congrArg spaces.ofKan (changeTargetValue_eq g x).symm))
  have h := homMk_transport_interval e (ordinarySpaceEdge f) (printedEval_representable x) hv he
  dsimp only
  rw [mapHomotopyCategory_map_homMk, eqToIso.hom, eqToHom_app]
  change originalIdentityHom x ≫ homMk e ≫ eqToHom (congrArg hobj hy) = originalIdentityHom y
  have hy' : eqToHom (congrArg hobj hy) =
      eqToHom (congrArg hobj hv) ≫ ordinarySpaceHom (eqToHom (changeTargetValue_eq g x)) ≫
        eqToHom (congrArg hobj (printedEval_representable y).symm) := by
    simp only [ordinarySpaceHom_eqToHom, eqToHom_trans]
  have hc : ordinarySpaceHom (modelIdentityMap (originalModelObject x) (RSop A)) ≫
      ordinarySpaceHom f ≫ ordinarySpaceHom (eqToHom (changeTargetValue_eq g x)) =
        ordinarySpaceHom (modelIdentityMap (originalModelObject y) (RSop B')) := by
    rw [ordinarySpaceHom_comp_assoc, ordinarySpaceHom_comp, Category.assoc, changeValueMap_identity]
  simp only [hy', originalIdentityHom, Category.assoc, reassoc_of% h]
  exact (reassoc_of% hc) _

/-- The homotopy-category action on a Hom with its endpoints specified as vertices. -/
public abbrev homotopyCategoryMapHom {X Y : SSet.{v}} (p : X ⟶ Y) {x y : X _⦋0⦌}
    (f : hobj x ⟶ hobj y) :
    hobj (p.app (op ⦋0⦌) x) ⟶ hobj (p.app (op ⦋0⦌) y) :=
  (ho p).map f

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- On the original presheaf quasicategories, restriction followed by the
specified Yoneda comparison induces a bijection on homotopy-category Homs
into every presheaf on the target site. -/
public theorem printedYonedaChangeOfSite_hom_bijective {A B' : SSet.{u}}
    (g : A ⟶ B') (x : A _⦋0⦌) (Q : printedPresheaves B' _⦋0⦌) :
    Function.Bijective (fun f : hobj (printedYonedaVertex (g.app (op ⦋0⦌) x)) ⟶ hobj Q ↦
      homMk (printedYonedaChangeOfSiteEdge g x) ≫ homotopyCategoryMapHom (printedRestriction g) f) := by
  let y := g.app (op ⦋0⦌) x
  let R := ho (printedRestriction g)
  let E := ho (printedEval x)
  let T := ho (printedEval y)
  let i : R ⋙ E ≅ T := eqToIso ((ho_comp _ _).symm.trans (congrArg ho (printedRestriction_eval g x)))
  let a := hobj (printedYonedaVertex x)
  let b := hobj (printedYonedaVertex y)
  let θ : a ⟶ R.obj b := homMk (printedYonedaChangeOfSiteEdge g x)
  have hC := originalIdentityHom_bijective x ((printedRestriction g).app (op ⦋0⦌) Q)
  have hD := originalIdentityHom_bijective y Q
  have hθ := changeOfSite_preservesIdentity g x
  exact bijective_precompose_restrict R E T i (a := a) (b := b) (Q := hobj Q)
    (originalIdentityHom x) (originalIdentityHom y) θ hθ hC hD

end OriginalEvaluation

end
end HigherToposTheory
