module

public import HigherToposTheory.Chapter3.RelativeNerveUnstraightening
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter1.CoherentRealizationOpposite
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter3.RelativeNerveUnstraightening
import HigherToposTheory.Chapter2.OvercategoryChange
import HigherToposTheory.Chapter2.RelativeUndercategories
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import all LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange
import LeanFormalizations.Quasicategories.KappaRightExactUniverse
import LeanFormalizations.Quasicategories.EnrichedOverNerve
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import all Mathlib.AlgebraicTopology.SimplicialNerve
import all Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import all Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

/-!
# Pointed spaces and strict coherent unstraightening

The space of pointed spaces is the actual undercategory at the
one-point Kan complex. Its right-fibration presentation uses the
opposite enrichment of the Kan complexes, keeping their simplicial
Hom universe distinct from their object universe.

The comparison for a strict Kan diagram uses the Book's coherent
unstraightening applied to the objectwise opposite diagram. The two
opposites on its mixed values cancel before evaluation at the point.
This gives a comparison over the spaces-valued nerve used on
[HTT printed p. 221](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=239).
-/

public section

open CategoryTheory BraidedCategory EnrichedCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private def enrichedOppositeFunctor {A : Type v} {B : Type w} [EnrichedCategory SSet.{u} A]
    [EnrichedCategory SSet.{u} B] (F : EnrichedFunctor SSet.{u} A B) :
    EnrichedFunctor SSet.{u} Aᵒᵖ Bᵒᵖ where
  obj x := op (F.obj x.unop)
  map x y := F.map y.unop x.unop
  map_id x := F.map_id x.unop
  map_comp x y z := by
    change eComp SSet.{u} x y z ≫ F.map z.unop x.unop =
      (F.map y.unop x.unop ⊗ₘ F.map z.unop y.unop) ≫
        eComp SSet.{u} (op (F.obj x.unop)) (op (F.obj y.unop)) (op (F.obj z.unop))
    rw [eComp_op_eq, eComp_op_eq, Category.assoc, F.map_comp]
    exact (braiding_naturality_assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
private def enrichedUnopFunctor {A : Type v} {B : Type w} [EnrichedCategory SSet.{u} A]
    [EnrichedCategory SSet.{u} B] (F : EnrichedFunctor SSet.{u} Aᵒᵖ Bᵒᵖ) :
    EnrichedFunctor SSet.{u} A B where
  obj x := (F.obj (op x)).unop
  map x y := F.map (op y) (op x)
  map_id x := F.map_id (op x)
  map_comp x y z := by
    have h := F.map_comp (op z) (op y) (op x)
    rw [eComp_op_eq, Category.assoc, tensorHom_eComp_op_eq] at h
    exact (cancel_epi (β_ _ _).hom).mp h

private def enrichedOppositeEquiv {A : Type v} {B : Type w} [EnrichedCategory SSet.{u} A]
    [EnrichedCategory SSet.{u} B] :
    EnrichedFunctor SSet.{u} A B ≃ EnrichedFunctor SSet.{u} Aᵒᵖ Bᵒᵖ where
  toFun := enrichedOppositeFunctor
  invFun := enrichedUnopFunctor
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev thick (d : SimplexCategory) := cosimplicialThickening.{u}.obj d

private def nerveOppositeSimplexEquiv (B : Type v) [Category.{u} B] [SimplicialCategory B]
    (d : SimplexCategory) :
    (SimplicialNerve B).op.obj (op d) ≃ (SimplicialNerve Bᵒᵖ).obj (op d) :=
  (Equiv.refl _).trans (enrichedOppositeEquiv.trans
    { toFun := fun x ↦ (NativeCoherentOpposite.revForward d).comp SSet.{u} x
      invFun := fun x ↦ (NativeCoherentOpposite.revBack d).comp SSet.{u} x
      left_inv := by
        intro x
        change ((NativeCoherentOpposite.stdOppositeIso d).inv ≫
          (NativeCoherentOpposite.stdOppositeIso d).hom).comp SSet.{u} x = x
        rw [Iso.inv_hom_id]
        rfl
      right_inv := by
        intro x
        change ((NativeCoherentOpposite.stdOppositeIso d).hom ≫
          (NativeCoherentOpposite.stdOppositeIso d).inv).comp SSet.{u} x = x
        rw [Iso.hom_inv_id]
        rfl })

set_option backward.isDefEq.respectTransparency false in
/-- The opposite of the coherent nerve is the coherent nerve of the
opposite enrichment, including when the object universe is larger. -/
def simplicialNerveOppositeIso (B : Type v) [Category.{u} B] [SimplicialCategory B] :
    (SimplicialNerve B).op ≅ SimplicialNerve Bᵒᵖ :=
  NatIso.ofComponents (fun d ↦ (nerveOppositeSimplexEquiv B d.unop).toIso) (by
    intro d e f
    ext z
    change (nerveOppositeSimplexEquiv B e.unop) ((SimplicialNerve B).op.map f z) =
      (SimplicialNerve Bᵒᵖ).map f (nerveOppositeSimplexEquiv B d.unop z)
    rw [SSet.op_map]
    let g := f.unop
    have h := NativeCoherentOpposite.stdOpposite_natural (SimplexCategory.rev.map g)
    rw [SimplexCategory.rev_map_rev_map] at h
    change (NativeCoherentOpposite.revForward e.unop ≫
        NativeCoherentOpposite.enrichedOp.map (cosimplicialThickening.map (SimplexCategory.rev.map g))).comp SSet.{u}
          (enrichedOppositeFunctor (opObjEquiv z)) =
      (cosimplicialThickening.map g ≫ NativeCoherentOpposite.revForward d.unop).comp SSet.{u}
        (enrichedOppositeFunctor (opObjEquiv z))
    exact congrArg (fun k : thick e.unop ⟶ NativeCoherentOpposite.O (thick d.unop) ↦
      k.comp SSet.{u} (enrichedOppositeFunctor (opObjEquiv z))) h.symm)

/-- The one-point space in the original universe of the Kan complexes. -/
abbrev onePointSpace : KanCat.{u} := KanCat.of ((SimplicialObject.const (Type u)).obj PUnit)

/-- The map from the point selecting the one-point space in the Book's spaces. -/
abbrev onePointSpaceVertex : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} :=
  EnrichedOver.nervePoint.{u, u + 1} onePointSpace

/-- The actual undercategory projection classifies pointed spaces in the
simplicial undercategory model. -/
abbrev pointedSpacesProjection := simplicialUndercategoryProjection (onePointSpaceVertex.{u})

theorem leftFibrations_pointedSpacesProjection :
    leftFibrations (pointedSpacesProjection.{u}) :=
  (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)

namespace RelativeNerve

open SimplicialPresheaf.Correspondence (asSCat old apex inclusion)

variable {C : Type u} [SmallCategory C]

private abbrev normalized (F : C ⥤ SSet.{u}) := ordinaryOppositePresheaf (F ⋙ opFunctor)

private abbrev oldToOppositeKan (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :=
  ordinaryFunctorEnriched (strictKanDiagram F hF).op

private abbrev pointHomIso (X : SSet.{u}) : X ≅ (ihom (𝟙_ SSet.{u})).obj X :=
  MonoidalClosed.unitNatIso.app X

private abbrev mixedPointIso (X : SSet.{u}) : X.op.op ≅ (ihom (𝟙_ SSet.{u})).obj X :=
  opFunctorCompOpFunctorIso.app X ≪≫ pointHomIso X

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

private theorem simplicialTensorHom_apply {A B P Q : SSet.{u}} (g : A ⟶ P) (l : B ⟶ Q)
    (d : SimplexCategoryᵒᵖ) (a : A.obj d) (b : B.obj d) :
    (g ⊗ₘ l).app d ⟨a, b⟩ = (⟨g.app d a, l.app d b⟩ : (P ⊗ Q).obj d) := by
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (CartesianMonoidalCategory.tensorHom_fst g l) d) ⟨a, b⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (CartesianMonoidalCategory.tensorHom_snd g l) d) ⟨a, b⟩

private theorem kanComposition (X Y Z : KanCat.{u}) :
    eComp SSet.{u} X Y Z = eComp SSet.{u} X.obj Y.obj Z.obj := by
  with_unfolding_all rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pointedSpaces_forward_comp (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex)
    (a b : OrdinaryOppositeBase C) :
    (normalized F).action a b ≫ (mixedPointIso (F.obj a.unop)).hom =
      ((oldToOppositeKan F hF).map a b ⊗ₘ (mixedPointIso (F.obj b.unop)).hom) ≫
        eComp SSet.{u} ((oldToOppositeKan F hF).obj a) ((oldToOppositeKan F hF).obj b) (op onePointSpace) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, z⟩
  let k : F.obj b.unop ⟶ F.obj a.unop := F.map f.unop
  have hRaw := ordinaryOppositePresheaf_action_app (F ⋙ opFunctor) (d := d) a.unop b.unop f.unop z
  have hNatural :
      opFunctor.map (opFunctor.map k) ≫ (mixedPointIso (F.obj a.unop)).hom =
        (mixedPointIso (F.obj b.unop)).hom ≫ (ihom (𝟙_ SSet.{u})).map k := by
    simpa only [mixedPointIso, pointHomIso, Iso.trans_hom, Functor.comp_map, NatTrans.comp_app, Iso.app_hom] using
      (opFunctorCompOpFunctorIso ≪≫ MonoidalClosed.unitNatIso).hom.naturality k
  have hOrd := MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft SSet.{u} (𝟙_ SSet.{u}) k
  have hEval := ConcreteCategory.congr_hom (NatTrans.congr_app hOrd d)
    ((mixedPointIso (F.obj b.unop)).hom.app d z)
  rw [eHomWhiskerLeft] at hEval
  change (mixedPointIso (F.obj a.unop)).hom.app d ((normalized F).action a b |>.app d ⟨f, z⟩) = _
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app hNatural d) z
  refine (congrArg ((mixedPointIso (F.obj a.unop)).hom.app d) hRaw).trans (he.trans (hEval.symm.trans ?_))
  have h := tensorHom_eComp_op_eq SSet.{u}
    (x := op onePointSpace) (y := (oldToOppositeKan F hF).obj b) (z := (oldToOppositeKan F hF).obj a)
    ((oldToOppositeKan F hF).map a b) ((mixedPointIso (F.obj b.unop)).hom)
  have hOld : ((oldToOppositeKan F hF).map a b).app d f = (eHomEquiv SSet.{u} k).app d PUnit.unit := rfl
  change (eComp SSet.{u} (𝟙_ SSet.{u}) (F.obj b.unop) (F.obj a.unop)).app d
    ⟨(mixedPointIso (F.obj b.unop)).hom.app d z, (eHomEquiv SSet.{u} k).app d PUnit.unit⟩ = _
  rw [← hOld]
  let A := a ⟶[SSet.{u}] b
  let E := (F.obj b.unop).op.op
  have hb : (β_ A E).hom.app d ⟨f, z⟩ = (⟨z, f⟩ : (E ⊗ A).obj d) := by
    apply Prod.ext
    · exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (CartesianMonoidalCategory.braiding_hom_fst A E) d) ⟨f, z⟩
    · exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (CartesianMonoidalCategory.braiding_hom_snd A E) d) ⟨f, z⟩
  let m := ((mixedPointIso (F.obj b.unop)).hom ⊗ₘ (oldToOppositeKan F hF).map a b) ≫
    eComp SSet.{u} (op onePointSpace : KanCat.{u}ᵒᵖ).unop
      ((oldToOppositeKan F hF).obj b).unop ((oldToOppositeKan F hF).obj a).unop
  have hm := ConcreteCategory.congr_hom (NatTrans.congr_app h d) ⟨f, z⟩
  change _ = m.app d ((β_ A E).hom.app d ⟨f, z⟩) at hm
  rw [hb] at hm
  refine Eq.trans ?_ hm.symm
  simp only [m, NatTrans.comp_app, ConcreteCategory.comp_apply]
  have ht := simplicialTensorHom_apply (mixedPointIso (F.obj b.unop)).hom ((oldToOppositeKan F hF).map a b) d z f
  have hComp :
      eComp SSet.{u} onePointSpace
        ((oldToOppositeKan F hF).obj b).unop ((oldToOppositeKan F hF).obj a).unop =
      eComp SSet.{u} (𝟙_ SSet.{u}) (F.obj b.unop) (F.obj a.unop) :=
    kanComposition onePointSpace ((oldToOppositeKan F hF).obj b).unop ((oldToOppositeKan F hF).obj a).unop
  exact (congrArg ((eComp SSet.{u} (𝟙_ SSet.{u}) (F.obj b.unop) (F.obj a.unop)).app d) ht.symm).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app hComp.symm d) _)

set_option backward.isDefEq.respectTransparency false in
/-- The map from the strict diagram's correspondence to the opposite
category of Kan complexes. The apex is the point and the mixed Homs
are the actual internal Homs from that point. -/
@[expose] def strictKanDiagramPointedCorrespondence (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    EnrichedFunctor SSet.{u} (asSCat (ordinaryOppositePresheaf (F ⋙ opFunctor))) KanCat.{u}ᵒᵖ where
  obj
    | .some a => op ((strictKanDiagram F hF).obj a.unop)
    | .none => op onePointSpace
  map
    | .some a, .some b => (ordinaryFunctorEnriched (strictKanDiagram F hF).op).map a b
    | .some a, .none => (opFunctorCompOpFunctorIso.app (F.obj a.unop)).hom ≫
        (MonoidalClosed.unitNatIso.app (F.obj a.unop)).hom
    | .none, .some a => Subcomplex.isInitialBot.to _
    | .none, .none => eId SSet.{u} (op onePointSpace)
  map_id
    | .some a => (ordinaryFunctorEnriched (strictKanDiagram F hF).op).map_id a
    | .none => Category.id_comp _
  map_comp := by
    intro a b c
    cases a <;> cases b <;> cases c
    case some.some.some a b c => exact (oldToOppositeKan F hF).map_comp a b c
    case some.some.none a b => exact pointedSpaces_forward_comp F hF a b
    case some.none.none a =>
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      rintro ⟨f, ⟨⟩⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (e_comp_id SSet.{u} ((oldToOppositeKan F hF).obj a) (op onePointSpace)) d)
        ((mixedPointIso (F.obj a.unop)).hom.app d f)).symm
    case none.none.none =>
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      rintro ⟨⟨⟩, ⟨⟩⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (e_comp_id SSet.{u} (op onePointSpace) (op onePointSpace)) d)
        ((eId SSet.{u} (op onePointSpace)).app d PUnit.unit)).symm
    all_goals
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g⟩
    all_goals first
      | exact f.property.elim
      | exact g.property.elim

private abbrev largeLift := SSet.uliftFunctor.{u + 1, u}

private abbrev rightSpaces := SimplicialNerve (KanCat.{u}ᵒᵖ)

/-- The one-point space in the nerve of the opposite Kan enrichment. -/
abbrev rightSpacesPoint : (Δ[0] : SSet.{u + 1}) ⟶ SimplicialNerve (KanCat.{u}ᵒᵖ) :=
  EnrichedOver.nervePoint.{u, u + 1} (op onePointSpace : KanCat.{u}ᵒᵖ)

private abbrev correspondencePoint (F : C ⥤ SSet.{u}) :=
  coherentUnstraighteningNervePoint (D := asSCat (normalized F)) (apex (normalized F))

private abbrev pointedNerveMap (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :=
  liftedSimplicialNerveMap (strictKanDiagramPointedCorrespondence F hF)

private abbrev liftedCorrespondencePoint (F : C ⥤ SSet.{u}) :
    (Δ[0] : SSet.{u + 1}) ⟶ largeLift.obj (simplicialNerveFunctor.obj (asSCat (normalized F))) :=
  SSet.const (ULift.up ((coherentNerveVertexEquiv (asSCat (normalized F))).symm (apex (normalized F))))

set_option backward.isDefEq.respectTransparency false in
private theorem pointedNerveMap_point (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    liftedCorrespondencePoint F ≫ pointedNerveMap F hF = rightSpacesPoint := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, EnrichedOver.yonedaEquiv_nervePoint]
  apply (simplicialNerveVertexEquiv KanCat.{u}ᵒᵖ).injective
  change (strictKanDiagramPointedCorrespondence F hF).obj
      (((coherentNerveVertexEquiv _).symm (apex (normalized F))).obj (SimplicialThickening.mk (ULift.up 0))) =
    op onePointSpace
  rw [← coherentNerveVertexEquiv_eval, Equiv.apply_symm_apply]
  rfl

private abbrev liftedPointSliceIso (F : C ⥤ SSet.{u}) :
    largeLift.obj (simplicialOvercategory (correspondencePoint F)) ≅
      simplicialOvercategory (liftedCorrespondencePoint F) :=
  largeLift.mapIso (simplicialOvercategoryIsoShared _) ≪≫
    uliftPointOvercategoryIso.{u, u + 1} _ ≪≫ (simplicialOvercategoryIsoShared _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem liftedPointSliceIso_projection (F : C ⥤ SSet.{u}) :
    (liftedPointSliceIso F).hom ≫ simplicialOvercategoryProjection (liftedCorrespondencePoint F) =
      largeLift.map (simplicialOvercategoryProjection (correspondencePoint F)) := by
  have h := (simplicialOvercategoryIsoShared (liftedCorrespondencePoint F)).inv_comp_eq.2
    (simplicialOvercategoryIsoShared_projection (liftedCorrespondencePoint F)).symm
  rw [liftedPointSliceIso, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc, Category.assoc, h, uliftPointOvercategoryIso_projection,
    ← Functor.map_comp, simplicialOvercategoryIsoShared_projection]

private abbrev normalizedLabel (F : C ⥤ SSet.{u}) :=
  (coherentRealizationAdjunction.homEquiv _ _)
    (ordinaryOppositeAugmentation C ≫ inclusion (normalized F))

private abbrev pointedBase (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :=
  largeLift.map (normalizedLabel F) ≫ pointedNerveMap F hF

private abbrev pointedSliceMap (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :=
  simplicialOvercategoryChange (liftedCorrespondencePoint F)
    (𝟙 _) (pointedNerveMap F hF) ((Category.id_comp _).trans (pointedNerveMap_point F hF))

set_option backward.isDefEq.respectTransparency false in
private def strictPointedRightComparison (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    largeLift.obj (ordinaryOppositeUnstraightening (F ⋙ opFunctor)).left ⟶
      pullback (simplicialOvercategoryProjection rightSpacesPoint) (pointedBase F hF) :=
  pullback.lift (largeLift.map (pullback.fst (simplicialOvercategoryProjection (correspondencePoint F))
      (normalizedLabel F)) ≫ (liftedPointSliceIso F).hom ≫ pointedSliceMap F hF)
    (largeLift.map (ordinaryOppositeUnstraightening (F ⋙ opFunctor)).hom) (by
      rw [Category.assoc, Category.assoc, simplicialOvercategoryChange_projection, ← Category.assoc
        (liftedPointSliceIso F).hom, liftedPointSliceIso_projection, ← Category.assoc,
        ← CategoryTheory.Functor.map_comp, pullback.condition, CategoryTheory.Functor.map_comp, Category.assoc]
      rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryChainSimplex_reverse {B : Type v} [Category.{u} B] [SimplicialCategory B]
    {n : ℕ} (x : ComposableArrows B n) :
    (NativeCoherentOpposite.revForward ⦋n⦌).comp SSet.{u} (enrichedOppositeFunctor (ordinaryChainSimplex x)) =
      ordinaryChainSimplex (reverseNerveChain B x) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun a b ↦ ?_
  by_cases h : a.as.down ≤ b.as.down
  · let ar := (NativeCoherentOpposite.revForward ⦋n⦌).obj a
    let br := (NativeCoherentOpposite.revForward ⦋n⦌).obj b
    have hr : br.unop.as.down ≤ ar.unop.as.down := Fin.rev_le_rev.mpr h
    change ((NativeCoherentOpposite.revForward ⦋n⦌).map a b ≫
      (ordinaryChainSimplex x).map br.unop ar.unop) ≫ 𝟙 _ =
      (ordinaryChainSimplex (reverseNerveChain B x)).map a b
    rw [Category.comp_id, ordinaryChainSimplex_map x _ _ hr,
      ordinaryChainSimplex_map (reverseNerveChain B x) _ _ h]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ eHomEquiv SSet.{u} (x.map (homOfLE hr)))
      (CartesianMonoidalCategory.toUnit_unique _ _))
  · exact (simplicialThickening_isInitial_of_lt a b (lt_of_not_ge h)).hom_ext _ _

private theorem reverseNerveChain_strict (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex)
    {n : ℕ} (x : ComposableArrows C n) :
    reverseNerveChain KanCat.{u} (x ⋙ strictKanDiagram F hF) =
      reverseNerveChain C x ⋙ (strictKanDiagram F hF).op := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pointedBase_app (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex)
    {n : ℕ} (x : ComposableArrows C n) :
    (pointedBase F hF).app (op ⦋n⦌) (ULift.up (opObjEquiv.symm x)) =
      ordinaryChainSimplex (reverseNerveChain C x ⋙ (strictKanDiagram F hF).op) := by
  have h := nerveOpIso_inv_app C x
  simp only [pointedBase, normalizedLabel, oppositeAugmentation_mate, Functor.map_comp, Category.assoc]
  change ((pointedNerveMap F hF).app (op ⦋n⦌)) (ULift.up
      ((simplicialNerveFunctor.map (inclusion (normalized F))).app (op ⦋n⦌)
        (discreteNerveChain ((nerveOpIso C).inv.app (op ⦋n⦌) (opObjEquiv.symm x))))) = _
  rw [h]
  change (discreteNerveChain (reverseNerveChain C x)).comp SSet.{u} (oldToOppositeKan F hF) = _
  exact discreteNerveChain_comp_enriched (strictKanDiagram F hF).op (reverseNerveChain C x)

/-- The base map for the pointed-space comparison is the opposite of the
actual strict diagram in the Book's spaces, with its indexing nerve lifted
to the object universe of the Kan enrichment. -/
def strictKanDiagramPointedBase (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve C).op ⟶ SimplicialNerve (KanCat.{u}ᵒᵖ) :=
  opFunctor.map (strictKanDiagramNerve F hF) ≫ (simplicialNerveOppositeIso KanCat.{u}).hom

set_option backward.isDefEq.respectTransparency false in
private theorem strictKanDiagramPointedBase_eq (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    pointedBase F hF = strictKanDiagramPointedBase F hF := by
  ext d z
  rcases d with ⟨⟨n⟩⟩
  let x : ComposableArrows C n := opObjEquiv z.down
  have h := pointedBase_app F hF x
  change (pointedBase F hF).app (op ⦋n⦌) (ULift.up (opObjEquiv.symm x)) =
    (NativeCoherentOpposite.revForward ⦋n⦌).comp SSet.{u}
      (enrichedOppositeFunctor (ordinaryChainSimplex (x ⋙ strictKanDiagram F hF)))
  exact h.trans ((congrArg ordinaryChainSimplex (reverseNerveChain_strict F hF x).symm).trans
    (ordinaryChainSimplex_reverse (x ⋙ strictKanDiagram F hF)).symm)

/-- The pointed-spaces projection in the right-fibration orientation. -/
abbrev pointedSpacesRightProjection := simplicialOvercategoryProjection rightSpacesPoint.{u}

theorem rightFibrations_pointedSpacesRightProjection : rightFibrations (pointedSpacesRightProjection.{u}) := by
  let (x y : KanCat.{u}ᵒᵖ) : (x ⟶[SSet.{u}] y).KanComplex :=
    inferInstanceAs ((y.unop ⟶[SSet.{u}] x.unop).KanComplex)
  let : (SimplicialNerve (KanCat.{u}ᵒᵖ)).Quasicategory := SimplicialNerve.quasicategory _
  exact (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)

private abbrev oppositePointRestriction :=
  (SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv

private abbrev spacesNerveOppositeIso := simplicialNerveOppositeIso KanCat.{u}

private abbrev oppositePointBeforeBaseChange :=
  oppositePointRestriction.{u} ≫ opFunctor.map onePointSpaceVertex.{u}

set_option backward.isDefEq.respectTransparency false in
private theorem rightSpacesPoint_change :
    oppositePointBeforeBaseChange.{u} ≫ spacesNerveOppositeIso.{u}.hom = rightSpacesPoint := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, EnrichedOver.yonedaEquiv_nervePoint]
  apply (simplicialNerveVertexEquiv KanCat.{u}ᵒᵖ).injective
  rfl

private abbrev pointOvercategoryAmbientIso :=
  ambientOvercategoryIso spacesNerveOppositeIso.{u} oppositePointBeforeBaseChange.{u}
    rightSpacesPoint.{u} rightSpacesPoint_change

set_option backward.isDefEq.respectTransparency false in
/-- The right-facing pointed-spaces overcategory is the opposite of the
actual undercategory at the point in the Book's spaces. -/
def pointedSpacesSliceOppositeIso :
    (simplicialUndercategory onePointSpaceVertex.{u}).op ≅ simplicialOvercategory rightSpacesPoint.{u} := by
  let k := oppositePointRestriction.{u}
  let : IsIso (leftJoinExtensionsRestrict k (opFunctor.map onePointSpaceVertex.{u})) :=
    isIso_leftJoinExtensionsRestrict k _
  exact opFunctor.mapIso (simplicialUndercategoryIsoShared _) ≪≫ joinExtensionsOpIso _ ≪≫
    asIso (leftJoinExtensionsRestrict k _) ≪≫ pointOvercategoryAmbientIso ≪≫ (simplicialOvercategoryIsoShared _).symm

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem pointedSpacesSliceOppositeIso_projection :
    pointedSpacesSliceOppositeIso.{u}.hom ≫ pointedSpacesRightProjection.{u} =
      opFunctor.map pointedSpacesProjection.{u} ≫ (simplicialNerveOppositeIso KanCat.{u}).hom := by
  have h₁ := (simplicialOvercategoryIsoShared rightSpacesPoint.{u}).inv_comp_eq.2
    (simplicialOvercategoryIsoShared_projection rightSpacesPoint.{u}).symm
  have h₂ : pointOvercategoryAmbientIso.{u}.hom ≫ leftJoinExtensionsProjection rightSpacesPoint.{u} =
      leftJoinExtensionsProjection oppositePointBeforeBaseChange.{u} ≫ spacesNerveOppositeIso.{u}.hom := by
    rw [pointOvercategoryAmbientIso, ambientOvercategoryIso_hom _ _ _ rightSpacesPoint_change, Category.assoc,
      leftJoinExtensions_transport_projection, leftJoinExtensionsPostcomp_projection]
    exact rightSpacesPoint_change
  simp only [pointedSpacesSliceOppositeIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom, Category.assoc]
  rw [pointedSpacesRightProjection, h₁, h₂, ← Category.assoc (leftJoinExtensionsRestrict _ _),
    leftJoinExtensionsRestrict_projection, ← Category.assoc (joinExtensionsOpIso _).hom,
    joinExtensionsOpIso_projection, ← Category.assoc, ← Functor.map_comp,
    simplicialUndercategoryIsoShared_projection]

/-- On each mixed Hom, the comparison uses double-opposite cancellation
followed by the inverse of evaluation at the one-point space. -/
theorem strictKanDiagramPointedCorrespondence_mixed (F : C ⥤ SSet.{u})
    (hF : ∀ a, (F.obj a).KanComplex) (a : C) :
    (strictKanDiagramPointedCorrespondence F hF).map
        (old (ordinaryOppositePresheaf (F ⋙ opFunctor)) (op a))
        (apex (ordinaryOppositePresheaf (F ⋙ opFunctor))) =
      (opFunctorCompOpFunctorIso.app (F.obj a)).hom ≫
        (MonoidalClosed.unitNatIso.app (F.obj a)).hom :=
  rfl

/-- The lifted strict coherent unstraightening maps over the actual
classifying diagram to the pullback of the pointed-spaces projection.
The objectwise double opposite restores the original diagram values. -/
def strictKanDiagramPointedComparison (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    (SSet.uliftFunctor.{u + 1, u}).obj (ordinaryOppositeUnstraightening (F ⋙ opFunctor)).left ⟶
      pullback pointedSpacesRightProjection (strictKanDiagramPointedBase F hF) :=
  strictPointedRightComparison F hF ≫ (pullback.congrHom rfl (strictKanDiagramPointedBase_eq F hF)).hom

@[reassoc]
theorem strictKanDiagramPointedComparison_projection (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    strictKanDiagramPointedComparison F hF ≫
      pullback.snd pointedSpacesRightProjection (strictKanDiagramPointedBase F hF) =
      (SSet.uliftFunctor.{u + 1, u}).map (ordinaryOppositeUnstraightening (F ⋙ opFunctor)).hom := by
  rw [strictKanDiagramPointedComparison, Category.assoc, pullback.congrHom_hom,
    pullback.map, pullback.lift_snd, Category.comp_id]
  exact pullback.lift_snd _ _ _

private abbrev strictPointedRightSliceLeg (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :=
  strictKanDiagramPointedComparison F hF ≫
    pullback.fst pointedSpacesRightProjection (strictKanDiagramPointedBase F hF) ≫ pointedSpacesSliceOppositeIso.inv

set_option backward.isDefEq.respectTransparency false in
private theorem strictPointedRightSliceLeg_projection (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    strictPointedRightSliceLeg F hF ≫ opFunctor.map pointedSpacesProjection =
      largeLift.map (ordinaryOppositeUnstraightening (F ⋙ opFunctor)).hom ≫
        opFunctor.map (strictKanDiagramNerve F hF) := by
  apply (cancel_mono spacesNerveOppositeIso.hom).1
  rw [Category.assoc, ← pointedSpacesSliceOppositeIso_projection, strictPointedRightSliceLeg,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    pullback.condition, ← Category.assoc, strictKanDiagramPointedComparison_projection,
    strictKanDiagramPointedBase, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- After taking opposites, the comparison lies over the actual strict
spaces-valued diagram and lands in its pullback of pointed spaces. -/
def strictKanDiagramPointedLeftComparison (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    ((SSet.uliftFunctor.{u + 1, u}).obj (ordinaryOppositeUnstraightening (F ⋙ opFunctor)).left).op ⟶
      pullback pointedSpacesProjection (strictKanDiagramNerve F hF) :=
  pullback.lift
    (opFunctor.map (strictPointedRightSliceLeg F hF) ≫
      (opFunctorCompOpFunctorIso.app (simplicialUndercategory onePointSpaceVertex)).hom)
    (opFunctor.map (largeLift.map (ordinaryOppositeUnstraightening (F ⋙ opFunctor)).hom) ≫
      (opFunctorCompOpFunctorIso.app (largeLift.obj (nerve C))).hom) (by
      have hp : (opFunctorCompOpFunctorIso.app (simplicialUndercategory onePointSpaceVertex)).hom ≫
          pointedSpacesProjection =
        opFunctor.map (opFunctor.map pointedSpacesProjection) ≫ (opFunctorCompOpFunctorIso.app spaces).hom :=
        (opFunctorCompOpFunctorIso.hom.naturality pointedSpacesProjection).symm
      rw [Category.assoc, hp, ← Category.assoc, ← Functor.map_comp, strictPointedRightSliceLeg_projection,
        Functor.map_comp, Category.assoc]
      exact (congrArg (_ ≫ ·) (opFunctorCompOpFunctorIso.hom.naturality
        (strictKanDiagramNerve F hF))).trans (Category.assoc _ _ _).symm)

@[reassoc]
theorem strictKanDiagramPointedLeftComparison_projection (F : C ⥤ SSet.{u})
    (hF : ∀ a, (F.obj a).KanComplex) :
    strictKanDiagramPointedLeftComparison F hF ≫
      pullback.snd pointedSpacesProjection (strictKanDiagramNerve F hF) =
      opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (ordinaryOppositeUnstraightening (F ⋙ opFunctor)).hom) ≫
        (opFunctorCompOpFunctorIso.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C))).hom :=
  pullback.lift_snd _ _ _

end RelativeNerve

end

end HigherToposTheory
