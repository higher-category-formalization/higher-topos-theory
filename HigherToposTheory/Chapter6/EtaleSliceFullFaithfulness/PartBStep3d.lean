module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep3c
import all HigherToposTheory.Chapter7.ToposShape.CanonicalFiberTransport
import all HigherToposTheory.Chapter3.MarkedRelativeNerveUnstraightening

open CategoryTheory BraidedCategory CartesianMonoidalCategory EnrichedCategory Limits
  HomotopicalAlgebra MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.EtaleSliceFunctor
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SliceClassification
open HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open SSet.HomotopyCategory (homMk)
open scoped Classical Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.EtaleSliceFullFaithfulness

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 7c2-1: Strict comparison `valueToEvaluationVertexFiber` = `ambientUniversalFiberComparison` -/

section FiberComparisonIdentity

private theorem pointUnstraighteningSingularIso_transpose
    {X Y : SSet.{u}} (f : X ⟶ RelativeNerve.pointUnderlyingUnstraighteningFunctor.obj Y) :
    (coherentRightMappingAdjunction.homEquiv X Y).symm
        (f ≫ RelativeNerve.pointUnstraighteningSingularIso.hom.app Y) =
      pointBaseStraighteningComparison X ≫
        (markedPointStraighteningUnderlyingIso X).inv ≫
        (RelativeNerve.pointUnderlyingAdjunction.homEquiv X Y).symm f := by
  let adj₁ := RelativeNerve.pointUnderlyingAdjunction.{u}
  let adj₂ := coherentRightMappingAdjunction.{u}
  let e : RelativeNerve.pointUnderlyingStraighteningFunctor.{u} ≅ rightMappingRealization.{u} :=
    RelativeNerve.pointQFunctorIso
  -- `pointUnstraighteningSingularIso = adj₁.rightAdjointUniq (adj₂.ofNatIsoLeft e.symm)`.
  have hUniq : (adj₂.homEquiv X Y).symm (f ≫ RelativeNerve.pointUnstraighteningSingularIso.hom.app Y) =
      e.inv.app X ≫ (adj₁.homEquiv X Y).symm f := by
    have h1 := adj_homEquiv_symm_comp_rightAdjointUniq
      (adj₁ := adj₁) (adj₂ := adj₂.ofNatIsoLeft e.symm) (e := Iso.refl _) f
    change ((adj₂.ofNatIsoLeft e.symm).homEquiv X Y).symm
        (f ≫ RelativeNerve.pointUnstraighteningSingularIso.hom.app Y) =
      (adj₁.homEquiv X Y).symm f at h1
    have h2 : ((adj₂.ofNatIsoLeft e.symm).homEquiv X Y).symm
        (f ≫ RelativeNerve.pointUnstraighteningSingularIso.hom.app Y) =
        e.hom.app X ≫ (adj₂.homEquiv X Y).symm
          (f ≫ RelativeNerve.pointUnstraighteningSingularIso.hom.app Y) := by
      apply ((adj₂.ofNatIsoLeft e.symm).homEquiv X Y).injective
      rw [Equiv.apply_symm_apply, Adjunction.homEquiv_ofNatIsoLeft_apply]
      change _ = (adj₂.homEquiv X Y) (e.inv.app X ≫ e.hom.app X ≫
        (adj₂.homEquiv X Y).symm (f ≫ RelativeNerve.pointUnstraighteningSingularIso.hom.app Y))
      rw [← Category.assoc, e.inv_hom_id_app, Category.id_comp, Equiv.apply_symm_apply]
    rw [h2] at h1
    have h3 := congrArg (e.inv.app X ≫ ·) h1
    rw [← Category.assoc, e.inv_hom_id_app, Category.id_comp] at h3
    exact h3
  rw [hUniq]
  have hQ : e.inv.app X = pointBaseStraighteningComparison X ≫ (markedPointStraighteningUnderlyingIso X).inv := by
    change (pointQIso X).inv = _
    apply (cancel_epi (pointQIso X).hom).1
    rw [Iso.hom_inv_id, ← Category.assoc, pointQIso_hom_comparison, Iso.hom_inv_id]
  rw [hQ, Category.assoc]

private theorem markedPointStraighteningUnderlyingIso_inv (X : SSet.{u}) :
    have hInvSrc : (pointConeIso X).inv.obj
        (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso (pointBaseSource X)) =
        (coherentRelativeConeBase (straighteningToPoint X) straighteningPointIdentity).obj
          straighteningPointObject := by
      rw [← pointConeIso_source X]
      exact congrArg (fun k : coherentRelativeCone (straighteningToPoint X) straighteningPointIdentity ⟶
        coherentRelativeCone (straighteningToPoint X) straighteningPointIdentity ↦ k.obj _)
        (pointConeIso X).hom_inv_id
    have hInvTgt : (pointConeIso X).inv.obj
        (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso (pointBaseTarget X)) =
        coherentRelativeConeApex (straighteningToPoint X) straighteningPointIdentity := by
      rw [← pointConeIso_target X]
      exact congrArg (fun k : coherentRelativeCone (straighteningToPoint X) straighteningPointIdentity ⟶
        coherentRelativeCone (straighteningToPoint X) straighteningPointIdentity ↦ k.obj _)
        (pointConeIso X).hom_inv_id
    (markedPointStraighteningUnderlyingIso X).inv =
      homMap (pointConeIso X).inv hInvSrc hInvTgt := by
  intro hInvSrc hInvTgt
  apply (cancel_epi (markedPointStraighteningUnderlyingIso X).hom).1
  rw [Iso.hom_inv_id]
  refine Eq.symm ?_
  change homMap (pointConeIso X).hom (pointConeIso_source X) (pointConeIso_target X) ≫
    homMap (pointConeIso X).inv hInvSrc hInvTgt = 𝟙 _
  have hC := homMap_comp (F := (pointConeIso X).hom) (G := (pointConeIso X).inv)
    (H := 𝟙 (coherentRelativeCone (straighteningToPoint X) straighteningPointIdentity))
    (pointConeIso X).hom_inv_id (pointConeIso_source X) (pointConeIso_target X) hInvSrc hInvTgt rfl rfl
  rw [hC]
  dsimp only [RightMappingComparison.homMap]
  rw [eqToHom_refl, Category.comp_id]
  rfl

private theorem pointUnderlying_transpose_of_marked {X : SSet.{u}}
    (F : MarkedSimplicialPresheafDiagram (coherentRealization.obj (straighteningBasePoint : SSet.{u})))
    (k : MarkedSSetOver.mk (MarkedSSet.flat.obj X) (straighteningToPoint X) ⟶
      (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj F) :
    let M : MarkedSSet.{u} := F.value straighteningPointObject
    let ePt := (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
      (pointDiagramIsoConst F).hom
    (RelativeNerve.pointUnderlyingAdjunction.homEquiv X M.obj).symm
        (k.left.hom ≫ ePt.left.hom) =
      SimplicialPresheafDiagram.component
        ((((coherentMarkedStraighteningAdjunction straighteningPointIdentity).homEquiv
          (MarkedSSetOver.mk (MarkedSSet.flat.obj X) (straighteningToPoint X)) F).symm k).hom)
        straighteningPointObject := by
  intro M ePt
  let X_m : MarkedSSetOver (straighteningBasePoint : SSet.{u}) :=
    MarkedSSetOver.mk (MarkedSSet.flat.obj X) (straighteningToPoint X)
  have hComp : (RelativeNerve.pointUnderlyingAdjunction.homEquiv X M.obj).symm
      (k.left.hom ≫ ePt.left.hom) =
      SimplicialPresheafDiagram.component
        (((coherentStraighteningAdjunction straighteningPointIdentity).homEquiv
          (Over.mk (straighteningToPoint X)) (RelativeNerve.pointConstUnderlying.obj M.obj)).symm
          (Over.homMk (k.left.hom ≫ ePt.left.hom)
            (stdSimplex.isTerminalObj₀.hom_ext _ _))) straighteningPointObject :=
    (adj_comp_homEquiv_symm_eq RelativeNerve.ssetOverPointAdjunction
      ((coherentStraighteningAdjunction straighteningPointIdentity).comp
        RelativeNerve.pointEvalUnderlyingAdjunction)
      (k.left.hom ≫ ePt.left.hom)).trans
      (adj_comp_homEquiv_symm_eq (coherentStraighteningAdjunction straighteningPointIdentity)
        RelativeNerve.pointEvalUnderlyingAdjunction _)
  rw [hComp]
  have hForget := congrArg (fun τ ↦ SimplicialPresheafDiagram.component τ straighteningPointObject)
    (coherentMarkedStraighteningAdjunction_homEquiv_symm_hom straighteningPointIdentity
      X_m (markedPointConstantDiagram M) (k ≫ ePt))
  have hOverEq : (Over.homMk (k.left.hom ≫ ePt.left.hom)
      (stdSimplex.isTerminalObj₀.hom_ext _ _) :
        Over.mk (straighteningToPoint X) ⟶ (coherentUnstraighteningFunctor straighteningPointIdentity).obj
          (markedPointConstantDiagram M).diagram) =
      (MarkedSSet.forgetOver straighteningBasePoint).map (k ≫ ePt) :=
    Over.OverMorphism.ext rfl
  rw [hOverEq]
  change SimplicialPresheafDiagram.component
    (((coherentStraighteningAdjunction straighteningPointIdentity).homEquiv
      ((MarkedSSet.forgetOver straighteningBasePoint).obj X_m)
      (markedPointConstantDiagram M).diagram).symm
      ((MarkedSSet.forgetOver straighteningBasePoint).map (k ≫ ePt)))
    straighteningPointObject = _
  have hNat := (coherentMarkedStraighteningAdjunction straighteningPointIdentity).homEquiv_naturality_right_symm
    k (pointDiagramIsoConst F).hom
  have hNatC := congrArg (fun τ ↦ SimplicialPresheafDiagram.component τ.hom straighteningPointObject) hNat
  refine hForget.symm.trans (hNatC.trans ?_)
  change SimplicialPresheafDiagram.component
    ((((coherentMarkedStraighteningAdjunction straighteningPointIdentity).homEquiv X_m F).symm k).hom ≫
      (pointDiagramIsoConst F).hom.hom) straighteningPointObject = _
  rw [SimplicialPresheafDiagram.component_comp]
  have hPtId : SimplicialPresheafDiagram.component (pointDiagramIsoConst F).hom.hom
      straighteningPointObject = 𝟙 (F.diagram.presheaf.value straighteningPointObject) := by
    refine (pointEvaluationAssemble_component (𝟙 (F.value straighteningPointObject))
      straighteningPointObject).trans ?_
    simp [pointEvaluationMap]; rfl
  rw [hPtId, Category.comp_id]

private theorem pointFiberBase_inl {S X : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (b : (Δ[0] : SSet.{u}) ⟶ S) :
    let lbl := coherentRealization.map b ≫ φ
    pushout.inl (coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u})))
        (coherentRealization.map (straighteningToPoint X) ≫ straighteningPointIdentity) ≫
      coneTargetMap straighteningPointIdentity lbl (straighteningToPoint X) ≫
      (isoFromLeg (congrArg (coherentRealization.map (straighteningToPoint X) ≫ ·)
        (Category.id_comp lbl))).hom ≫
      (coherentRelativeConeSourceChange b φ (straighteningToPoint X)).inv =
    pushout.inl (coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u})))
      (coherentRealization.map (straighteningToPoint X ≫ b) ≫ φ) := by
  intro lbl
  rw [← Category.assoc, coneTargetMap_free, ← Category.assoc, isoFromLeg_inl,
    coherentRelativeConeSourceChange_inv_inl]

private theorem pointFiberBase_inr {S X : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (b : (Δ[0] : SSet.{u}) ⟶ S) :
    let lbl := coherentRealization.map b ≫ φ
    coherentRelativeConeBase (straighteningToPoint X) straighteningPointIdentity ≫
      coneTargetMap straighteningPointIdentity lbl (straighteningToPoint X) ≫
      (isoFromLeg (congrArg (coherentRealization.map (straighteningToPoint X) ≫ ·)
        (Category.id_comp lbl))).hom ≫
      (coherentRelativeConeSourceChange b φ (straighteningToPoint X)).inv =
    lbl ≫ coherentRelativeConeBase (straighteningToPoint X ≫ b) φ := by
  intro lbl
  rw [← Category.assoc, coneTargetMap_base, Category.assoc,
    ← Category.assoc (coherentRelativeConeBase _ _), isoFromLeg_inr,
    coherentRelativeConeSourceChange_inv_base]

private theorem pointFiberCone_eq
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (G : MarkedSimplicialPresheafDiagram B) (v : S _⦋0⦌) :
    let b : (Δ[0] : SSet.{u}) ⟶ S := SSet.const v
    let lbl : coherentRealization.obj (straighteningBasePoint : SSet.{u}) ⟶ B :=
      coherentRealization.map b ≫ φ
    let X : SSet.{u} := coherentUnstraighteningFunctorFiber φ G.diagram v
    let a₀ : B := coherentUnstraighteningLabel φ v
    let P := G.diagram.presheaf
    let C_corr := SimplicialPresheaf.Correspondence.asSCat P
    let inc := SimplicialPresheaf.Correspondence.inclusion P
    let apex := SimplicialPresheaf.Correspondence.apex P
    let mTot : Over.mk (straighteningToPoint X ≫ b) ⟶ (coherentUnstraighteningFunctor φ).obj G.diagram :=
      Over.homMk (pullback.fst ((coherentUnstraighteningFunctor φ).obj G.diagram).hom b)
        (pullback.condition.trans (congrArg (· ≫ b) (stdSimplex.isTerminalObj₀.hom_ext _ _)))
    let F_tot := coherentUnstraighteningHomEquiv (straighteningToPoint X ≫ b) φ inc apex mTot
    let mRM := (coherentUnstraighteningFiberRightMappingIso (φ ≫ inc) apex v).hom
    let gR_cone : coherentRealization.obj (rightMappingCone X) ⟶ C_corr :=
      (coherentRealizationAdjunction.homEquiv (rightMappingCone X) C_corr).symm
        (rightMappingSpaceConeEquiv X
          ((coherentNerveVertexEquiv C_corr).symm (inc.obj a₀))
          ((coherentNerveVertexEquiv C_corr).symm apex)
          (mRM ≫ (rightMappingSpaceIso _ _).hom)).val
    let F_base : coherentRelativeCone (straighteningToPoint X) straighteningPointIdentity ⟶
        coherentRelativeCone (straighteningToPoint X ≫ b) φ :=
      coneTargetMap straighteningPointIdentity lbl (straighteningToPoint X) ≫
        (isoFromLeg (congrArg (coherentRealization.map (straighteningToPoint X) ≫ ·)
          (Category.id_comp lbl))).hom ≫
        (coherentRelativeConeSourceChange b φ (straighteningToPoint X)).inv
    (pointConeIso X).inv ≫ F_base ≫ F_tot.val = gR_cone := by
  intro b lbl X a₀ P C_corr inc apex mTot F_tot mRM gR_cone F_base
  apply (cancel_epi (pointConeIso X).hom).1
  rw [Iso.hom_inv_id_assoc]
  apply pushout.hom_ext
  · rw [← Category.assoc, pointFiberBase_inl φ b, coherentUnstraighteningHomEquiv_coneLeg]
    have hR1 : pushout.inl (coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u})))
        (coherentRealization.map (straighteningToPoint X) ≫ straighteningPointIdentity) ≫
        (pointConeIso X).hom =
        coherentRealization.map (pushout.inl (simplicialJoinInl X straighteningBasePoint)
          (straighteningToPoint X)) := pointConeIso_leg X
    rw [← Category.assoc, hR1]
    apply (coherentRealizationAdjunction.homEquiv _ C_corr).injective
    rw [Equiv.apply_symm_apply, coherentRealizationAdjunction.homEquiv_naturality_left]
    change _ = pushout.inl (simplicialJoinInl X straighteningBasePoint) (straighteningToPoint X) ≫
      (coherentRealizationAdjunction.homEquiv (rightMappingCone X) C_corr) gR_cone
    dsimp only [gR_cone]
    rw [Equiv.apply_symm_apply]
    have hRM := (rightMappingConeDescEquiv_inl X
      ((coherentNerveVertexEquiv C_corr).symm (inc.obj a₀))
      ((coherentNerveVertexEquiv C_corr).symm apex) _).trans
      (rightMappingSpaceIso_probe
        ((coherentNerveVertexEquiv C_corr).symm (inc.obj a₀))
        ((coherentNerveVertexEquiv C_corr).symm apex) mRM)
    have hFst := coherentUnstraighteningFiber_restriction (φ ≫ inc) apex v
    exact (congrArg (fun k ↦ (simplicialOvercategoryHomEquiv _ X k).val) hFst.symm).trans hRM.symm
  · rw [← Category.assoc, pointFiberBase_inr φ b, Category.assoc, F_tot.property.1]
    have hR2 : coherentRelativeConeBase (straighteningToPoint X) straighteningPointIdentity ≫
        (pointConeIso X).hom = coherentRealization.map (rightMappingConeSource X) :=
      pointConeIso_base X
    rw [← Category.assoc, hR2]
    apply (coherentRealizationAdjunction.homEquiv _ C_corr).injective
    rw [coherentRealizationAdjunction.homEquiv_naturality_left]
    dsimp only [gR_cone]
    rw [Equiv.apply_symm_apply]
    have hSrc := (rightMappingSpaceConeEquiv X
      ((coherentNerveVertexEquiv C_corr).symm (inc.obj a₀))
      ((coherentNerveVertexEquiv C_corr).symm apex)
      (mRM ≫ (rightMappingSpaceIso _ _).hom)).property.1
    rw [hSrc]
    have hTr := coherentRealizationAdjunction.homEquiv_naturality_left b (φ ≫ inc)
    change (coherentRealizationAdjunction.homEquiv _ C_corr) (coherentRealization.map b ≫ φ ≫ inc) = _
    exact hTr.trans (coherentTranspose_point (φ ≫ inc) v)

private theorem pointFiber_homMap_chain
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (G : MarkedSimplicialPresheafDiagram B) (v : S _⦋0⦌)
    (hObj : (coherentRealization.map (SSet.const v) ≫ φ).obj straighteningPointObject =
      coherentUnstraighteningLabel φ v) :
    let b : (Δ[0] : SSet.{u}) ⟶ S := SSet.const v
    let lbl : coherentRealization.obj (straighteningBasePoint : SSet.{u}) ⟶ B :=
      coherentRealization.map b ≫ φ
    let X : SSet.{u} := coherentUnstraighteningFunctorFiber φ G.diagram v
    let a₀ : B := coherentUnstraighteningLabel φ v
    let P := G.diagram.presheaf
    let C_corr := SimplicialPresheaf.Correspondence.asSCat P
    let inc := SimplicialPresheaf.Correspondence.inclusion P
    let apex := SimplicialPresheaf.Correspondence.apex P
    let mTot : Over.mk (straighteningToPoint X ≫ b) ⟶ (coherentUnstraighteningFunctor φ).obj G.diagram :=
      Over.homMk (pullback.fst ((coherentUnstraighteningFunctor φ).obj G.diagram).hom b)
        (pullback.condition.trans (congrArg (· ≫ b) (stdSimplex.isTerminalObj₀.hom_ext _ _)))
    let F_tot := coherentUnstraighteningHomEquiv (straighteningToPoint X ≫ b) φ inc apex mTot
    let mRM := (coherentUnstraighteningFiberRightMappingIso (φ ≫ inc) apex v).hom
    let gR_cone : coherentRealization.obj (rightMappingCone X) ⟶ C_corr :=
      (coherentRealizationAdjunction.homEquiv (rightMappingCone X) C_corr).symm
        (rightMappingSpaceConeEquiv X
          ((coherentNerveVertexEquiv C_corr).symm (inc.obj a₀))
          ((coherentNerveVertexEquiv C_corr).symm apex)
          (mRM ≫ (rightMappingSpaceIso _ _).hom)).val
    let F_base : coherentRelativeCone (straighteningToPoint X) straighteningPointIdentity ⟶
        coherentRelativeCone (straighteningToPoint X ≫ b) φ :=
      coneTargetMap straighteningPointIdentity lbl (straighteningToPoint X) ≫
        (isoFromLeg (congrArg (coherentRealization.map (straighteningToPoint X) ≫ ·)
          (Category.id_comp lbl))).hom ≫
        (coherentRelativeConeSourceChange b φ (straighteningToPoint X)).inv
    ∀ (hB1 : F_base.obj ((coherentRelativeConeBase (straighteningToPoint X) straighteningPointIdentity).obj straighteningPointObject) =
          (coherentRelativeConeBase (straighteningToPoint X ≫ b) φ).obj (lbl.obj straighteningPointObject))
      (hB2 : F_base.obj (coherentRelativeConeApex (straighteningToPoint X) straighteningPointIdentity) =
          coherentRelativeConeApex (straighteningToPoint X ≫ b) φ)
      (hT1 : F_tot.val.obj ((coherentRelativeConeBase (straighteningToPoint X ≫ b) φ).obj (lbl.obj straighteningPointObject)) =
          inc.obj (lbl.obj straighteningPointObject))
      (hT2 : F_tot.val.obj (coherentRelativeConeApex (straighteningToPoint X ≫ b) φ) = apex)
      (hR1 : gR_cone.obj (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso (pointBaseSource X)) =
          inc.obj a₀)
      (hR2 : gR_cone.obj (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso (pointBaseTarget X)) =
          apex),
      ((markedPointStraighteningUnderlyingIso X).inv ≫
        homMap F_base hB1 hB2 ≫ homMap F_tot.val hT1 hT2) ≫
        eqToHom (congrArg (fun a ↦ G.diagram.presheaf.value a) hObj) =
      homMap gR_cone hR1 hR2 := by
  intro b lbl X a₀ P C_corr inc apex mTot F_tot mRM gR_cone F_base hB1 hB2 hT1 hT2 hR1 hR2
  have hInv1 : (pointConeIso X).inv.obj
      (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso (pointBaseSource X)) =
      (coherentRelativeConeBase (straighteningToPoint X) straighteningPointIdentity).obj
        straighteningPointObject := by
    rw [← pointConeIso_source X]
    exact congrArg (fun k : coherentRelativeCone (straighteningToPoint X) straighteningPointIdentity ⟶
      coherentRelativeCone (straighteningToPoint X) straighteningPointIdentity ↦ k.obj _)
      (pointConeIso X).hom_inv_id
  have hInv2 : (pointConeIso X).inv.obj
      (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso (pointBaseTarget X)) =
      coherentRelativeConeApex (straighteningToPoint X) straighteningPointIdentity := by
    rw [← pointConeIso_target X]
    exact congrArg (fun k : coherentRelativeCone (straighteningToPoint X) straighteningPointIdentity ⟶
      coherentRelativeCone (straighteningToPoint X) straighteningPointIdentity ↦ k.obj _)
      (pointConeIso X).hom_inv_id
  have hC1a : ((pointConeIso X).inv ≫ F_base).obj
      (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso (pointBaseSource X)) =
      (coherentRelativeConeBase (straighteningToPoint X ≫ b) φ).obj (lbl.obj straighteningPointObject) := by
    change F_base.obj ((pointConeIso X).inv.obj _) = _; rw [hInv1, hB1]
  have hC1b : ((pointConeIso X).inv ≫ F_base).obj
      (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso (pointBaseTarget X)) =
      coherentRelativeConeApex (straighteningToPoint X ≫ b) φ := by
    change F_base.obj ((pointConeIso X).inv.obj _) = _; rw [hInv2, hB2]
  have hC2a : ((pointConeIso X).inv ≫ F_base ≫ F_tot.val).obj
      (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso (pointBaseSource X)) =
      inc.obj (lbl.obj straighteningPointObject) := by
    change F_tot.val.obj (F_base.obj ((pointConeIso X).inv.obj _)) = _; rw [hInv1, hB1, hT1]
  have hC2b : ((pointConeIso X).inv ≫ F_base ≫ F_tot.val).obj
      (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso (pointBaseTarget X)) =
      apex := by
    change F_tot.val.obj (F_base.obj ((pointConeIso X).inv.obj _)) = _; rw [hInv2, hB2, hT2]
  rw [markedPointStraighteningUnderlyingIso_inv X]
  have hComp1 := homMap_comp (F := (pointConeIso X).inv) (G := F_base) (H := (pointConeIso X).inv ≫ F_base)
    rfl hInv1 hInv2 hB1 hB2 hC1a hC1b
  have hComp2 := homMap_comp (F := (pointConeIso X).inv ≫ F_base) (G := F_tot.val)
    (H := (pointConeIso X).inv ≫ F_base ≫ F_tot.val)
    (show ((pointConeIso X).inv ≫ F_base) ≫ F_tot.val = (pointConeIso X).inv ≫ F_base ≫ F_tot.val from
      Category.assoc _ _ _) hC1a hC1b hT1 hT2 hC2a hC2b
  simp only [Category.assoc]
  rw [← Category.assoc (homMap (pointConeIso X).inv hInv1 hInv2), hComp1,
    ← Category.assoc (homMap ((pointConeIso X).inv ≫ F_base) hC1a hC1b), hComp2]
  have hgEq : (pointConeIso X).inv ≫ F_base ≫ F_tot.val = gR_cone := pointFiberCone_eq φ G v
  have hEqHom : ∀ {G₁ G₂ : coherentRealization.obj (rightMappingCone X) ⟶ C_corr}
      (h : G₁ = G₂) {a b : coherentRealization.obj (rightMappingCone X)}
      {x₁ x₂ y₁ y₂ : C_corr} (hx₁ : G₁.obj a = x₁) (hy₁ : G₁.obj b = y₁)
      (hx₂ : G₂.obj a = x₂) (hy₂ : G₂.obj b = y₂) (hx : x₁ = x₂) (hy : y₁ = y₂),
      homMap G₁ hx₁ hy₁ ≫ eqToHom (by rw [hx, hy]) = homMap G₂ hx₂ hy₂ := by
    rintro _ _ rfl _ _ _ _ _ _ _ _ _ _ rfl rfl
    simp
  exact hEqHom hgEq hC2a hC2b hR1 hR2 (congrArg inc.obj hObj) rfl

private theorem pointFiber_RHS_transpose
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (G : MarkedSimplicialPresheafDiagram B) (v : S _⦋0⦌) :
    let X : SSet.{u} := coherentUnstraighteningFunctorFiber φ G.diagram v
    let a₀ : B := coherentUnstraighteningLabel φ v
    let P := G.diagram.presheaf
    let C_corr := SimplicialPresheaf.Correspondence.asSCat P
    let inc := SimplicialPresheaf.Correspondence.inclusion P
    let apex := SimplicialPresheaf.Correspondence.apex P
    let mRM := (coherentUnstraighteningFiberRightMappingIso (φ ≫ inc) apex v).hom
    let gR_cone : coherentRealization.obj (rightMappingCone X) ⟶ C_corr :=
      (coherentRealizationAdjunction.homEquiv (rightMappingCone X) C_corr).symm
        (rightMappingSpaceConeEquiv X
          ((coherentNerveVertexEquiv C_corr).symm (inc.obj a₀))
          ((coherentNerveVertexEquiv C_corr).symm apex)
          (mRM ≫ (rightMappingSpaceIso _ _).hom)).val
    ∃ (hR1 : gR_cone.obj (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso (pointBaseSource X)) = inc.obj a₀)
      (hR2 : gR_cone.obj (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso (pointBaseTarget X)) = apex),
      (coherentRightMappingAdjunction.homEquiv X (P.value a₀)).symm
          (coherentUnstraighteningFunctorFiberIso φ G.diagram v).hom =
        pointBaseStraighteningComparison X ≫ homMap gR_cone hR1 hR2 := by
  intro X a₀ P C_corr inc apex mRM gR_cone
  refine ⟨?_, ?_, ?_⟩
  · have hSrc := (rightMappingSpaceConeEquiv X
      ((coherentNerveVertexEquiv C_corr).symm (inc.obj a₀))
      ((coherentNerveVertexEquiv C_corr).symm apex)
      (mRM ≫ (rightMappingSpaceIso _ _).hom)).property.1
    have hV := rightMappingAdjoint_vertex coherentRealizationObjectsIso coherentRealizationAdjunction
      (rightMappingSpaceConeEquiv X _ _ (mRM ≫ (rightMappingSpaceIso _ _).hom)).val
      (a := pointBaseSource X)
      (x := (coherentNerveVertexEquiv C_corr).symm (inc.obj a₀))
      ((SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv hSrc).trans (SSet.yonedaEquiv_const _)))
    exact hV.trans ((coherentNerveVertexEquiv_apply _).symm.trans (Equiv.apply_symm_apply _ _))
  · have hTgt := (rightMappingSpaceConeEquiv X
      ((coherentNerveVertexEquiv C_corr).symm (inc.obj a₀))
      ((coherentNerveVertexEquiv C_corr).symm apex)
      (mRM ≫ (rightMappingSpaceIso _ _).hom)).property.2
    have hV := rightMappingAdjoint_vertex coherentRealizationObjectsIso coherentRealizationAdjunction
      (rightMappingSpaceConeEquiv X _ _ (mRM ≫ (rightMappingSpaceIso _ _).hom)).val
      (a := pointBaseTarget X)
      (x := (coherentNerveVertexEquiv C_corr).symm apex)
      ((SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv hTgt).trans (SSet.yonedaEquiv_const _)))
    exact hV.trans ((coherentNerveVertexEquiv_apply _).symm.trans (Equiv.apply_symm_apply _ _))
  · exact pointBaseStrictProbeAdjunct X (inc.obj a₀) apex mRM gR_cone rfl _ _

/-- On the strict fiber of any coherent marked unstraightening over a vertex `v : S _⦋0⦌`,
the pullback-and-point-singular isomorphism equals `coherentUnstraighteningFunctorFiberIso`
strictly on the nose! -/
private theorem pointFiberIso_eq_unstraighteningFiberIso
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (G : MarkedSimplicialPresheafDiagram B) (v : S _⦋0⦌) :
    let b : (Δ[0] : SSet.{u}) ⟶ S := SSet.const v
    let lbl : coherentRealization.obj (straighteningBasePoint : SSet.{u}) ⟶ B :=
      coherentRealization.map b ≫ φ
    have hObj : lbl.obj straighteningPointObject = coherentUnstraighteningLabel φ v := by
      change φ.obj ((coherentRealization.map b).obj straighteningPointObject) =
        φ.obj (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso v)
      congr 1
      have h0 : straighteningPointObject =
          RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso
            (stdSimplex.obj₀Equiv.symm 0) := (pointObject_unique _).symm
      rw [h0, RightMappingComparison.vertex_map]
      congr 1
      exact SSet.yonedaEquiv_const v
    let eForget := forgetMarkedPullbackIso b ((coherentMarkedUnstraighteningFunctor φ).obj G)
    let ePb := (coherentMarkedUnstraighteningPullbackIso b lbl straighteningPointIdentity φ
      (Category.id_comp lbl).symm).app G
    let ePt := (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).mapIso
      (pointDiagramIsoConst ((MarkedSimplicialPresheafDiagram.restrict lbl).obj G))
    eForget.inv.left ≫ ePb.hom.left.hom ≫ ePt.hom.left.hom ≫
      RelativeNerve.pointUnstraighteningSingularIso.hom.app (G.value (lbl.obj straighteningPointObject)).obj ≫
      (LeanFormalizations.Quasicategories.rightMappingSingular coherentRealizationObjectsIso).map
        (eqToHom (congrArg (fun a ↦ G.diagram.presheaf.value a) hObj)) =
      (coherentUnstraighteningFunctorFiberIso φ G.diagram v).hom := by
  intro b lbl hObj eForget ePb ePt
  let X : SSet.{u} := coherentUnstraighteningFunctorFiber φ G.diagram v
  let M : MarkedSSet.{u} := G.value (lbl.obj straighteningPointObject)
  let a₀ : B := coherentUnstraighteningLabel φ v
  let P := G.diagram.presheaf
  let C_corr := SimplicialPresheaf.Correspondence.asSCat P
  let inc := SimplicialPresheaf.Correspondence.inclusion P
  let apex := SimplicialPresheaf.Correspondence.apex P
  apply (coherentRightMappingAdjunction.homEquiv X (P.value a₀)).symm.injective
  rw [← Category.assoc eForget.inv.left, ← Category.assoc (eForget.inv.left ≫ _),
    ← Category.assoc ((eForget.inv.left ≫ _) ≫ _),
    coherentRightMappingAdjunction.homEquiv_naturality_right_symm,
    pointUnstraighteningSingularIso_transpose]
  let X_m : MarkedSSetOver (straighteningBasePoint : SSet.{u}) :=
    MarkedSSetOver.mk (MarkedSSet.flat.obj X) (straighteningToPoint X)
  let f_m : X_m ⟶ (Over.pullback (MarkedSSet.sharp.map b)).obj ((coherentMarkedUnstraighteningFunctor φ).obj G) :=
    Over.homMk ⟨eForget.inv.left, fun {e} ⟨x, hx⟩ ↦ by
      subst hx; rw [SSet.const_comp]; exact MarkedSSet.const_mem _ _⟩
      (MarkedSSet.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hFlat := pointUnderlying_transpose_of_marked
    ((MarkedSimplicialPresheafDiagram.restrict lbl).obj G)
    (f_m ≫ (coherentMarkedUnstraighteningPullbackIso b lbl straighteningPointIdentity φ
      (Category.id_comp lbl).symm).hom.app G)
  have hPbComp := coherentMarkedUnstraighteningPullbackIso_hom_component b lbl straighteningPointIdentity φ
    (Category.id_comp lbl).symm f_m straighteningPointObject
  have hStep1 : (RelativeNerve.pointUnderlyingAdjunction.homEquiv X M.obj).symm
      ((eForget.inv.left ≫ ePb.hom.left.hom) ≫ ePt.hom.left.hom) =
      homMap (coneTargetMap straighteningPointIdentity lbl (Over.hom X_m).hom ≫
        (isoFromLeg _).hom ≫ (coherentRelativeConeSourceChange b φ (Over.hom X_m).hom).inv) _ _ ≫
      SimplicialPresheafDiagram.component
        ((((coherentMarkedStraighteningAdjunction φ).homEquiv ((Over.map (MarkedSSet.sharp.map b)).obj X_m) G).symm
          (((Over.mapPullbackAdj (MarkedSSet.sharp.map b)).homEquiv X_m
            ((coherentMarkedUnstraighteningFunctor φ).obj G)).symm f_m)).hom)
        (lbl.obj straighteningPointObject) := hFlat.trans hPbComp
  rw [hStep1]
  let mTot : Over.mk (straighteningToPoint X ≫ b) ⟶ (coherentUnstraighteningFunctor φ).obj G.diagram :=
    Over.homMk (pullback.fst ((coherentUnstraighteningFunctor φ).obj G.diagram).hom b)
      (pullback.condition.trans (congrArg (· ≫ b) (stdSimplex.isTerminalObj₀.hom_ext _ _)))
  have hmTotEq : (MarkedSSet.forgetOver S).map
      (((Over.mapPullbackAdj (MarkedSSet.sharp.map b)).homEquiv X_m
        ((coherentMarkedUnstraighteningFunctor φ).obj G)).symm f_m) = mTot := by
    apply Over.OverMorphism.ext
    have hF := ((IsPullback.of_hasPullback ((coherentMarkedUnstraighteningFunctor φ).obj G).hom
      (MarkedSSet.sharp.map b)).map MarkedSSet.forget).isoPullback_hom_fst
    exact (congrArg ((((IsPullback.of_hasPullback ((coherentMarkedUnstraighteningFunctor φ).obj G).hom
      (MarkedSSet.sharp.map b)).map MarkedSSet.forget).isoPullback).inv ≫ ·) hF.symm).trans
      (Iso.inv_hom_id_assoc _ _)
  have hUnm := congrArg (fun τ ↦ SimplicialPresheafDiagram.component τ (lbl.obj straighteningPointObject))
    (coherentMarkedStraighteningAdjunction_homEquiv_symm_hom φ
      ((Over.map (MarkedSSet.sharp.map b)).obj X_m) G
      (((Over.mapPullbackAdj (MarkedSSet.sharp.map b)).homEquiv X_m
        ((coherentMarkedUnstraighteningFunctor φ).obj G)).symm f_m))
  rw [hmTotEq] at hUnm
  rw [hUnm, coherentStraighteningAdjunction_homEquiv_symm]
  have hStComp := coherentStraighteningHomEquiv_mk_component φ (straighteningToPoint X ≫ b)
    G.diagram mTot (lbl.obj straighteningPointObject)
  obtain ⟨hR1, hR2, hRHS⟩ := pointFiber_RHS_transpose φ G v
  rw [hRHS, Category.assoc]
  congr 1
  refine Eq.trans (congrArg (· ≫ eqToHom (congrArg (fun a ↦ G.diagram.presheaf.value a) hObj))
    (congrArg ((markedPointStraighteningUnderlyingIso X).inv ≫ ·)
      (congrArg (homMap _ _ _ ≫ ·) hStComp))) ?_
  exact pointFiber_homMap_chain φ G v hObj _ _ _ _ hR1 hR2

set_option maxHeartbeats 600000 in
private theorem cartesianClassifierPullbackIso_eq {S : SSet.{u + 2}}
    (p : S ⟶ (largeCatInfinity.{u}).op) :
    let pAmb : S ⟶ ambientOppositeCatInfinity.{u + 1} := p ≫ catInfinity.oppositeIso.{u + 1}.hom
    let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
    have hb : coherentRealization.map pAmb ≫ ψ = ambientClassifierLabel p ≫ 𝟙 _ :=
      (coherentRealizationAdjunction.homEquiv_counit _ _ pAmb).symm.trans (Category.comp_id _).symm
    (cartesianClassifierPullbackIso p).hom =
      (coherentMarkedUnstraighteningPullbackIso pAmb (𝟙 _) (ambientClassifierLabel p) ψ hb).hom.app
        ambientMarkedEvaluation.{u + 1} ≫
      (coherentMarkedUnstraighteningFunctor (ambientClassifierLabel p)).map
        (restrictIdIso ambientMarkedEvaluation.{u + 1}).hom := by
  intro pAmb ψ hb
  let φ := ambientClassifierLabel p
  let G := ambientMarkedEvaluation.{u + 1}
  let X := cartesianClassifierPullback p
  have hb₀ : coherentRealization.map pAmb ≫ ψ = φ :=
    (coherentRealizationAdjunction.homEquiv_counit _ _ pAmb).symm
  apply ((coherentMarkedStraighteningAdjunction φ).homEquiv X G).symm.injective
  rw [Adjunction.homEquiv_naturality_right_symm]
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  -- RHS: use `coherentMarkedUnstraighteningPullbackIso_hom_component` + `restrictIdIso_hom_component`.
  have hR := coherentMarkedUnstraighteningPullbackIso_hom_component pAmb (𝟙 _) φ ψ hb (𝟙 X) x
  rw [Category.id_comp] at hR
  change _ = SimplicialPresheafDiagram.component (_ ≫ (restrictIdIso G).hom.hom) x
  rw [SimplicialPresheafDiagram.component_comp, hR, restrictIdIso_hom_component]
  refine Eq.trans ?_ (Category.comp_id _).symm
  -- LHS: unpack `cartesianClassifierPullbackIso` via `adj_homEquiv_symm_comp_rightAdjointUniq`.
  let adj₁ := (Over.mapPullbackAdj (MarkedSSet.sharp.map pAmb)).comp
    (coherentMarkedStraighteningAdjunction ψ)
  let adj₂ := coherentMarkedStraighteningAdjunction φ
  let e : Over.map (MarkedSSet.sharp.map pAmb) ⋙ coherentMarkedStraighteningFunctor ψ ≅
      coherentMarkedStraighteningFunctor φ :=
    coherentMarkedStraighteningSourceChange pAmb ψ ≪≫
      eqToIso (congrArg coherentMarkedStraighteningFunctor hb₀)
  have hL1 := adj_homEquiv_symm_comp_rightAdjointUniq adj₁ adj₂ e (𝟙 X)
  rw [Category.id_comp] at hL1
  have hL2 : ((adj₂.homEquiv X G).symm (cartesianClassifierPullbackIso p).hom).hom =
      (e.inv.app X).hom ≫
        (((coherentMarkedStraighteningAdjunction ψ).homEquiv
          ((Over.map (MarkedSSet.sharp.map pAmb)).obj X) G).symm
        (((Over.mapPullbackAdj (MarkedSSet.sharp.map pAmb)).homEquiv X _).symm (𝟙 X))).hom := by
    change ((adj₂.homEquiv X G).symm
      ((Adjunction.rightAdjointUniq (adj₁.ofNatIsoLeft e) adj₂).hom.app G)).hom = _
    rw [hL1]
    change (e.inv.app X).hom ≫ ((adj₁.homEquiv X G).symm (𝟙 X)).hom = _
    rw [adj_comp_homEquiv_symm_eq (Over.mapPullbackAdj (MarkedSSet.sharp.map pAmb))
      (coherentMarkedStraighteningAdjunction ψ) (𝟙 X)]
  have hEinv : (e.inv.app X).hom =
      eqToHom (congrArg (fun k : coherentRealization.obj S ⟶ _ ↦
          (coherentStraighteningFunctor k).obj (Over.mk X.hom.hom)) hb₀.symm) ≫
        (coherentStraighteningSourceChange pAmb ψ).inv.app (Over.mk X.hom.hom) := by
    have hE : e.inv.app X =
        (eqToIso (congrArg coherentMarkedStraighteningFunctor hb₀)).inv.app X ≫
          (coherentMarkedStraighteningSourceChange pAmb ψ).inv.app X := by
      dsimp only [e]; simp only [Iso.trans_inv, NatTrans.comp_app]
    rw [hE]
    change ((eqToIso (congrArg coherentMarkedStraighteningFunctor hb₀)).inv.app X).hom ≫
      ((coherentMarkedStraighteningSourceChange pAmb ψ).inv.app X).hom = _
    rw [eqToIso_coherentMarkedStraightening_inv_hom hb₀ X, markedSourceChange_inv_hom]
  rw [hL2, hEinv, SimplicialPresheafDiagram.component_comp,
    SimplicialPresheafDiagram.component_comp,
    eqToHom_coherentStraighteningFunctor_component hb₀.symm (Over.mk X.hom.hom) x,
    coherentStraighteningSourceChange_inv_component pAmb ψ (Over.mk X.hom.hom) x]
  congr 1
  refine (homMap_comp (H := (isoFromLeg (congrArg (coherentRealization.map X.hom.hom ≫ ·) hb₀.symm)).hom ≫
      (coherentRelativeConeSourceChange pAmb ψ X.hom.hom).inv) rfl _ _ _ _ ?_ ?_).trans ?_
  · change (coherentRelativeConeSourceChange pAmb ψ X.hom.hom).inv.obj ((isoFromLeg _).hom.obj _) = _
    have h1 := congrArg (fun k : ambientOppositeQuasicategories.{u + 1} ⟶ _ ↦ k.obj x)
      (isoFromLeg_inr (congrArg (coherentRealization.map X.hom.hom ≫ ·) hb₀.symm))
    have h2 := congrArg (fun k : ambientOppositeQuasicategories.{u + 1} ⟶ _ ↦ k.obj x)
      (coherentRelativeConeSourceChange_inv_base pAmb ψ X.hom.hom)
    exact (congrArg (coherentRelativeConeSourceChange pAmb ψ X.hom.hom).inv.obj h1).trans h2
  · change (coherentRelativeConeSourceChange pAmb ψ X.hom.hom).inv.obj ((isoFromLeg _).hom.obj _) = _
    have h1 := congrArg (fun k ↦ k.obj (coherentConeVertex X.left.obj))
      (isoFromLeg_inl (congrArg (coherentRealization.map X.hom.hom ≫ ·) hb₀.symm))
    have h2 := congrArg (fun k ↦ k.obj (coherentConeVertex X.left.obj))
      (coherentRelativeConeSourceChange_inv_inl pAmb ψ X.hom.hom)
    exact (congrArg (coherentRelativeConeSourceChange pAmb ψ X.hom.hom).inv.obj h1).trans h2
  congr 1
  apply pushout.hom_ext
  · rw [← Category.assoc (pushout.inl _ _), isoFromLeg_inl, coherentRelativeConeSourceChange_inv_inl,
      ← Category.assoc (pushout.inl _ _), coneTargetMap_free, ← Category.assoc (pushout.inl _ _),
      isoFromLeg_inl, coherentRelativeConeSourceChange_inv_inl]
  · change coherentRelativeConeBase X.hom.hom φ ≫ (isoFromLeg _).hom ≫
        (coherentRelativeConeSourceChange pAmb ψ X.hom.hom).inv =
      coherentRelativeConeBase X.hom.hom φ ≫ coneTargetMap φ (𝟙 _) X.hom.hom ≫
        (isoFromLeg _).hom ≫ (coherentRelativeConeSourceChange pAmb ψ X.hom.hom).inv
    rw [← Category.assoc (coherentRelativeConeBase X.hom.hom φ), isoFromLeg_inr,
      coherentRelativeConeSourceChange_inv_base,
      ← Category.assoc (coherentRelativeConeBase X.hom.hom φ), coneTargetMap_base, Category.id_comp,
      ← Category.assoc (coherentRelativeConeBase X.hom.hom (φ ≫ 𝟙 _)), isoFromLeg_inr,
      coherentRelativeConeSourceChange_inv_base]

set_option maxHeartbeats 600000 in
private theorem valueToEvaluation_hPaste
    {S : SSet.{u + 2}} (p : S ⟶ (largeCatInfinity.{u}).op) (v : S _⦋0⦌) :
    let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
    let pAmb : S ⟶ ambientOppositeCatInfinity.{u + 1} := p ≫ catInfinity.oppositeIso.{u + 1}.hom
    let x : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} := b ≫ pAmb
    let φ := ambientClassifierLabel p
    let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
    let G := ambientMarkedEvaluation.{u + 1}
    let lbl : coherentRealization.obj (straighteningBasePoint : SSet.{u + 2}) ⟶
        ambientOppositeQuasicategories.{u + 1} :=
      coherentRealization.map b ≫ φ
    let lbl_x : coherentRealization.obj (straighteningBasePoint : SSet.{u + 2}) ⟶
        ambientOppositeQuasicategories.{u + 1} :=
      coherentRealization.map x ≫ ψ
    have hLblEq : lbl_x = lbl := by
      dsimp only [lbl_x, lbl, x]
      rw [coherentRealization.map_comp, Category.assoc,
        (coherentRealizationAdjunction.homEquiv_counit _ _ pAmb).symm]
    let pbIso := (Over.pullback (MarkedSSet.sharp.map b)).mapIso (cartesianClassifierPullbackIso p)
    let ePb_p := (coherentMarkedUnstraighteningPullbackIso b lbl straighteningPointIdentity φ
      (Category.id_comp lbl).symm).app G
    (pullbackCompOver b pAmb ambientMarkedUniversalProjection.{u + 1}).left.hom ≫
      pbIso.hom.left.hom ≫ ePb_p.hom.left.hom =
      ((coherentMarkedUnstraighteningPullbackIso x lbl_x straighteningPointIdentity ψ
        (Category.id_comp lbl_x).symm).hom.app G).left.hom ≫
      ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
        (eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj G) hLblEq))).left.hom := by
  intro b pAmb x φ ψ G lbl lbl_x hLblEq pbIso ePb_p
  have hb₀ : coherentRealization.map pAmb ≫ ψ = φ :=
    (coherentRealizationAdjunction.homEquiv_counit _ _ pAmb).symm
  have hb : coherentRealization.map pAmb ≫ ψ = φ ≫ 𝟙 _ := hb₀.trans (Category.comp_id _).symm
  have hPbEq : pbIso.hom =
      (Over.pullback (MarkedSSet.sharp.map b)).map
        ((coherentMarkedUnstraighteningPullbackIso pAmb (𝟙 _) φ ψ hb).hom.app G) ≫
      (Over.pullback (MarkedSSet.sharp.map b)).map
        ((coherentMarkedUnstraighteningFunctor φ).map (restrictIdIso G).hom) := by
    change (Over.pullback (MarkedSSet.sharp.map b)).map (cartesianClassifierPullbackIso p).hom = _
    rw [cartesianClassifierPullbackIso_eq p, Functor.map_comp]
  have hNatPb := (coherentMarkedUnstraighteningPullbackIso b lbl straighteningPointIdentity φ
    (Category.id_comp lbl).symm).hom.naturality (restrictIdIso G).hom
  have hPaste0 := coherentMarkedUnstraighteningPullbackIso_comp b pAmb lbl (𝟙 _)
    straighteningPointIdentity φ ψ (Category.id_comp lbl).symm hb
    (by rw [coherentRealization.map_comp, Category.assoc, hb₀, Category.comp_id, Category.id_comp]) G
  have hAll : pullbackCompOver b pAmb ambientMarkedUniversalProjection.{u + 1} ≫ pbIso.hom ≫ ePb_p.hom =
      (coherentMarkedUnstraighteningPullbackIso x (lbl ≫ 𝟙 _) straighteningPointIdentity ψ
        (by rw [coherentRealization.map_comp, Category.assoc, hb₀, Category.comp_id, Category.id_comp])).hom.app G ≫
      (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
        ((restrictCompIso lbl (𝟙 _) G).hom ≫
          (MarkedSimplicialPresheafDiagram.restrict lbl).map (restrictIdIso G).hom) := by
    dsimp only [ePb_p]
    rw [hPbEq, Category.assoc ((Over.pullback (MarkedSSet.sharp.map b)).map _)]
    change pullbackCompOver b pAmb ambientMarkedUniversalProjection.{u + 1} ≫
      (Over.pullback (MarkedSSet.sharp.map b)).map
        ((coherentMarkedUnstraighteningPullbackIso pAmb (𝟙 _) φ ψ hb).hom.app G) ≫
      ((coherentMarkedUnstraighteningFunctor φ ⋙ Over.pullback (MarkedSSet.sharp.map b)).map
        (restrictIdIso G).hom ≫
        (coherentMarkedUnstraighteningPullbackIso b lbl straighteningPointIdentity φ
          (Category.id_comp lbl).symm).hom.app G) = _
    rw [hNatPb, ← Category.assoc (pullbackCompOver _ _ _),
      ← Category.assoc (pullbackCompOver _ _ _ ≫ _),
      Category.assoc (pullbackCompOver _ _ _),
      show pullbackCompOver b pAmb ambientMarkedUniversalProjection.{u + 1} ≫
        (Over.pullback (MarkedSSet.sharp.map b)).map
          ((coherentMarkedUnstraighteningPullbackIso pAmb (𝟙 _) φ ψ hb).hom.app G) ≫
        (coherentMarkedUnstraighteningPullbackIso b lbl straighteningPointIdentity φ
          (Category.id_comp lbl).symm).hom.app
            ((MarkedSimplicialPresheafDiagram.restrict (𝟙 _)).obj G) =
        (coherentMarkedUnstraighteningPullbackIso x (lbl ≫ 𝟙 _) straighteningPointIdentity ψ
          (by rw [coherentRealization.map_comp, Category.assoc, hb₀, Category.comp_id, Category.id_comp])).hom.app G ≫
        (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
          (restrictCompIso lbl (𝟙 _) G).hom from hPaste0,
      Category.assoc,
      (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map_comp]
    rfl
  have hResCancel : (restrictCompIso lbl (𝟙 _) G).hom ≫
      (MarkedSimplicialPresheafDiagram.restrict lbl).map (restrictIdIso G).hom =
      eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj G)
        (Category.comp_id lbl)) := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro z
    change SimplicialPresheafDiagram.component
      ((restrictCompIso lbl (𝟙 _) G).hom.hom ≫
        ((MarkedSimplicialPresheafDiagram.restrict lbl).map (restrictIdIso G).hom).hom) z = _
    rw [SimplicialPresheafDiagram.component_comp, restrictCompIso_hom_component]
    refine (Category.id_comp _).trans ?_
    have h1 : SimplicialPresheafDiagram.component
        (((MarkedSimplicialPresheafDiagram.restrict lbl).map (restrictIdIso G).hom).hom) z =
        SimplicialPresheafDiagram.component (restrictIdIso G).hom.hom (lbl.obj z) := rfl
    rw [h1, restrictIdIso_hom_component]
    have hGen : ∀ {j₁ j₂ : coherentRealization.obj (straighteningBasePoint : SSet.{u + 2}) ⟶
          ambientOppositeQuasicategories.{u + 1}} (hj : j₁ = j₂) (z),
        SimplicialPresheafDiagram.component
          (eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj G) hj)).hom z =
          eqToHom (congrArg (fun j ↦ G.diagram.presheaf.value (j.obj z)) hj) := by
      rintro j₁ _ rfl z
      rw [eqToHom_refl, eqToHom_refl]
      exact SimplicialPresheafDiagram.component_id _ z
    rw [hGen (Category.comp_id lbl) z]
    exact (eqToHom_refl _ _).symm
  have hPbCast : ∀ {j₁ j₂ : coherentRealization.obj (straighteningBasePoint : SSet.{u + 2}) ⟶
        ambientOppositeQuasicategories.{u + 1}} (hj : j₁ = j₂)
      (hc₁ : coherentRealization.map x ≫ ψ = straighteningPointIdentity ≫ j₁)
      (hc₂ : coherentRealization.map x ≫ ψ = straighteningPointIdentity ≫ j₂),
      (coherentMarkedUnstraighteningPullbackIso x j₁ straighteningPointIdentity ψ hc₁).hom.app G ≫
      (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
        (eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj G) hj)) =
      (coherentMarkedUnstraighteningPullbackIso x j₂ straighteningPointIdentity ψ hc₂).hom.app G := by
    rintro j₁ _ rfl hc₁ hc₂; simp
  have hOver : pullbackCompOver b pAmb ambientMarkedUniversalProjection.{u + 1} ≫ pbIso.hom ≫ ePb_p.hom =
      (coherentMarkedUnstraighteningPullbackIso x lbl_x straighteningPointIdentity ψ
        (Category.id_comp lbl_x).symm).hom.app G ≫
      (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
        (eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj G) hLblEq)) := by
    rw [hAll, hResCancel]
    have h1 := hPbCast (Category.comp_id lbl)
      (by rw [coherentRealization.map_comp, Category.assoc, hb₀, Category.comp_id, Category.id_comp])
      (by rw [coherentRealization.map_comp, Category.assoc, hb₀, Category.id_comp])
    have h2 := hPbCast hLblEq (Category.id_comp lbl_x).symm
      (by rw [coherentRealization.map_comp, Category.assoc, hb₀, Category.id_comp])
    exact h1.trans h2.symm
  exact congrArg (fun f ↦ f.left.hom) hOver

set_option maxHeartbeats 600000 in
/-- **Strict fiber comparison identity**: on every vertex `v : S _⦋0⦌`, `valueToEvaluationVertexFiber p v`
transported along `(cartesianClassifierPullbackIso p).inv` equals `ambientUniversalFiberComparison`
at `const v ≫ pAmb` strictly on the nose! -/
private theorem valueToEvaluationVertexFiber_eq_ambientUniversalFiberComparison
    {S : SSet.{u + 2}} (p : S ⟶ (largeCatInfinity.{u}).op) (v : S _⦋0⦌) :
    let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
    let pAmb : S ⟶ ambientOppositeCatInfinity.{u + 1} := p ≫ catInfinity.oppositeIso.{u + 1}.hom
    let x : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} := b ≫ pAmb
    have hLabel : evaluatedLabel p v =
        coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1} (SSet.yonedaEquiv x) := by
      let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
      have hb₀ : coherentRealization.map pAmb ≫ ψ = ambientClassifierLabel p :=
        (coherentRealizationAdjunction.homEquiv_counit _ _ pAmb).symm
      rw [← label_point_obj x, coherentRealization.map_comp, Category.assoc, hb₀]
      change (ambientClassifierLabel p).obj (RightMappingComparison.vertex coherentRealization
          coherentRealizationObjectsIso v) =
        (ambientClassifierLabel p).obj ((coherentRealization.map b).obj straighteningPointObject)
      congr 1
      have h0 : straighteningPointObject =
          RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso
            (stdSimplex.obj₀Equiv.symm 0) := (pointObject_unique _).symm
      rw [h0, RightMappingComparison.vertex_map]
      congr 1
      exact (SSet.yonedaEquiv_const v).symm
    ambientUniversalFiberComparison x ≫
        (forgetMarkedPullbackIso x ambientMarkedUniversalProjection.{u + 1}).inv.left ≫
        (pullbackCompOver b pAmb ambientMarkedUniversalProjection.{u + 1}).left.hom =
      eqToHom (congrArg (fun a ↦ (ambientMarkedValue a).obj) hLabel.symm) ≫
        valueToEvaluationVertexFiber p v ≫
        ((Over.pullback (MarkedSSet.sharp.map b)).map (cartesianClassifierPullbackIso p).inv).left.hom := by
  intro b pAmb x hLabel
  let φ := ambientClassifierLabel p
  let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
  let G := ambientMarkedEvaluation.{u + 1}
  let lbl : coherentRealization.obj (straighteningBasePoint : SSet.{u + 2}) ⟶
      ambientOppositeQuasicategories.{u + 1} :=
    coherentRealization.map b ≫ φ
  let lbl_x : coherentRealization.obj (straighteningBasePoint : SSet.{u + 2}) ⟶
      ambientOppositeQuasicategories.{u + 1} :=
    coherentRealization.map x ≫ ψ
  have hb₀ : coherentRealization.map pAmb ≫ ψ = φ :=
    (coherentRealizationAdjunction.homEquiv_counit _ _ pAmb).symm
  have hb : coherentRealization.map pAmb ≫ ψ = φ ≫ 𝟙 _ := hb₀.trans (Category.comp_id _).symm
  have hLblEq : lbl_x = lbl := by
    dsimp only [lbl_x, lbl, x]
    rw [coherentRealization.map_comp, Category.assoc, hb₀]
  have hObj : lbl.obj straighteningPointObject = evaluatedLabel p v := by
    rw [← hLblEq, label_point_obj x, hLabel]
  -- Cancel the isomorphism `pb(b)(cartesianClassifierPullbackIso p).hom` on the right!
  let pbIso := (Over.pullback (MarkedSSet.sharp.map b)).mapIso (cartesianClassifierPullbackIso p)
  have : IsIso pbIso.hom.left.hom := ⟨pbIso.inv.left.hom,
    by change (pbIso.hom ≫ pbIso.inv).left.hom = 𝟙 _; rw [pbIso.hom_inv_id]; rfl,
    by change (pbIso.inv ≫ pbIso.hom).left.hom = 𝟙 _; rw [pbIso.inv_hom_id]; rfl⟩
  apply (cancel_mono pbIso.hom.left.hom).1
  have hCancel : pbIso.inv.left.hom ≫ pbIso.hom.left.hom = 𝟙 _ := by
    change (pbIso.inv ≫ pbIso.hom).left.hom = 𝟙 _; rw [pbIso.inv_hom_id]; rfl
  change _ = (eqToHom _ ≫ valueToEvaluationVertexFiber p v ≫ pbIso.inv.left.hom) ≫ pbIso.hom.left.hom
  simp only [Category.assoc]
  rw [hCancel, Category.comp_id]
  -- Also cancel the isomorphism `ePb_p.hom ≫ ePt_p.hom ≫ pointUnstraighteningSingularIso.hom ≫ rightMappingSingular.map (eqToHom hObj)`!
  let ePb_p := (coherentMarkedUnstraighteningPullbackIso b lbl straighteningPointIdentity φ
    (Category.id_comp lbl).symm).app G
  let ePt_p := (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).mapIso
    (pointDiagramIsoConst ((MarkedSimplicialPresheafDiagram.restrict lbl).obj G))
  let postIso : ((Over.pullback (MarkedSSet.sharp.map b)).obj (evaluationFibration p)).left.obj ⟶
      (LeanFormalizations.Quasicategories.rightMappingSingular coherentRealizationObjectsIso).obj
        (ambientMarkedValue (evaluatedLabel p v)).obj :=
    ePb_p.hom.left.hom ≫ ePt_p.hom.left.hom ≫
      RelativeNerve.pointUnstraighteningSingularIso.hom.app (G.value (lbl.obj straighteningPointObject)).obj ≫
      (LeanFormalizations.Quasicategories.rightMappingSingular coherentRealizationObjectsIso).map
        (eqToHom (congrArg (fun a ↦ (ambientMarkedValue a).obj) hObj))
  have : IsIso postIso := by
    have : IsIso ePb_p.hom.left.hom := ⟨ePb_p.inv.left.hom,
      by change (ePb_p.hom ≫ ePb_p.inv).left.hom = 𝟙 _; rw [ePb_p.hom_inv_id]; rfl,
      by change (ePb_p.inv ≫ ePb_p.hom).left.hom = 𝟙 _; rw [ePb_p.inv_hom_id]; rfl⟩
    have : IsIso ePt_p.hom.left.hom := ⟨ePt_p.inv.left.hom,
      by change (ePt_p.hom ≫ ePt_p.inv).left.hom = 𝟙 _; rw [ePt_p.hom_inv_id]; rfl,
      by change (ePt_p.inv ≫ ePt_p.hom).left.hom = 𝟙 _; rw [ePt_p.inv_hom_id]; rfl⟩
    infer_instance
  apply (cancel_mono postIso).1
  -- Evaluate the RHS via `pointFiberIso_eq_unstraighteningFiberIso` + `coherentUnstraighteningFunctorFiberComparison_comp_iso`!
  have hRHS : (eqToHom (congrArg (fun a ↦ (ambientMarkedValue a).obj) hLabel.symm) ≫
      valueToEvaluationVertexFiber p v) ≫ postIso =
      eqToHom (congrArg (fun a ↦ (ambientMarkedValue a).obj) hLabel.symm) ≫
        (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app
          (ambientMarkedValue (evaluatedLabel p v)).obj := by
    rw [Category.assoc]
    congr 1
    dsimp only [valueToEvaluationVertexFiber]
    rw [Category.assoc]
    have hFib := pointFiberIso_eq_unstraighteningFiberIso φ G v
    change coherentUnstraighteningFunctorFiberComparison φ G.diagram v ≫
      (forgetMarkedPullbackIso b ((coherentMarkedUnstraighteningFunctor φ).obj G)).inv.left ≫ postIso = _
    rw [hFib]
    exact coherentUnstraighteningFunctorFiberComparison_comp_iso φ G.diagram v
  rw [hRHS]
  -- Evaluate the LHS via `valueToEvaluation_hPaste`!
  have hPaste : (pullbackCompOver b pAmb ambientMarkedUniversalProjection.{u + 1}).left.hom ≫
      pbIso.hom.left.hom ≫ ePb_p.hom.left.hom =
      ((coherentMarkedUnstraighteningPullbackIso x lbl_x straighteningPointIdentity ψ
        (Category.id_comp lbl_x).symm).hom.app G).left.hom ≫
      ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
        (eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj G) hLblEq))).left.hom :=
    valueToEvaluation_hPaste p v
  -- Push `eqToHom hLblEq` past `ePt_p` and combine with `ambientUniversalFiberIso x`!
  have hPtPush : ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
      (eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj G) hLblEq))).left.hom ≫
      ePt_p.hom.left.hom =
      ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
        (pointDiagramIsoConst ((MarkedSimplicialPresheafDiagram.restrict lbl_x).obj G)).hom).left.hom ≫
      (markedPointUnstraighteningFunctor.map
        (eqToHom (show ((MarkedSimplicialPresheafDiagram.restrict lbl_x).obj G).value straighteningPointObject =
          ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
            (SSet.yonedaEquiv x)) by
            change ambientMarkedValue (lbl_x.obj straighteningPointObject) = _
            rw [label_point_obj x]))).hom ≫
      (markedPointUnstraighteningFunctor.map
        (eqToHom (congrArg ambientMarkedValue (hLabel.symm.trans hObj.symm)))).hom := by
    have hDiag : ∀ {j₁ j₂ : coherentRealization.obj (straighteningBasePoint : SSet.{u + 2}) ⟶
          ambientOppositeQuasicategories.{u + 1}} (hj : j₁ = j₂)
        {a : ambientOppositeQuasicategories.{u + 1}}
        (ha₁ : ((MarkedSimplicialPresheafDiagram.restrict j₁).obj G).value straighteningPointObject =
          ambientMarkedValue a)
        (ha₂ : ambientMarkedValue a =
          ((MarkedSimplicialPresheafDiagram.restrict j₂).obj G).value straighteningPointObject),
        eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj G) hj) ≫
          (pointDiagramIsoConst ((MarkedSimplicialPresheafDiagram.restrict j₂).obj G)).hom =
          (pointDiagramIsoConst ((MarkedSimplicialPresheafDiagram.restrict j₁).obj G)).hom ≫
          pointConstant.map (eqToHom ha₁) ≫
          pointConstant.map (eqToHom ha₂) := by
      rintro j₁ _ rfl a ha₁ ha₂
      have hId : eqToHom ha₁ ≫ eqToHom ha₂ = 𝟙 _ := by rw [eqToHom_trans, eqToHom_refl]
      rw [← pointConstant.map_comp, hId, pointConstant.map_id, eqToHom_refl, Category.id_comp]
      exact (Category.comp_id _).symm
    have hD := congrArg (fun f ↦ ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map f).left.hom)
      (hDiag hLblEq
        (show ((MarkedSimplicialPresheafDiagram.restrict lbl_x).obj G).value straighteningPointObject =
          ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
            (SSet.yonedaEquiv x)) by
            change ambientMarkedValue (lbl_x.obj straighteningPointObject) = _
            rw [label_point_obj x])
        (congrArg ambientMarkedValue (hLabel.symm.trans hObj.symm)))
    simp only [(coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map_comp,
      Over.comp_left, MarkedSSet.comp_hom] at hD
    exact hD
  -- Combine `ambientUniversalFiberComparison x ≫ (ambientUniversalFiberIso x).hom = (markedPointUnitComparison _).hom`!
  have hLHS1 : ambientUniversalFiberComparison x ≫
      (forgetMarkedPullbackIso x ambientMarkedUniversalProjection.{u + 1}).inv.left ≫
      (pullbackCompOver b pAmb ambientMarkedUniversalProjection.{u + 1}).left.hom ≫
      pbIso.hom.left.hom ≫ ePb_p.hom.left.hom ≫ ePt_p.hom.left.hom =
      (markedPointUnitComparison (ambientMarkedValue
        (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1} (SSet.yonedaEquiv x)))).hom ≫
      (markedPointUnstraighteningFunctor.map
        (eqToHom (congrArg ambientMarkedValue (hLabel.symm.trans hObj.symm)))).hom := by
    rw [← Category.assoc (pullbackCompOver b pAmb _).left.hom,
      ← Category.assoc ((pullbackCompOver b pAmb _).left.hom ≫ pbIso.hom.left.hom),
      Category.assoc (pullbackCompOver b pAmb _).left.hom, hPaste,
      Category.assoc _ ((coherentMarkedUnstraighteningFunctor _).map _).left.hom, hPtPush]
    have hIso : (forgetMarkedPullbackIso x ambientMarkedUniversalProjection.{u + 1}).inv.left ≫
        ((coherentMarkedUnstraighteningPullbackIso x lbl_x straighteningPointIdentity ψ
          (Category.id_comp lbl_x).symm).hom.app G).left.hom ≫
        ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
          (pointDiagramIsoConst ((MarkedSimplicialPresheafDiagram.restrict lbl_x).obj G)).hom).left.hom ≫
        (markedPointUnstraighteningFunctor.map
          (eqToHom (show ((MarkedSimplicialPresheafDiagram.restrict lbl_x).obj G).value straighteningPointObject =
            ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
              (SSet.yonedaEquiv x)) by
              change ambientMarkedValue (lbl_x.obj straighteningPointObject) = _
              rw [label_point_obj x]))).hom =
        (ambientUniversalFiberIso x).hom := rfl
    simp only [← Category.assoc]
    have hAssoc : ambientUniversalFiberComparison x ≫
        (forgetMarkedPullbackIso x ambientMarkedUniversalProjection.{u + 1}).inv.left ≫
        ((coherentMarkedUnstraighteningPullbackIso x lbl_x straighteningPointIdentity ψ
          (Category.id_comp lbl_x).symm).hom.app G).left.hom ≫
        ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
          (pointDiagramIsoConst ((MarkedSimplicialPresheafDiagram.restrict lbl_x).obj G)).hom).left.hom ≫
        (markedPointUnstraighteningFunctor.map
          (eqToHom (show ((MarkedSimplicialPresheafDiagram.restrict lbl_x).obj G).value straighteningPointObject =
            ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
              (SSet.yonedaEquiv x)) by
              change ambientMarkedValue (lbl_x.obj straighteningPointObject) = _
              rw [label_point_obj x]))).hom =
        (markedPointUnitComparison (ambientMarkedValue
          (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1} (SSet.yonedaEquiv x)))).hom := by
      rw [hIso]
      dsimp only [ambientUniversalFiberComparison]
      rw [Category.assoc, (ambientUniversalFiberIso x).inv_hom_id, Category.comp_id]
    simpa only [Category.assoc] using congrArg (· ≫
      (markedPointUnstraighteningFunctor.map
        (eqToHom (congrArg ambientMarkedValue (hLabel.symm.trans hObj.symm)))).hom) hAssoc
  -- Finish by naturality of `pointUnstraighteningSingularIso` and `markedPointStraighteningComparison_mate_hom`!
  dsimp only [postIso]
  have hLHS2 : ambientUniversalFiberComparison x ≫
      (forgetMarkedPullbackIso x ambientMarkedUniversalProjection.{u + 1}).inv.left ≫
      (pullbackCompOver b pAmb ambientMarkedUniversalProjection.{u + 1}).left.hom ≫
      pbIso.hom.left.hom ≫ ePb_p.hom.left.hom ≫ ePt_p.hom.left.hom ≫
      RelativeNerve.pointUnstraighteningSingularIso.hom.app (G.value (lbl.obj straighteningPointObject)).obj ≫
      (LeanFormalizations.Quasicategories.rightMappingSingular coherentRealizationObjectsIso).map
        (eqToHom (congrArg (fun a ↦ (ambientMarkedValue a).obj) hObj)) =
      (markedPointUnitComparison (ambientMarkedValue
        (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1} (SSet.yonedaEquiv x)))).hom ≫
      RelativeNerve.pointUnstraighteningSingularIso.hom.app
        (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
          (SSet.yonedaEquiv x))).obj ≫
      (LeanFormalizations.Quasicategories.rightMappingSingular coherentRealizationObjectsIso).map
        (eqToHom (congrArg (fun a ↦ (ambientMarkedValue a).obj) hLabel.symm)) := by
    have hNat1 := RelativeNerve.pointUnstraighteningSingularIso.hom.naturality
      (eqToHom (congrArg (fun a ↦ (ambientMarkedValue a).obj) (hLabel.symm.trans hObj.symm)))
    have hMapEq : (markedPointUnstraighteningFunctor.map
        (eqToHom (congrArg ambientMarkedValue (hLabel.symm.trans hObj.symm)))).hom =
        RelativeNerve.pointUnderlyingUnstraighteningFunctor.map
          (eqToHom (congrArg (fun a ↦ (ambientMarkedValue a).obj) (hLabel.symm.trans hObj.symm))) := by
      have hGen : ∀ {a₁ a₂ : ambientOppositeQuasicategories.{u + 1}} (h : a₁ = a₂),
          (markedPointUnstraighteningFunctor.map (eqToHom (congrArg ambientMarkedValue h))).hom =
            RelativeNerve.pointUnderlyingUnstraighteningFunctor.map
              (eqToHom (congrArg (fun a ↦ (ambientMarkedValue a).obj) h)) := by
        rintro a₁ _ rfl
        rw [eqToHom_refl, eqToHom_refl, markedPointUnstraighteningFunctor.map_id,
          RelativeNerve.pointUnderlyingUnstraighteningFunctor.map_id]
        rfl
      exact hGen (hLabel.symm.trans hObj.symm)
    calc _
      _ = (ambientUniversalFiberComparison x ≫
            (forgetMarkedPullbackIso x ambientMarkedUniversalProjection.{u + 1}).inv.left ≫
            (pullbackCompOver b pAmb ambientMarkedUniversalProjection.{u + 1}).left.hom ≫
            pbIso.hom.left.hom ≫ ePb_p.hom.left.hom ≫ ePt_p.hom.left.hom) ≫
          RelativeNerve.pointUnstraighteningSingularIso.hom.app (G.value (lbl.obj straighteningPointObject)).obj ≫
          (LeanFormalizations.Quasicategories.rightMappingSingular coherentRealizationObjectsIso).map
            (eqToHom (congrArg (fun a ↦ (ambientMarkedValue a).obj) hObj)) := by
          simp only [Category.assoc]
      _ = (markedPointUnitComparison _).hom ≫
          ((markedPointUnstraighteningFunctor.map
            (eqToHom (congrArg ambientMarkedValue (hLabel.symm.trans hObj.symm)))).hom ≫
          RelativeNerve.pointUnstraighteningSingularIso.hom.app (G.value (lbl.obj straighteningPointObject)).obj) ≫
          (LeanFormalizations.Quasicategories.rightMappingSingular coherentRealizationObjectsIso).map
            (eqToHom (congrArg (fun a ↦ (ambientMarkedValue a).obj) hObj)) := by
          rw [hLHS1]; simp only [Category.assoc]
      _ = (markedPointUnitComparison _).hom ≫
          (RelativeNerve.pointUnstraighteningSingularIso.hom.app _ ≫
          (LeanFormalizations.Quasicategories.rightMappingSingular coherentRealizationObjectsIso).map
            (eqToHom (congrArg (fun a ↦ (ambientMarkedValue a).obj) (hLabel.symm.trans hObj.symm)))) ≫
          (LeanFormalizations.Quasicategories.rightMappingSingular coherentRealizationObjectsIso).map
            (eqToHom (congrArg (fun a ↦ (ambientMarkedValue a).obj) hObj)) := by
          rw [hMapEq]; exact congrArg (_ ≫ · ≫ _) hNat1
      _ = _ := by
          rw [Category.assoc (RelativeNerve.pointUnstraighteningSingularIso.hom.app _),
            ← (LeanFormalizations.Quasicategories.rightMappingSingular coherentRealizationObjectsIso).map_comp,
            eqToHom_trans]
  have hFinal : ambientUniversalFiberComparison x ≫
      (forgetMarkedPullbackIso x ambientMarkedUniversalProjection.{u + 1}).inv.left ≫
      (pullbackCompOver b pAmb ambientMarkedUniversalProjection.{u + 1}).left.hom ≫
      pbIso.hom.left.hom ≫ ePb_p.hom.left.hom ≫ ePt_p.hom.left.hom ≫
      RelativeNerve.pointUnstraighteningSingularIso.hom.app (G.value (lbl.obj straighteningPointObject)).obj ≫
      (LeanFormalizations.Quasicategories.rightMappingSingular coherentRealizationObjectsIso).map
        (eqToHom (congrArg (fun a ↦ (ambientMarkedValue a).obj) hObj)) =
      eqToHom (congrArg (fun a ↦ (ambientMarkedValue a).obj) hLabel.symm) ≫
      (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app
        (ambientMarkedValue (evaluatedLabel p v)).obj := by
    calc _
      _ = _ := hLHS2
      _ = (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app
            (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
              (SSet.yonedaEquiv x))).obj ≫
          (LeanFormalizations.Quasicategories.rightMappingSingular coherentRealizationObjectsIso).map
            (eqToHom (congrArg (fun a ↦ (ambientMarkedValue a).obj) hLabel.symm)) := by
          rw [← Category.assoc]
          exact congrArg (· ≫ _) (RelativeNerve.markedPointStraighteningComparison_mate_hom _)
      _ = _ :=
          ((projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).naturality
            (eqToHom (congrArg (fun a ↦ (ambientMarkedValue a).obj) hLabel.symm))).symm
  simp only [Category.assoc]
  exact hFinal


end FiberComparisonIdentity

end

end HigherToposTheory.EtaleSliceFullFaithfulness
