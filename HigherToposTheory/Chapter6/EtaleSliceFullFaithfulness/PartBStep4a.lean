module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep3g
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep3f
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep3e
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep3d
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep3c
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep3b
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep3a
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep2d
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep2a
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep1f
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep1e
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep1d
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep1c
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep1b
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep1a
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartA4
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartA3
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.Base
import all HigherToposTheory.Chapter6.EtaleSliceFunctor
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter2.CoherentNerveRightMapping
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import HigherToposTheory.Chapter5.TruncatedObjects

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

/-! ### Section 7d-1: Exact hypothesis signature and fiberwise 1-simplex evaluation -/

section HypothesisAndFiberEval

/-- Exact signature of `coefficientPointEval_edge_eq_twoSimplex` (`PartBStep3j` / `PartBStep3k`)
with the 1-line `a₁ = evalPointHom C₁ (0→1 edge of τ_γ)` witness exposed. -/
def CoefficientPointEvalEdgeEqTwoSimplexProp : Prop :=
  ∀ {S : SSet.{u + 2}}
    (p : S ⟶ (largeCatInfinity.{u}).op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hp : CartesianFibrationClassifiedBy Z p)
    (e : (Δ[1] : SSet.{u + 2}) ⟶ S)
    {g_Z : pullback Z.hom.hom (edgeEndpointPoint e 1) ⟶ pullback Z.hom.hom (edgeEndpointPoint e 0)}
    (J_Z : (IntervalCorrespondence.ofEdge Z.hom.hom e).Cylinder
      (g_Z ≫ (IntervalCorrespondence.ofEdge Z.hom.hom e).sourceInclusion)
      (IntervalCorrespondence.ofEdge Z.hom.hom e).targetInclusion)
    (_hJ_Z : ∀ y : (pullback Z.hom.hom (edgeEndpointPoint e 1)) _⦋0⦌,
      IsCartesianEdge (IntervalCorrespondence.ofEdge Z.hom.hom e).projection
        (IntervalCorrespondence.intervalEdge y ≫ J_Z.hom))
    (γ : (Δ[1] : SSet.{u + 2}) ⟶ pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})))
      (p ≫ catInfinity.oppositeIso.{u + 1}.hom))
    (hγ : γ ≫ pullback.snd _ _ = e),
    let pAmb := p ≫ catInfinity.oppositeIso.{u + 1}.hom
    let eAmb := e ≫ pAmb
    let C₀ := ambientOppositeEdgeSource eAmb
    let C₁ := ambientOppositeEdgeTarget eAmb
    let F := ambientOppositeEdgeFunctor eAmb
    let M_Z := IntervalCorrespondence.ofEdge Z.hom.hom e
    let d₀ : catInfinity.lift C₀ ⟶ pullback Z.hom.hom (edgeEndpointPoint e 0) :=
      eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦ catInfinity.lift a.unop)
        (evaluatedLabel_edgeVertex p e 0).symm) ≫ dFibEdge p Z hZ hp e 0
    let d₁ : catInfinity.lift C₁ ⟶ pullback Z.hom.hom (edgeEndpointPoint e 1) :=
      eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦ catInfinity.lift a.unop)
        (evaluatedLabel_edgeVertex p e 1).symm) ≫ dFibEdge p Z hZ hp e 1
    let hZ_cart := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural Z.left Z.hom.hom).1 hZ).1
    haveI : InnerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 0)) :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom _) hZ_cart).innerFibration
    haveI : InnerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 1)) :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom _) hZ_cart).innerFibration
    haveI : InnerFibration M_Z.projection :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom e) hZ_cart).innerFibration
    haveI : (pullback Z.hom.hom (edgeEndpointPoint e 0)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 0))
    haveI : (pullback Z.hom.hom (edgeEndpointPoint e 1)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 1))
    haveI : M_Z.total.Quasicategory := quasicategory_of_innerFibration M_Z.projection
    let τ_γ_amb : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
      (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
        (simplicialOvercategoryHomEquiv
          (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))
          (Δ[1] : SSet.{u + 2}) (γ ≫ pullback.fst _ pAmb)).val
    let τ_γ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
      SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
        (SSet.yonedaEquiv τ_γ_amb)))
    let γ_M : (Δ[1] : SSet.{u + 2}) ⟶ M_Z.total :=
      pullback.lift (γ ≫ (coefficientPointEval p Z hZ hp).hom) (𝟙 _)
        (by rw [Category.assoc, coefficientPointEval_over, hγ, Category.id_comp])
    ∃ (θ_F : mapHomotopyCategory ((SSet.uliftFunctor.{u + 2, u + 1}).map F ≫ d₀) ≅
        mapHomotopyCategory (d₁ ≫ g_Z))
      (h0 : (SSet.yonedaEquiv τ_γ).obj (thickObj 2 0) = qcPoint.{u})
      (h1 : (SSet.yonedaEquiv τ_γ).obj (thickObj 2 1) = C₁)
      (h2 : (SSet.yonedaEquiv τ_γ).obj (thickObj 2 2) = C₀)
      (a₀ : (catInfinity.lift C₀) _⦋0⦌) (a₁ : (catInfinity.lift C₁) _⦋0⦌)
      (e_γ : Edge a₀ (((SSet.uliftFunctor.{u + 2, u + 1}).map F).app (op ⦋0⦌) a₁))
      (e_M : Edge (M_Z.sourceInclusion.app (op ⦋0⦌) (d₀.app (op ⦋0⦌) a₀))
        (M_Z.targetInclusion.app (op ⦋0⦌) (d₁.app (op ⦋0⦌) a₁))),
      e_γ.edge = (evalPointHom C₀).app (op ⦋1⦌) (twoSimplexHomEdge1 τ_γ h0 h2) ∧
      a₁ = (evalPointHom C₁).app (op ⦋0⦌) ((eqToHom (by rw [h0, h1]) :
        ((SSet.yonedaEquiv τ_γ).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
          (SSet.yonedaEquiv τ_γ).obj (thickObj 2 1)) ⟶ (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)).app (op ⦋0⦌)
        (((SSet.yonedaEquiv τ_γ).map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide))))) ∧
      SSet.yonedaEquiv.symm e_M.edge = γ_M ∧
      homMk e_M =
        (mapHomotopyCategory M_Z.sourceInclusion).map
          ((mapHomotopyCategory d₀).map (homMk e_γ) ≫ θ_F.hom.app (HomotopyCategory.mk a₁)) ≫
          homMk (J_Z.edge (d₁.app (op ⦋0⦌) a₁))

set_option maxHeartbeats 1200000 in
/-- Strict fiberwise 1-simplex evaluation of `coefficientPointEval` over a single vertex `v : S _⦋0⦌`:
for any 1-simplex `u` in `P_0_amb` lying strictly over `SSet.const v`, applying
`(coefficientPointEval p Z hZ hp).hom` recovers `(evalPointHom C_v ≫ dFib v)` applied to
`twoSimplexHomEdge1 τ_u` strictly on the nose! -/
private theorem fiber_coefficientPointEval_oneSimplex {S : SSet.{u + 2}}
    (p : S ⟶ (largeCatInfinity.{u}).op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hp : CartesianFibrationClassifiedBy Z p)
    (v : S _⦋0⦌) (C_v : SmallQuasicategory.{u + 1})
    (hLab : evaluatedLabel p v = op C_v)
    (u : (Δ[1] : SSet.{u + 2}) ⟶ pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})))
      (p ≫ catInfinity.oppositeIso.{u + 1}.hom))
    (hu : u ≫ pullback.snd _ _ = SSet.const v) :
    let pAmb := p ≫ catInfinity.oppositeIso.{u + 1}.hom
    let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
    let d_v : catInfinity.lift C_v ⟶
        (MarkedSSet.coefficientPointPullback b Z).left.obj :=
      eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦ catInfinity.lift a.unop)
        hLab.symm) ≫ dFib p Z hZ hp v
    let τ_u_amb : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
      (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
        (simplicialOvercategoryHomEquiv
          (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))
          (Δ[1] : SSet.{u + 2}) (u ≫ pullback.fst _ pAmb)).val
    let τ_u : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
      SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
        (SSet.yonedaEquiv τ_u_amb)))
    ∃ (h0 : (SSet.yonedaEquiv τ_u).obj (thickObj 2 0) = qcPoint.{u})
      (h2 : (SSet.yonedaEquiv τ_u).obj (thickObj 2 2) = C_v),
      u ≫ (coefficientPointEval p Z hZ hp).hom =
        SSet.yonedaEquiv.symm ((evalPointHom C_v ≫ d_v ≫
          (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom).app (op ⦋1⦌)
          (twoSimplexHomEdge1 τ_u h0 h2)) := by
  intro pAmb b d_v τ_u_amb τ_u
  let φ := ambientClassifierLabel p
  let a := coefficientObject qcPoint.{u}
  have hBase : (coherentRealizationAdjunction.homEquiv S _) φ = pAmb :=
    Equiv.apply_symm_apply _ _
  let eCong : pullback (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) pAmb ≅
      (coherentUnstraightening φ a).left :=
    pullback.congrHom
      (f₁ := simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
      (f₂ := simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
      (g₁ := pAmb) (g₂ := (coherentRealizationAdjunction.homEquiv S _) φ) rfl hBase.symm
  let u_fib_map : (Δ[1] : SSet.{u + 2}) ⟶ coherentUnstraighteningFiber φ a v :=
    pullback.lift (u ≫ eCong.hom) (stdSimplex.isTerminalObj₀.from _)
      (by
        rw [Category.assoc]
        have hw : eCong.hom ≫ (coherentUnstraightening φ a).hom = pullback.snd _ pAmb := by
          dsimp only [eCong, pullback.congrHom]
          exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
        rw [hw, hu, SSet.comp_const])
  let u_fib : (coherentUnstraighteningFiber φ a v) _⦋1⦌ := SSet.yonedaEquiv u_fib_map
  have h1S := coherentUnstraighteningFiberComparison_oneSimplex φ a v u_fib
  dsimp only at h1S
  have hτ_eq : (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
      (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[1] : SSet.{u + 2})
        (coherentNerveVertex (coherentUnstraighteningLabel φ v)) (coherentNerveVertex a)
        (SSet.yonedaEquiv.symm ((coherentUnstraighteningFiberRightMappingIso φ a v).hom.app
          (op ⦋1⦌) u_fib))).val = τ_u_amb := by
    dsimp only [τ_u_amb]; congr 1
    rw [HigherToposTheory.rightMappingSpaceHomEquiv_val, ← SSet.yonedaEquiv_symm_comp,
      show SSet.yonedaEquiv.symm u_fib = u_fib_map from Equiv.symm_apply_apply _ _]
    change (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) Δ[1]
      (u_fib_map ≫ (coherentUnstraighteningFiberRightMappingIso φ a v).hom ≫
        pullback.fst _ _)).val = _
    rw [coherentUnstraighteningFiber_restriction]
    congr 2
    dsimp only [u_fib_map, eCong]
    rw [pullback.lift_fst_assoc, Category.assoc]
    have hF : (pullback.congrHom rfl hBase.symm).hom ≫
        pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
          ((coherentRealizationAdjunction.homEquiv S _) φ) =
        pullback.fst _ pAmb := by simp [pullback.congrHom]
    rw [hF]
  have h0Amb : (SSet.yonedaEquiv τ_u_amb).obj (thickObj 2 0) = op C_v := by
    rw [← hτ_eq, ← hLab]
    have hPt : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) ≫
        ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[1] : SSet.{u + 2})
            (coherentNerveVertex (coherentUnstraighteningLabel φ v)) (coherentNerveVertex a)
            (SSet.yonedaEquiv.symm ((coherentUnstraighteningFiberRightMappingIso φ a v).hom.app
              (op ⦋1⦌) u_fib))).val) =
        coherentUnstraighteningNervePoint (coherentUnstraighteningLabel φ v) := by
      have hInl : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) ≫
          (simplicialJoinStdIso.{u + 2} 1 0).inv =
          stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0] := by
        rw [← cancel_mono (simplicialJoinStdIso.{u + 2} 1 0).hom, Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id, Category.assoc, simplicialJoinStdIso_inl]
        congr 1; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      rw [← Category.assoc, hInl, Category.assoc,
        (HigherToposTheory.rightMappingSpaceHomEquiv _ _ _ _).property.1, SSet.comp_const]
    have hVert := congrArg (fun k : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} ↦
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1} (SSet.yonedaEquiv k)) hPt
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at hVert
    refine Eq.trans ?_ hVert
    rw [coherentNerveVertexEquiv_eval, stdSimplex_δ_eq_map, stdSimplex_δ_eq_map,
      ← stdSimplex.map_comp, yonedaEquiv_stdSimplex_map_comp_nerve]; rfl
  have h2Amb : (SSet.yonedaEquiv τ_u_amb).obj (thickObj 2 2) = op qcPoint.{u} := by
    rw [← hτ_eq]
    have hPt : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)) ≫
        ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[1] : SSet.{u + 2})
            (coherentNerveVertex (coherentUnstraighteningLabel φ v)) (coherentNerveVertex a)
            (SSet.yonedaEquiv.symm ((coherentUnstraighteningFiberRightMappingIso φ a v).hom.app
              (op ⦋1⦌) u_fib))).val) =
        coherentUnstraighteningNervePoint a := by
      have hInr : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)) ≫
          (simplicialJoinStdIso.{u + 2} 1 0).inv =
          simplicialJoinInr (Δ[1] : SSet.{u + 2}) Δ[0] := by
        rw [← cancel_mono (simplicialJoinStdIso.{u + 2} 1 0).hom, Category.assoc,
          Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [← Category.assoc, hInr, (HigherToposTheory.rightMappingSpaceHomEquiv _ _ _ _).property.2]
    have hVert := congrArg (fun k : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} ↦
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1} (SSet.yonedaEquiv k)) hPt
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at hVert
    refine Eq.trans ?_ hVert
    rw [coherentNerveVertexEquiv_eval, stdSimplex_δ_eq_map, stdSimplex_δ_eq_map,
      ← stdSimplex.map_comp, yonedaEquiv_stdSimplex_map_comp_nerve]; rfl
  have hOp := oppositeIso_twoSimplexHomEdge_eq τ_u_amb h0Amb h2Amb
  have h0 : (SSet.yonedaEquiv τ_u).obj (thickObj 2 0) = qcPoint.{u} := by
    have hEq := congrArg (fun F : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ ambientOppositeQuasicategories.{u + 1} ↦
      (F.obj (thickObj 2 2)).unop)
      (show SSet.yonedaEquiv τ_u_amb =
        (NativeCoherentOpposite.revForward ⦋2⦌).comp SSet.{u + 2}
          (enrichedOppositeFunctor (SSet.yonedaEquiv τ_u)) from by
        dsimp only [τ_u]; rw [Equiv.apply_symm_apply]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app
          catInfinity.oppositeIso.{u + 1}.inv_hom_id (op ⦋2⦌)) (SSet.yonedaEquiv τ_u_amb)).symm)
    exact hEq.symm.trans (congrArg Opposite.unop h2Amb)
  have h2 : (SSet.yonedaEquiv τ_u).obj (thickObj 2 2) = C_v := by
    have hEq := congrArg (fun F : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ ambientOppositeQuasicategories.{u + 1} ↦
      (F.obj (thickObj 2 0)).unop)
      (show SSet.yonedaEquiv τ_u_amb =
        (NativeCoherentOpposite.revForward ⦋2⦌).comp SSet.{u + 2}
          (enrichedOppositeFunctor (SSet.yonedaEquiv τ_u)) from by
        dsimp only [τ_u]; rw [Equiv.apply_symm_apply]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app
          catInfinity.oppositeIso.{u + 1}.inv_hom_id (op ⦋2⦌)) (SSet.yonedaEquiv τ_u_amb)).symm)
    exact hEq.symm.trans (congrArg Opposite.unop h0Amb)
  refine ⟨h0, h2, ?_⟩
  have hLab0 : coherentUnstraighteningLabel φ v = op C_v := hLab
  let e_u := twoSimplexHomEdge1 τ_u h0 h2
  have hu_fib_eq : u_fib_map = SSet.yonedaEquiv.symm e_u ≫
      eqToHom (by rw [hLab0]; rfl) ≫ coherentUnstraighteningFiberComparison φ a v := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change u_fib = (coherentUnstraighteningFiberComparison φ a v).app (op ⦋1⦌)
      ((eqToHom (by rw [hLab0]; rfl) : (qcPoint.{u} ⟶[SSet.{u + 2}] C_v) ⟶
        (coherentUnstraighteningLabel φ v ⟶[SSet.{u + 2}] a)).app (op ⦋1⦌) e_u)
    rw [← h1S]; congr 1; dsimp only [e_u]; rw [← hOp]
    have hCong : ∀ {σ₁ σ₂ : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
        (hσ : σ₁ = σ₂)
        (ha1 : (SSet.yonedaEquiv σ₁).obj (thickObj 2 0) = coherentUnstraighteningLabel φ v)
        (hb1 : (SSet.yonedaEquiv σ₁).obj (thickObj 2 2) = a)
        (ha2 : (SSet.yonedaEquiv σ₂).obj (thickObj 2 0) = op C_v)
        (hb2 : (SSet.yonedaEquiv σ₂).obj (thickObj 2 2) = op qcPoint.{u}),
        (eqToHom (by rw [hLab0]; rfl) : (qcPoint.{u} ⟶[SSet.{u + 2}] C_v) ⟶
          (coherentUnstraighteningLabel φ v ⟶[SSet.{u + 2}] a)).app (op ⦋1⦌)
          ((homMap (SSet.yonedaEquiv σ₂) ha2 hb2).app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge) =
        (homMap (SSet.yonedaEquiv σ₁) ha1 hb1).app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge := by
      rintro σ _ rfl ha1 hb1 ha2 hb2
      have h1 : (homMap (SSet.yonedaEquiv σ) ha2 hb2) ≫
          (eqToHom (by rw [hLab0]) : (op C_v ⟶[SSet.{u + 2}] op qcPoint.{u}) ⟶
            (coherentUnstraighteningLabel φ v ⟶[SSet.{u + 2}] a)) =
          homMap (SSet.yonedaEquiv σ) ha1 hb1 := by
        dsimp only [homMap]; exact (Category.assoc _ _ _).trans (congrArg _ (eqToHom_trans _ _))
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋1⦌)) thickTriangleEdge.{u + 2}.edge
    exact (hCong hτ_eq _ _ h0Amb h2Amb).symm
  let eRep := classifierOverAmbIso p qcPoint.{u} ≪≫ classifierCoefficientRepresentableIso p qcPoint.{u}
  have heRep_hom : eRep.hom.left = eCong.hom ≫ (coherentRepresentableUnstraighteningIso φ a).inv.left := by
    have hInv : eRep.inv.left = (coherentRepresentableUnstraighteningIso φ a).hom.left ≫ eCong.inv := by
      dsimp only [eRep, classifierOverAmbIso, Iso.trans_inv, Iso.symm_inv]
      simp only [Over.comp_left, Category.assoc]
      have hC1 : (classifierCoefficientRepresentableIso p qcPoint.{u}).inv.left ≫
          (classifierCoefficientRepresentableIso p qcPoint.{u}).hom.left = 𝟙 _ :=
        congrArg Over.Hom.left (classifierCoefficientRepresentableIso p qcPoint.{u}).inv_hom_id
      rw [← Category.assoc (classifierCoefficientRepresentableIso p qcPoint.{u}).inv.left, hC1, Category.id_comp]
      rfl
    have hCheck : eRep.inv.left ≫ (eCong.hom ≫ (coherentRepresentableUnstraighteningIso φ a).inv.left) = 𝟙 _ := by
      rw [hInv, Category.assoc, Iso.inv_hom_id_assoc]
      exact congrArg Over.Hom.left (coherentRepresentableUnstraighteningIso φ a).hom_inv_id
    have hEq := congrArg (eRep.hom.left ≫ ·) hCheck
    have hCancel : eRep.hom.left ≫ eRep.inv.left = 𝟙 _ := congrArg Over.Hom.left eRep.hom_inv_id
    rw [Category.comp_id, ← Category.assoc, hCancel, Category.id_comp] at hEq
    exact hEq.symm
  have hLHS : u ≫ (coefficientPointEval p Z hZ hp).hom =
      u_fib_map ≫ pullback.fst (coherentUnstraightening φ a).hom b ≫
        (coherentRepresentableUnstraighteningIso φ a).inv.left ≫
        ((coherentMarkedUnstraighteningFunctor φ).map
          (coefficientEvaluationAtVertex qcPoint.{u} qcPointZero.{u})).left.hom ≫
        (cartesianClassifierPullbackIso p).inv.left.hom ≫
        (cartesianClassifierTransport p Z hZ hp).left.hom := by
    rw [coefficientPointEval_factor p Z hZ hp, heRep_hom]
    have hU_fib : u_fib_map ≫ pullback.fst (coherentUnstraightening φ a).hom b = u ≫ eCong.hom :=
      pullback.lift_fst _ _ _
    simp only [← Category.assoc]
    rw [hU_fib]
  rw [hLHS, hu_fib_eq]
  have hRep := coherentUnstraighteningFunctorFiberComparison_representable φ qcPoint.{u} v
  have hRepInv : coherentUnstraighteningFiberComparison φ a v ≫
      pullback.fst (coherentUnstraightening φ a).hom b ≫
      (coherentRepresentableUnstraighteningIso φ a).inv.left =
      coherentUnstraighteningFunctorFiberComparison φ (coefficientRepresentable qcPoint.{u}) v ≫
      pullback.fst (coherentRepresentableUnstraightening φ a).hom b := by
    have h1 := congrArg (· ≫ pullback.fst (coherentUnstraightening φ a).hom b ≫
      (coherentRepresentableUnstraighteningIso φ a).inv.left) hRep
    dsimp only [vertexFiberMap, a, b] at h1 ⊢
    simp only [Category.assoc, pullback.lift_fst_assoc] at h1
    have hC : (coherentRepresentableUnstraighteningIso φ (coefficientObject qcPoint.{u})).hom.left ≫
        (coherentRepresentableUnstraighteningIso φ (coefficientObject qcPoint.{u})).inv.left = 𝟙 _ :=
      congrArg Over.Hom.left (coherentRepresentableUnstraighteningIso φ (coefficientObject qcPoint.{u})).hom_inv_id
    rw [hC, Category.comp_id] at h1
    exact h1.symm
  have hNatFib : coherentUnstraighteningFunctorFiberComparison φ (coefficientRepresentable qcPoint.{u}) v ≫
      pullback.fst (coherentRepresentableUnstraightening φ a).hom b ≫
      ((coherentMarkedUnstraighteningFunctor φ).map
        (coefficientEvaluationAtVertex qcPoint.{u} qcPointZero.{u})).left.hom =
      SimplicialPresheafDiagram.component
        (coefficientEvaluationAtVertexHom qcPoint.{u} qcPointZero.{u})
        (coherentUnstraighteningLabel φ v) ≫
      coherentUnstraighteningFunctorFiberComparison φ ambientMarkedEvaluation.{u + 1}.diagram v ≫
      pullback.fst (evaluationFibration p).hom.hom b := by
    have hNat := coherentFiberComparison_map φ
      (coefficientEvaluationAtVertexHom qcPoint.{u} qcPointZero.{u}) v
    have hF := congrArg (· ≫ pullback.fst (evaluationFibration p).hom.hom b) hNat
    dsimp only [a, b, coherentFirstFiberMap] at hF ⊢
    have hPull : ((Over.pullback b).map
        ((coherentUnstraighteningFunctor φ).map
          (coefficientEvaluationAtVertexHom qcPoint.{u} qcPointZero.{u}))).left ≫
        pullback.fst (evaluationFibration p).hom.hom b =
      pullback.fst (coherentRepresentableUnstraightening φ (coefficientObject qcPoint.{u})).hom b ≫
        ((coherentMarkedUnstraighteningFunctor φ).map
          (coefficientEvaluationAtVertex qcPoint.{u} qcPointZero.{u})).left.hom :=
      pullback.lift_fst _ _ _
    rw [Category.assoc, hPull] at hF
    exact hF.trans (Category.assoc _ _ _)
  have hPBMap : ((Over.pullback (MarkedSSet.sharp.map b)).map
      ((cartesianClassifierPullbackIso p).inv ≫ cartesianClassifierTransport p Z hZ hp)).left.hom ≫
      (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom =
      (pullback.fst (evaluationFibration p).hom (MarkedSSet.sharp.map b)).hom ≫
      (cartesianClassifierPullbackIso p).inv.left.hom ≫
      (cartesianClassifierTransport p Z hZ hp).left.hom := by
    have hM : ((Over.pullback (MarkedSSet.sharp.map b)).map
        ((cartesianClassifierPullbackIso p).inv ≫ cartesianClassifierTransport p Z hZ hp)).left ≫
        pullback.fst Z.hom (MarkedSSet.sharp.map b) =
        pullback.fst (evaluationFibration p).hom (MarkedSSet.sharp.map b) ≫
        ((cartesianClassifierPullbackIso p).inv ≫ cartesianClassifierTransport p Z hZ hp).left :=
      pullback.lift_fst _ _ _
    simpa only [MarkedSSet.comp_hom, Over.comp_left, Category.assoc] using congrArg MarkedSSet.Hom.hom hM
  have hVTE_fst : valueToEvaluationVertexFiber p v ≫
      (pullback.fst (evaluationFibration p).hom (MarkedSSet.sharp.map b)).hom =
      coherentUnstraighteningFunctorFiberComparison φ ambientMarkedEvaluation.{u + 1}.diagram v ≫
      pullback.fst (evaluationFibration p).hom.hom b :=
    valueToEvaluationVertexFiber_total p v
  have hEvCong : eqToHom (by rw [hLab0]; rfl) ≫
      SimplicialPresheafDiagram.component
        (coefficientEvaluationAtVertexHom qcPoint.{u} qcPointZero.{u})
        (coherentUnstraighteningLabel φ v) =
      evalPointHom C_v ≫ eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦
        catInfinity.lift a.unop) hLab0.symm) := by
    have hGen : ∀ {x : ambientOppositeQuasicategories.{u + 1}} (hx : x = op C_v),
        eqToHom (by rw [hx]; rfl) ≫
          SimplicialPresheafDiagram.component
            (coefficientEvaluationAtVertexHom qcPoint.{u} qcPointZero.{u}) x =
        evalPointHom C_v ≫ eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦
          catInfinity.lift a.unop) hx.symm) := by
      rintro _ rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact coefficientEvaluationAtVertexHom_component_eq_evalPointHom C_v
    exact hGen hLab0
  have hChain :
      (eqToHom (by rw [hLab0]; rfl) : (qcPoint.{u} ⟶[SSet.{u + 2}] C_v) ⟶
          (coherentUnstraighteningLabel φ v ⟶[SSet.{u + 2}] a)) ≫
        coherentUnstraighteningFiberComparison φ a v ≫
        pullback.fst (coherentUnstraightening φ a).hom b ≫
        (coherentRepresentableUnstraighteningIso φ a).inv.left ≫
        ((coherentMarkedUnstraighteningFunctor φ).map
          (coefficientEvaluationAtVertex qcPoint.{u} qcPointZero.{u})).left.hom ≫
        (cartesianClassifierPullbackIso p).inv.left.hom ≫
        (cartesianClassifierTransport p Z hZ hp).left.hom =
      evalPointHom C_v ≫ d_v ≫ (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom := by
    calc (eqToHom (by rw [hLab0]; rfl) : (qcPoint.{u} ⟶[SSet.{u + 2}] C_v) ⟶
            (coherentUnstraighteningLabel φ v ⟶[SSet.{u + 2}] a)) ≫
          coherentUnstraighteningFiberComparison φ a v ≫
          pullback.fst (coherentUnstraightening φ a).hom b ≫
          (coherentRepresentableUnstraighteningIso φ a).inv.left ≫
          ((coherentMarkedUnstraighteningFunctor φ).map
            (coefficientEvaluationAtVertex qcPoint.{u} qcPointZero.{u})).left.hom ≫
          (cartesianClassifierPullbackIso p).inv.left.hom ≫
          (cartesianClassifierTransport p Z hZ hp).left.hom
      _ = (eqToHom (by rw [hLab0]; rfl) : (qcPoint.{u} ⟶[SSet.{u + 2}] C_v) ⟶
            (coherentUnstraighteningLabel φ v ⟶[SSet.{u + 2}] a)) ≫
          (coherentUnstraighteningFiberComparison φ a v ≫
            pullback.fst (coherentUnstraightening φ a).hom b ≫
            (coherentRepresentableUnstraighteningIso φ a).inv.left) ≫
          ((coherentMarkedUnstraighteningFunctor φ).map
            (coefficientEvaluationAtVertex qcPoint.{u} qcPointZero.{u})).left.hom ≫
          (cartesianClassifierPullbackIso p).inv.left.hom ≫
          (cartesianClassifierTransport p Z hZ hp).left.hom := by
            simp only [Category.assoc]
      _ = (eqToHom (by rw [hLab0]; rfl) : (qcPoint.{u} ⟶[SSet.{u + 2}] C_v) ⟶
            (coherentUnstraighteningLabel φ v ⟶[SSet.{u + 2}] a)) ≫
          (coherentUnstraighteningFunctorFiberComparison φ (coefficientRepresentable qcPoint.{u}) v ≫
            pullback.fst (coherentRepresentableUnstraightening φ a).hom b ≫
            ((coherentMarkedUnstraighteningFunctor φ).map
              (coefficientEvaluationAtVertex qcPoint.{u} qcPointZero.{u})).left.hom) ≫
          (cartesianClassifierPullbackIso p).inv.left.hom ≫
          (cartesianClassifierTransport p Z hZ hp).left.hom := by
            rw [hRepInv]; simp only [Category.assoc]
      _ = ((eqToHom (by rw [hLab0]; rfl) : (qcPoint.{u} ⟶[SSet.{u + 2}] C_v) ⟶
            (coherentUnstraighteningLabel φ v ⟶[SSet.{u + 2}] a)) ≫
          SimplicialPresheafDiagram.component
            (coefficientEvaluationAtVertexHom qcPoint.{u} qcPointZero.{u})
            (coherentUnstraighteningLabel φ v)) ≫
          (coherentUnstraighteningFunctorFiberComparison φ ambientMarkedEvaluation.{u + 1}.diagram v ≫
            pullback.fst (evaluationFibration p).hom.hom b) ≫
          (cartesianClassifierPullbackIso p).inv.left.hom ≫
          (cartesianClassifierTransport p Z hZ hp).left.hom := by
            rw [hNatFib]; simp only [Category.assoc]
      _ = (evalPointHom C_v ≫ eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦
            catInfinity.lift a.unop) hLab0.symm)) ≫
          valueToEvaluationVertexFiber p v ≫
          ((pullback.fst (evaluationFibration p).hom (MarkedSSet.sharp.map b)).hom ≫
            (cartesianClassifierPullbackIso p).inv.left.hom ≫
            (cartesianClassifierTransport p Z hZ hp).left.hom) := by
            rw [hEvCong, ← hVTE_fst]; simp only [Category.assoc]
      _ = evalPointHom C_v ≫ d_v ≫ (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom := by
            rw [← hPBMap]; dsimp only [d_v, dFib, b]; simp only [Category.assoc]
  rw [← SSet.yonedaEquiv_symm_comp]
  calc SSet.yonedaEquiv.symm e_u ≫
        (eqToHom (by rw [hLab0]; rfl) : (qcPoint.{u} ⟶[SSet.{u + 2}] C_v) ⟶
          (coherentUnstraighteningLabel φ v ⟶[SSet.{u + 2}] a)) ≫
        coherentUnstraighteningFiberComparison φ a v ≫
        pullback.fst (coherentUnstraightening φ a).hom b ≫
        (coherentRepresentableUnstraighteningIso φ a).inv.left ≫
        ((coherentMarkedUnstraighteningFunctor φ).map
          (coefficientEvaluationAtVertex qcPoint.{u} qcPointZero.{u})).left.hom ≫
        (cartesianClassifierPullbackIso p).inv.left.hom ≫
        (cartesianClassifierTransport p Z hZ hp).left.hom
    _ = SSet.yonedaEquiv.symm e_u ≫ evalPointHom C_v ≫ d_v ≫
          (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom :=
          congrArg (SSet.yonedaEquiv.symm e_u ≫ ·) hChain
    _ = (SSet.yonedaEquiv.symm e_u ≫ evalPointHom C_v) ≫ d_v ≫
          (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom := by simp only [Category.assoc]

end HypothesisAndFiberEval

/-! ### Section 7d-2: `preAmb` on degenerate 1-simplices and `H_D(x_D0) = hd₀` -/

section HDComputation

/-- Helper: any 1-simplex in a quasicategory whose underlying edge is `(Edge.id z).edge`
represents an equality morphism `eqToHom` (and in particular `𝟙` when endpoints coincide). -/
private theorem homMk_eq_id_of_edge_id {X : SSet.{v}} [X.Quasicategory]
    {x y z : X _⦋0⦌} (k : Edge x y) (hk : k.edge = (Edge.id z).edge) :
    homMk k = eqToHom (by
      have h1 : x = z := by rw [← k.src_eq, hk]; exact (Edge.id z).src_eq
      rw [h1]) ≫ eqToHom (by
      have h2 : y = z := by rw [← k.tgt_eq, hk]; exact (Edge.id z).tgt_eq
      rw [h2]) := by
  have hx : x = z := by rw [← k.src_eq, hk]; exact (Edge.id z).src_eq
  have hy : y = z := by rw [← k.tgt_eq, hk]; exact (Edge.id z).tgt_eq
  subst hx; subst hy
  obtain rfl := Edge.ext hk
  simp [HomotopyCategory.homMk_id]

/-- Helper: boundary-1 glue `∂Δ[1] ⟶ X` from two vertices `x₀, x₁ : X _⦋0⦌`, used to lift edges
with prescribed endpoints along a trivial Kan fibration. -/
private theorem exists_edge_lift_of_trivialKanFibrations {E B : SSet.{v}} {p : E ⟶ B}
    (hp : trivialKanFibrations p) (e : (Δ[1] : SSet.{v}) ⟶ B)
    (x₀ x₁ : E _⦋0⦌)
    (hx₀ : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const (p.app (op ⦋0⦌) x₀))
    (hx₁ : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const (p.app (op ⦋0⦌) x₁)) :
    ∃ l : (Δ[1] : SSet.{v}) ⟶ E,
      stdSimplex.δ (1 : Fin 2) ≫ l = SSet.const x₀ ∧
      stdSimplex.δ (0 : Fin 2) ≫ l = SSet.const x₁ ∧
      l ≫ p = e := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp
  let s : (∂Δ[1] : SSet.{v}) ⟶ E :=
    { app := fun d ↦ TypeCat.ofHom fun u ↦
        E.map ((Opposite.unop d).const ⦋0⦌ 0).op
          (if stdSimplex.objEquiv u.1 (0 : Fin ((Opposite.unop d).len + 1)) = 0 then x₀ else x₁)
      naturality := fun d₁ d₂ f ↦ by
        ext ⟨u, hu⟩
        have hConst : ∀ i j : Fin ((Opposite.unop d₁).len + 1),
            stdSimplex.objEquiv u i = stdSimplex.objEquiv u j := by
          intro i j
          obtain ⟨k, hk⟩ := (SSet.mem_boundary_iff_notMem_range u).1 hu
          have hNotK : ∀ m, stdSimplex.objEquiv u m ≠ k := fun m hm ↦ hk ⟨m, hm⟩
          have hi := hNotK i; have hj := hNotK j
          have hfin : ∀ a b c : Fin 2, a ≠ c → b ≠ c → a = b := by decide
          exact hfin _ _ k hi hj
        have hEq : stdSimplex.objEquiv ((Δ[1] : SSet.{v}).map f u) 0 = stdSimplex.objEquiv u 0 :=
          hConst (f.unop.toOrderHom 0) 0
        change E.map ((Opposite.unop d₂).const ⦋0⦌ 0).op
            (if stdSimplex.objEquiv ((Δ[1] : SSet.{v}).map f u) 0 = 0 then x₀ else x₁) =
          E.map f (E.map ((Opposite.unop d₁).const ⦋0⦌ 0).op
            (if stdSimplex.objEquiv u 0 = 0 then x₀ else x₁))
        rw [hEq]
        have hMap : E.map ((Opposite.unop d₁).const ⦋0⦌ 0).op ≫ E.map f =
            E.map ((Opposite.unop d₂).const ⦋0⦌ 0).op := by
          rw [← E.map_comp]; congr 1
        exact (ConcreteCategory.congr_hom hMap _).symm }
  have hs_1 : SSet.boundary.ι (1 : Fin 2) ≫ s = SSet.const x₀ := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    change E.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      (if stdSimplex.objEquiv (SSet.yonedaEquiv (SSet.boundary.ι (1 : Fin 2))).1 0 = 0 then x₀ else x₁) = x₀
    have h0 : stdSimplex.objEquiv (SSet.yonedaEquiv (SSet.boundary.ι.{v} (1 : Fin 2))).1 0 = 0 := rfl
    rw [h0]; simp only [↓reduceIte]
    have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by decide
    rw [hid, op_id, E.map_id]; rfl
  have hs_0 : SSet.boundary.ι (0 : Fin 2) ≫ s = SSet.const x₁ := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    change E.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      (if stdSimplex.objEquiv (SSet.yonedaEquiv (SSet.boundary.ι (0 : Fin 2))).1 0 = 0 then x₀ else x₁) = x₁
    have h1 : stdSimplex.objEquiv (SSet.yonedaEquiv (SSet.boundary.ι.{v} (0 : Fin 2))).1 0 = 1 := rfl
    rw [h1]; simp only [one_ne_zero, ↓reduceIte]
    have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by decide
    rw [hid, op_id, E.map_id]; rfl
  have hSq : CommSq s (boundary 1).ι p e := ⟨by
    apply SSet.boundary.hom_ext; intro i; fin_cases i
    · change (SSet.boundary.ι (0 : Fin 2) ≫ s) ≫ p = SSet.boundary.ι (0 : Fin 2) ≫ (boundary 1).ι ≫ e
      rw [hs_0, SSet.const_comp, ← Category.assoc, SSet.boundary.ι_ι, hx₁]
    · change (SSet.boundary.ι (1 : Fin 2) ≫ s) ≫ p = SSet.boundary.ι (1 : Fin 2) ≫ (boundary 1).ι ≫ e
      rw [hs_1, SSet.const_comp, ← Category.assoc, SSet.boundary.ι_ι, hx₀]⟩
  obtain ⟨l⟩ := ((hp (boundary 1).ι inferInstance).sq_hasLift hSq).exists_lift
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [← SSet.boundary.ι_ι (1 : Fin 2), Category.assoc, l.fac_left, hs_1]
  · rw [← SSet.boundary.ι_ι (0 : Fin 2), Category.assoc, l.fac_left, hs_0]

/-- Opposite of a 2-simplex in `ambientOppositeCatInfinity` as a 2-simplex in `largeCatInfinity`. -/
private abbrev opTwoSimplex (τ_amb : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :
    (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
  SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
    (SSet.yonedaEquiv τ_amb)))

/-- Opposite of a 3-simplex in `ambientOppositeCatInfinity` as a 3-simplex in `largeCatInfinity`. -/
private abbrev opThreeSimplex (σ_amb : (Δ[3] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :
    (Δ[3] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
  SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋3⦌))
    (SSet.yonedaEquiv σ_amb)))

/-- Face compatibility of `opThreeSimplex` with `opTwoSimplex`: `δ k ≫ opThreeSimplex σ = opTwoSimplex (δ k.rev ≫ σ)`. -/
private theorem opThreeSimplex_face (σ_amb : (Δ[3] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (k : Fin 4) :
    stdSimplex.δ k ≫ opThreeSimplex σ_amb = opTwoSimplex (stdSimplex.δ k.rev ≫ σ_amb) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, stdSimplex_δ_eq_map, ← SSet.yonedaEquiv_naturality]
  dsimp only [opThreeSimplex]; rw [Equiv.apply_symm_apply]
  have hRevδ : SimplexCategory.rev.map (SimplexCategory.δ k.rev) = SimplexCategory.δ k := by
    ext j; fin_cases k <;> fin_cases j <;> rfl
  have hRev : (largeCatInfinity.{u}).map (SimplexCategory.δ k).op
      (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋3⦌)) (SSet.yonedaEquiv σ_amb))) =
      opObjEquiv ((largeCatInfinity.{u}).op.map (SimplexCategory.δ k.rev).op
        ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋3⦌)) (SSet.yonedaEquiv σ_amb))) := by
    change (largeCatInfinity.{u}).map (SimplexCategory.δ k).op _ =
      (largeCatInfinity.{u}).map (SimplexCategory.rev.map (SimplexCategory.δ k.rev)).op _
    rw [hRevδ]; rfl
  rw [hRev, ← catInfinity.oppositeIso.{u + 1}.inv.naturality_apply (SimplexCategory.δ k.rev).op]
  congr 2
  exact SSet.yonedaEquiv_naturality (SimplexCategory.δ k.rev) σ_amb

/-- Reversal of degeneracy `σ 0` / `σ 1` under `opTwoSimplex`:
`opTwoSimplex (stdSimplex.σ 0 ≫ e) = stdSimplex.σ 1 ≫ op(e)` and
`opTwoSimplex (stdSimplex.σ 1 ≫ e) = stdSimplex.σ 0 ≫ op(e)`. -/
private theorem opTwoSimplex_σ (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (i : Fin 2) :
    opTwoSimplex (stdSimplex.σ i ≫ e) =
      stdSimplex.σ i.rev ≫ SSet.yonedaEquiv.symm
        (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋1⦌)) (SSet.yonedaEquiv e))) := by
  apply SSet.yonedaEquiv.injective
  dsimp only [opTwoSimplex]
  rw [Equiv.apply_symm_apply, stdSimplex_σ_eq_map, ← SSet.yonedaEquiv_naturality,
    stdSimplex_σ_eq_map, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
  have hRevσ : SimplexCategory.rev.map (SimplexCategory.σ i) = SimplexCategory.σ i.rev := by
    ext j; fin_cases i <;> fin_cases j <;> rfl
  have hRev : (largeCatInfinity.{u}).map (SimplexCategory.σ i.rev).op
      (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋1⦌)) (SSet.yonedaEquiv e))) =
      opObjEquiv ((largeCatInfinity.{u}).op.map (SimplexCategory.σ i).op
        ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋1⦌)) (SSet.yonedaEquiv e))) := by
    change (largeCatInfinity.{u}).map (SimplexCategory.σ i.rev).op _ =
      (largeCatInfinity.{u}).map (SimplexCategory.rev.map (SimplexCategory.σ i)).op _
    rw [hRevσ]; rfl
  rw [hRev, ← catInfinity.oppositeIso.{u + 1}.inv.naturality_apply (SimplexCategory.σ i).op]

/-- Vertex extraction for `opTwoSimplex`: vertex `k` of `opTwoSimplex τ_amb` is `(τ_amb(k.rev)).unop`. -/
private theorem opTwoSimplex_obj (τ_amb : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (k : Fin 3) :
    (SSet.yonedaEquiv (opTwoSimplex τ_amb)).obj (thickObj 2 k) =
      ((SSet.yonedaEquiv τ_amb).obj (thickObj 2 k.rev)).unop := by
  have hInv := ConcreteCategory.congr_hom (NatTrans.congr_app
    catInfinity.oppositeIso.{u + 1}.inv_hom_id (op ⦋2⦌)) (SSet.yonedaEquiv τ_amb)
  have hApp := congrArg (fun F : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶
      ambientOppositeQuasicategories.{u + 1} ↦ (F.obj (thickObj 2 k.rev)).unop) hInv
  refine Eq.trans ?_ hApp
  dsimp only [opTwoSimplex]; rw [Equiv.apply_symm_apply]
  fin_cases k <;> rfl

/-- Vertex extraction for `opThreeSimplex`: vertex `k` of `opThreeSimplex σ_amb` is `(σ_amb(k.rev)).unop`. -/
private theorem opThreeSimplex_obj (σ_amb : (Δ[3] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (k : Fin 4) :
    (SSet.yonedaEquiv (opThreeSimplex σ_amb)).obj (thickObj 3 k) =
      ((SSet.yonedaEquiv σ_amb).obj (thickObj 3 k.rev)).unop := by
  have hInv := ConcreteCategory.congr_hom (NatTrans.congr_app
    catInfinity.oppositeIso.{u + 1}.inv_hom_id (op ⦋3⦌)) (SSet.yonedaEquiv σ_amb)
  have hApp := congrArg (fun F : cosimplicialThickening.{u + 2}.obj ⦋3⦌ ⟶
      ambientOppositeQuasicategories.{u + 1} ↦ (F.obj (thickObj 3 k.rev)).unop) hInv
  refine Eq.trans ?_ hApp
  dsimp only [opThreeSimplex]; rw [Equiv.apply_symm_apply]
  fin_cases k <;> rfl

/-- Evaluating a `thickObj n k` vertex of a simplex `σ : Δ[n] ⟶ ambientOppositeCatInfinity` by
precomposing with the vertex inclusion `SSet.const (stdSimplex.obj₀Equiv.symm k)`. -/
private theorem coherentNerve_obj_eq_of_const {n : ℕ}
    (σ : (Δ[n] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) (k : Fin (n + 1))
    (x : ambientOppositeQuasicategories.{u + 1})
    (hx : (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[n]) ≫ σ =
      SSet.const (coherentNerveVertex x)) :
    (SSet.yonedaEquiv σ).obj (thickObj n k) = x := by
  have hVert := congrArg (fun f : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} ↦
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1} (SSet.yonedaEquiv f)) hx
  rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at hVert
  refine Eq.trans ?_ hVert
  have hMap : (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[n]) =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k) := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply stdSimplex.obj₀Equiv.injective; rfl
  rw [coherentNerveVertexEquiv_eval, hMap, yonedaEquiv_stdSimplex_map_comp_nerve]; rfl

private def preAmbDegenerateEdge {D : SmallQuasicategory.{u + 1}}
    (p₁ : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (hp₁_1 : stdSimplex.δ (0 : Fin 2) ≫ p₁ = SSet.const (coherentNerveVertex
      (show ambientOppositeQuasicategories.{u + 1} from op D))) :
    (Δ[1] : SSet.{u + 2}) ⟶ simplicialOvercategory
      (coherentUnstraighteningNervePoint (coefficientObject D)) :=
  (simplicialOvercategoryHomEquiv
    (coherentUnstraighteningNervePoint (coefficientObject D)) (Δ[1] : SSet.{u + 2})).symm
    ⟨(simplicialJoinStdIso.{u + 2} 1 0).hom ≫ stdSimplex.σ (1 : Fin 2) ≫ p₁, by
      rw [← Category.assoc, simplicialJoinStdIso_inr]
      have h0 : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫
          stdSimplex.σ (1 : Fin 2) = stdSimplex.δ (0 : Fin 2) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [← Category.assoc, h0, hp₁_1]⟩

set_option maxHeartbeats 1200000 in
/-- **Precomposition `preAmb k` on a degenerate 1-simplex `e_1 = σ_1(p₁)` produces a degenerate 2-cell.**
For any edge `p₁ : Δ[1] ⟶ ambientOppositeCatInfinity` from `op A_src` to `op D`, lifting `p₁`
to the degenerate 2-simplex `e_1 : Δ[1] ⟶ Over(op D)` (`τ_{e_1} = σ_1 ≫ p₁`) and applying
`preAmb k : Over(op D) ⟶ Over(op C)` produces a 2-simplex `τ₂_amb` whose 2-cell in
`(op A_src ⟶[SSet] op C)` is strictly `(Edge.id _).edge`! -/
private theorem preAmb_oneSimplex_twoSimplexHomEdge_id
    {C D A_src : SmallQuasicategory.{u + 1}} (k : C.1 ⟶ D.1)
    (p₁ : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (hp₁_0 : stdSimplex.δ (1 : Fin 2) ≫ p₁ = SSet.const (coherentNerveVertex
      (show ambientOppositeQuasicategories.{u + 1} from op A_src)))
    (hp₁_1 : stdSimplex.δ (0 : Fin 2) ≫ p₁ = SSet.const (coherentNerveVertex
      (show ambientOppositeQuasicategories.{u + 1} from op D))) :
    let e_1 := preAmbDegenerateEdge p₁ hp₁_1
    let τ₂_amb : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
      (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
        (simplicialOvercategoryHomEquiv
          (coherentUnstraighteningNervePoint (coefficientObject C)) (Δ[1] : SSet.{u + 2})
          (e_1 ≫ (preAmb k).left)).val
    ((SSet.yonedaEquiv τ₂_amb).map (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌)
        thickTriangleEdge.{u + 2}.edge =
      (Edge.id (((SSet.yonedaEquiv τ₂_amb).map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
        (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge := by
  intro e_1 τ₂_amb
  let B := ambientOppositeQuasicategories.{u + 1}
  let ψ := ambientCounitLabel.{u + 1}
  let cone := coherentRelativeCone p₁ ψ
  let j₁ : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ cone :=
    (coherentRealizationStdSimplexIso.app ⦋2⦌).inv ≫
      coherentRealization.map (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
      pushout.inl (coherentRealization.map (simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0]))
        (coherentRealization.map p₁ ≫ ψ)
  have hj₁_src : j₁.obj (thickObj 2 0) = (coherentRelativeConeBase p₁ ψ).obj (op A_src) := by
    have h1 : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) ≫
        (simplicialJoinStdIso.{u + 2} 1 0).inv =
        stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0] := by
      rw [← cancel_mono (simplicialJoinStdIso.{u + 2} 1 0).hom, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.assoc, simplicialJoinStdIso_inl]
      congr 1; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    have hNat : cosimplicialThickening.map (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3)) ≫
        (coherentRealizationStdSimplexIso.app ⦋2⦌).inv =
        (coherentRealizationStdSimplexIso.app ⦋0⦌).inv ≫
          coherentRealization.map (stdSimplex.map (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3))) :=
      coherentRealizationStdSimplexIso.inv.naturality
        (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3))
    have hComp : cosimplicialThickening.map (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3)) ≫ j₁ =
        (coherentRealizationStdSimplexIso.app ⦋0⦌).inv ≫
          coherentRealization.map (stdSimplex.δ (1 : Fin 2) ≫ p₁) ≫ ψ ≫
          coherentRelativeConeBase p₁ ψ := by
      dsimp only [j₁, cone, coherentRelativeCone, coherentRelativeConeBase]
      rw [← Category.assoc, ← Category.assoc, hNat, Category.assoc, Category.assoc,
        ← Category.assoc (coherentRealization.map _), ← coherentRealization.map_comp,
        stdSimplex.map_comp, ← stdSimplex_δ_eq_map, ← stdSimplex_δ_eq_map, h1,
        coherentRealization.map_comp, Category.assoc, pushout.condition,
        coherentRealization.map_comp]
      simp only [Category.assoc]
    have hSrc := congrArg (fun F : cosimplicialThickening.obj ⦋0⦌ ⟶ cone ↦ F.obj (ordinalZero 0)) hComp
    have hGen := coherentRealizationAdjunction_generator ψ (stdSimplex.δ (1 : Fin 2) ≫ p₁)
    have hEval : ((coherentRealizationStdSimplexIso.app ⦋0⦌).inv ≫
        coherentRealization.map (stdSimplex.δ (1 : Fin 2) ≫ p₁) ≫ ψ).obj (ordinalZero 0) = op A_src := by
      have hPt : ((coherentRealizationAdjunction.homEquiv _ B) ψ).app (op ⦋0⦌)
          (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ p₁)) = coherentNerveVertex (op A_src) := by
        rw [ambientCounitLabel_homEquiv, hp₁_0, SSet.yonedaEquiv_const]; rfl
      have hV := congrArg (coherentNerveVertexEquiv B) (hGen.symm.trans hPt)
      rw [Equiv.apply_symm_apply] at hV
      exact (coherentNerveVertexEquiv_eval _).symm.trans hV
    exact hSrc.trans (congrArg (coherentRelativeConeBase p₁ ψ).obj hEval)
  have hj₁_tgt : j₁.obj (thickObj 2 2) = coherentRelativeConeApex p₁ ψ := by
    have h0 : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)) ≫
        (simplicialJoinStdIso.{u + 2} 1 0).inv =
        simplicialJoinInr (Δ[1] : SSet.{u + 2}) Δ[0] := by
      rw [← cancel_mono (simplicialJoinStdIso.{u + 2} 1 0).hom, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have hNat : cosimplicialThickening.map (SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3)) ≫
        (coherentRealizationStdSimplexIso.app ⦋2⦌).inv =
        (coherentRealizationStdSimplexIso.app ⦋0⦌).inv ≫
          coherentRealization.map (stdSimplex.map (SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3))) :=
      coherentRealizationStdSimplexIso.inv.naturality
        (SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3))
    have hComp : cosimplicialThickening.map (SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3)) ≫ j₁ =
        (coherentRealizationStdSimplexIso.app ⦋0⦌).inv ≫
          coherentRealization.map (simplicialJoinInr (Δ[1] : SSet.{u + 2}) Δ[0]) ≫
          pushout.inl _ _ := by
      dsimp only [j₁]
      rw [← Category.assoc, ← Category.assoc, hNat, Category.assoc, Category.assoc,
        ← Category.assoc (coherentRealization.map _), ← coherentRealization.map_comp,
        stdSimplex.map_comp, ← stdSimplex_δ_eq_map, ← stdSimplex_δ_eq_map, h0]
    have hTgt := congrArg (fun F : cosimplicialThickening.obj ⦋0⦌ ⟶ cone ↦ F.obj (ordinalZero 0)) hComp
    have hVtx : ((coherentRealizationStdSimplexIso.app ⦋0⦌).inv ≫
        coherentRealization.map (simplicialJoinInr (Δ[1] : SSet.{u + 2}) Δ[0])).obj (ordinalZero 0) =
        coherentConeVertex (Δ[1] : SSet.{u + 2}) := by
      have hGen := coherentRealizationAdjunction_generator (𝟙 (coherentRealization.obj
        (simplicialJoin (Δ[1] : SSet.{u + 2}) Δ[0]))) (simplicialJoinInr (Δ[1] : SSet.{u + 2}) Δ[0])
      rw [Category.comp_id] at hGen
      have hV := congrArg (coherentNerveVertexEquiv _) hGen
      have h1 : ((coherentRealizationStdSimplexIso.app ⦋0⦌).inv ≫
          coherentRealization.map (simplicialJoinInr (Δ[1] : SSet.{u + 2}) Δ[0])).obj (ordinalZero 0) =
          coherentNerveVertexEquiv _ ((coherentRealizationStdSimplexIso.app ⦋0⦌).inv ≫
            coherentRealization.map (simplicialJoinInr (Δ[1] : SSet.{u + 2}) Δ[0])) :=
        (coherentNerveVertexEquiv_eval _).symm
      refine h1.trans (hV.symm.trans ?_)
      rw [coherentNerveVertexEquiv_apply]
      have hRad := rightMappingAdjoint_vertex coherentRealizationObjectsIso coherentRealizationAdjunction
        ((coherentRealizationAdjunction.homEquiv _ _) (𝟙 (coherentRealization.obj
          (simplicialJoin (Δ[1] : SSet.{u + 2}) Δ[0]))))
        (a := SSet.yonedaEquiv (simplicialJoinInr (Δ[1] : SSet.{u + 2}) Δ[0])) rfl
      rw [Equiv.symm_apply_apply] at hRad
      exact hRad.symm
    exact hTgt.trans (congrArg (fun z ↦ (pushout.inl
      (coherentRealization.map (simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0]))
      (coherentRealization.map p₁ ≫ ψ)).obj z) hVtx)
  -- Universal extraction formula for any `A` and any `m : Over.mk p₁ ⟶ Over(op A)`:
  have hExtract : ∀ (A : SmallQuasicategory.{u + 1})
      (m : Over.mk p₁ ⟶ Over.mk (simplicialOvercategoryProjection
          (coherentUnstraighteningNervePoint (coefficientObject A)))),
      let τ_m : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
        (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          (simplicialOvercategoryHomEquiv
            (coherentUnstraighteningNervePoint (coefficientObject A)) (Δ[1] : SSet.{u + 2}) m.left).val
      ∃ (hSrc : (SSet.yonedaEquiv τ_m).obj (thickObj 2 0) = op A_src)
        (hTgt : (SSet.yonedaEquiv τ_m).obj (thickObj 2 2) = op A),
        homMap (SSet.yonedaEquiv τ_m) hSrc hTgt =
          homMap j₁ hj₁_src hj₁_tgt ≫
            SimplicialPresheafDiagram.component
              (coherentStraighteningHomEquiv ψ (Over.mk p₁) (coefficientRepresentable A)
                (m ≫ (overPointUnstraighteningIso A).hom)) (op A_src) := by
    intro A m τ_m
    let mRep := m ≫ (overPointUnstraighteningIso A).hom
    let compA := coherentRepresentableUnstraighteningComparison ψ (coefficientObject A)
    let F_m := coherentUnstraighteningHomEquiv p₁ ψ (𝟙 B) (coefficientObject A) (mRep ≫ compA)
    have hFm_comp : SimplicialPresheafDiagram.component
        (coherentStraighteningHomEquiv ψ (Over.mk p₁) (coefficientRepresentable A) mRep) (op A_src) =
        homMap F_m.val (congrArg (fun f : B ⟶ B ↦ f.obj (op A_src)) F_m.property.1) F_m.property.2 := by
      have h1 : F_m = relativeEvalMarked p₁ ψ (𝟙 B) (coefficientObject A)
          (coherentUnstraighteningHomEquiv p₁ ψ
            (SimplicialPresheaf.Correspondence.inclusion (enrichedHomPresheaf (𝟙 B) (coefficientObject A)))
            (SimplicialPresheaf.Correspondence.apex (enrichedHomPresheaf (𝟙 B) (coefficientObject A)))
            mRep) := by
        dsimp only [F_m]
        rw [coherentRepresentableUnstraighteningComparison_probe]
        exact (coherentUnstraighteningHomEquiv p₁ ψ (𝟙 B) (coefficientObject A)).apply_symm_apply _
      have hCong : ∀ {H₁ H₂ : {F : coherentRelativeCone p₁ ψ ⟶ B //
          coherentRelativeConeBase p₁ ψ ≫ F = 𝟙 B ∧
            F.obj (coherentRelativeConeApex p₁ ψ) = coefficientObject A}},
          H₁ = H₂ →
          homMap H₁.val (congrArg (fun f : B ⟶ B ↦ f.obj (op A_src)) H₁.property.1) H₁.property.2 =
          homMap H₂.val (congrArg (fun f : B ⟶ B ↦ f.obj (op A_src)) H₂.property.1) H₂.property.2 := by
        rintro _ _ rfl; rfl
      rw [hCong h1, relativeEvalMarked_forward]
      exact (coherentStraighteningHomEquiv_mk_component ψ p₁ (coefficientRepresentable A) mRep (op A_src)).symm
    have hJComp : j₁ ≫ F_m.val = SSet.yonedaEquiv τ_m := by
      have hLeg := coherentUnstraighteningHomEquiv_coneLeg p₁ ψ (𝟙 B) (coefficientObject A) (mRep ≫ compA)
      have hMapEq : (mRep ≫ compA).left ≫
          pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint (coefficientObject A)))
            ((coherentRealizationAdjunction.homEquiv _ B) (ψ ≫ 𝟙 B)) = m.left := by
        let eId : coherentUnstraightening (ψ ≫ 𝟙 B) (coefficientObject A) ≅
            coherentUnstraightening ψ (coefficientObject A) :=
          eqToIso (congrArg (fun ξ ↦ coherentUnstraightening ξ (coefficientObject A)) (Category.comp_id ψ))
        have hIso : (coherentRepresentableUnstraighteningIso ψ (coefficientObject A)).hom =
            compA ≫ eId.hom := rfl
        have hCancel : (overPointUnstraighteningIso A).hom ≫ compA ≫ eId.hom =
            (overPointToCoherentIso A).hom := by
          dsimp only [overPointUnstraighteningIso]
          rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, ← hIso, Iso.inv_hom_id, Category.comp_id]
        have hEqTo : ∀ {ξ₁ ξ₂ : coherentRealization.obj ambientOppositeCatInfinity.{u + 1} ⟶ B} (h : ξ₁ = ξ₂),
            (eqToIso (congrArg (fun ξ ↦ coherentUnstraightening ξ (coefficientObject A)) h)).hom.left ≫
              pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint (coefficientObject A)))
                ((coherentRealizationAdjunction.homEquiv _ B) ξ₂) =
            pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint (coefficientObject A)))
              ((coherentRealizationAdjunction.homEquiv _ B) ξ₁) := by
          rintro _ _ rfl; exact Category.id_comp _
        have h2 : mRep ≫ compA ≫ eId.hom = m ≫ (overPointToCoherentIso A).hom := by
          dsimp only [mRep]; rw [Category.assoc, hCancel]
        calc (mRep ≫ compA).left ≫
              pullback.fst (simplicialOvercategoryProjection
                (coherentUnstraighteningNervePoint (coefficientObject A)))
                ((coherentRealizationAdjunction.homEquiv _ B) (ψ ≫ 𝟙 B))
          _ = (mRep ≫ compA).left ≫ eId.hom.left ≫
              pullback.fst (simplicialOvercategoryProjection
                (coherentUnstraighteningNervePoint (coefficientObject A)))
                ((coherentRealizationAdjunction.homEquiv _ B) ψ) :=
              congrArg ((mRep ≫ compA).left ≫ ·) (hEqTo (Category.comp_id ψ)).symm
          _ = (mRep ≫ compA ≫ eId.hom).left ≫
              pullback.fst (simplicialOvercategoryProjection
                (coherentUnstraighteningNervePoint (coefficientObject A)))
                ((coherentRealizationAdjunction.homEquiv _ B) ψ) := by
              simp only [Over.comp_left, Category.assoc]
          _ = (m ≫ (overPointToCoherentIso A).hom).left ≫
              pullback.fst (simplicialOvercategoryProjection
                (coherentUnstraighteningNervePoint (coefficientObject A)))
                ((coherentRealizationAdjunction.homEquiv _ B) ψ) :=
              congrArg (fun f ↦ f.left ≫ pullback.fst _ _) h2
          _ = m.left ≫ (overPointToCoherentIso A).hom.left ≫
              pullback.fst (simplicialOvercategoryProjection
                (coherentUnstraighteningNervePoint (coefficientObject A)))
                ((coherentRealizationAdjunction.homEquiv _ B) ψ) := by
              simp only [Over.comp_left, Category.assoc]
          _ = m.left :=
              (congrArg (m.left ≫ ·) (overPointToCoherentIso_hom_fst A)).trans (Category.comp_id _)
      rw [hMapEq] at hLeg
      have hGen := coherentRealizationAdjunction_generator
        ((coherentRealizationAdjunction.homEquiv _ B).symm
          (simplicialOvercategoryHomEquiv
            (coherentUnstraighteningNervePoint (coefficientObject A)) (Δ[1] : SSet.{u + 2}) m.left).val)
        (simplicialJoinStdIso.{u + 2} 1 0).inv
      rw [Equiv.apply_symm_apply] at hGen
      dsimp only [j₁, τ_m]
      rw [Category.assoc, Category.assoc, hLeg, ← hGen]
      exact (SSet.yonedaEquiv_comp (simplicialJoinStdIso.{u + 2} 1 0).inv _).symm
    have hSrc : (SSet.yonedaEquiv τ_m).obj (thickObj 2 0) = op A_src := by
      rw [← hJComp]
      exact (congrArg F_m.val.obj hj₁_src).trans
        (congrArg (fun f : B ⟶ B ↦ f.obj (op A_src)) F_m.property.1)
    have hTgt : (SSet.yonedaEquiv τ_m).obj (thickObj 2 2) = op A := by
      rw [← hJComp]
      exact (congrArg F_m.val.obj hj₁_tgt).trans F_m.property.2
    refine ⟨hSrc, hTgt, ?_⟩
    rw [hFm_comp]
    exact (homMap_comp (F := j₁) (G := F_m.val) (H := SSet.yonedaEquiv τ_m) hJComp
      hj₁_src hj₁_tgt (congrArg (fun f : B ⟶ B ↦ f.obj (op A_src)) F_m.property.1) F_m.property.2
      hSrc hTgt).symm
  -- Apply `hExtract` to `m₁` (given by `e_1`) and `m₂ = m₁ ≫ preAmb k`!
  have he₁_proj : e_1 ≫ simplicialOvercategoryProjection _ = p₁ := by
    rw [simplicialOvercategoryProjection_homEquiv]
    dsimp only [e_1, preAmbDegenerateEdge]; rw [Equiv.apply_symm_apply, ← Category.assoc, simplicialJoinStdIso_inl]
    have hInl : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫
        stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 2}) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [← Category.assoc, hInl, Category.id_comp]
  let m₁ : Over.mk p₁ ⟶ Over.mk (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject D))) := Over.homMk e_1 he₁_proj
  let m₂ : Over.mk p₁ ⟶ Over.mk (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject C))) := m₁ ≫ preAmb k
  obtain ⟨hSrc1, hTgt1, hExt1⟩ := hExtract D m₁
  obtain ⟨hSrc2, hTgt2, hExt2⟩ := hExtract C m₂
  have hm_eq : m₂ ≫ (overPointUnstraighteningIso C).hom =
      m₁ ≫ (overPointUnstraighteningIso D).hom ≫
        (coherentUnstraighteningFunctor ψ).map (coefficientRepresentablePre k) := by
    dsimp only [m₂, preAmb]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl
  have hStEq : coherentStraighteningHomEquiv ψ (Over.mk p₁) (coefficientRepresentable C)
      (m₂ ≫ (overPointUnstraighteningIso C).hom) =
      coherentStraighteningHomEquiv ψ (Over.mk p₁) (coefficientRepresentable D)
        (m₁ ≫ (overPointUnstraighteningIso D).hom) ≫ coefficientRepresentablePre k := by
    rw [hm_eq, ← Category.assoc]
    exact coherentStraighteningHomEquiv_naturality_diagram ψ (Over.mk p₁)
      (m₁ ≫ (overPointUnstraighteningIso D).hom) (coefficientRepresentablePre k)
  have hCompMap : homMap (SSet.yonedaEquiv τ₂_amb) hSrc2 hTgt2 =
      homMap (SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
        (simplicialOvercategoryHomEquiv
          (coherentUnstraighteningNervePoint (coefficientObject D)) (Δ[1] : SSet.{u + 2})
          m₁.left).val)) hSrc1 hTgt1 ≫
        SimplicialPresheafDiagram.component (coefficientRepresentablePre k) (op A_src) := by
    change homMap (SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
        (simplicialOvercategoryHomEquiv
          (coherentUnstraighteningNervePoint (coefficientObject C)) (Δ[1] : SSet.{u + 2})
          m₂.left).val)) hSrc2 hTgt2 = _
    rw [hExt2, hStEq]
    change homMap j₁ hj₁_src hj₁_tgt ≫
        (SimplicialPresheafDiagram.component
          (coherentStraighteningHomEquiv ψ (Over.mk p₁) (coefficientRepresentable D)
            (m₁ ≫ (overPointUnstraighteningIso D).hom)) (op A_src) ≫
         SimplicialPresheafDiagram.component (coefficientRepresentablePre k) (op A_src)) = _
    rw [← Category.assoc, ← hExt1]
  -- On `m₁`, `τ_{m₁} = stdSimplex.σ 1 ≫ p₁`, which sends `thickTriangleEdge` to a degenerate edge!
  have hτ₁_eq : (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
      (simplicialOvercategoryHomEquiv
        (coherentUnstraighteningNervePoint (coefficientObject D)) (Δ[1] : SSet.{u + 2})
        m₁.left).val = stdSimplex.σ (1 : Fin 2) ≫ p₁ := by
    change (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
      (simplicialOvercategoryHomEquiv _ _ e_1).val = _
    dsimp only [e_1, preAmbDegenerateEdge]; rw [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
  have hDegen1 : ((SSet.yonedaEquiv (stdSimplex.σ (1 : Fin 2) ≫ p₁)).map
      (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge =
      (Edge.id (((SSet.yonedaEquiv (stdSimplex.σ (1 : Fin 2) ≫ p₁)).map
        (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
        (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge := by
    let E : cosimplicialThickening.{u + 2}.obj ⦋1⦌ ⟶ ambientOppositeQuasicategories.{u + 1} :=
      SSet.yonedaEquiv p₁
    have hH : SSet.yonedaEquiv (stdSimplex.σ (1 : Fin 2) ≫ p₁) =
        cosimplicialThickening.map (SimplexCategory.σ (1 : Fin 2)) ≫ E :=
      yonedaEquiv_stdSimplex_map_comp_nerve (SimplexCategory.σ (1 : Fin 2)) p₁
    have hMap : ((cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (1 : Fin 2))).map
        (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge =
        (Edge.id (((cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (1 : Fin 2))).map
          (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge := by
      apply nervePath_ext₁
      · rfl
      · ext ⟨t⟩; fin_cases t
        · constructor
          · intro _; exact ⟨⟨0⟩, Or.inl rfl, rfl⟩
          · intro _; exact ⟨⟨0⟩, Or.inl (Or.inl rfl), rfl⟩
        · constructor
          · intro _; exact ⟨⟨2⟩, Or.inr rfl, rfl⟩
          · intro _; exact ⟨⟨2⟩, Or.inr (Or.inr rfl), rfl⟩
    have hG : ∀ {G₁ G₂ : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ ambientOppositeQuasicategories.{u + 1}}
        (h : G₁ = G₂),
        ((G₁.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge =
          (Edge.id ((G₁.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge) →
        ((G₂.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge =
          (Edge.id ((G₂.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge) := by
      rintro _ _ rfl h; exact h
    refine hG hH.symm ?_
    change (E.map _ _).app (op ⦋1⦌)
      (((cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (1 : Fin 2))).map
        (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge) = _
    rw [hMap]
    exact congrArg Edge.edge (Edge.map_id _ _)
  -- Transport `hDegen1` through `hτ₁_eq`, `hCompMap`, and `homMap`!
  have hHM1 : (homMap (SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
      (simplicialOvercategoryHomEquiv
        (coherentUnstraighteningNervePoint (coefficientObject D)) (Δ[1] : SSet.{u + 2})
        m₁.left).val)) hSrc1 hTgt1).app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge =
      (Edge.id ((homMap (SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
      (simplicialOvercategoryHomEquiv
        (coherentUnstraighteningNervePoint (coefficientObject D)) (Δ[1] : SSet.{u + 2})
        m₁.left).val)) hSrc1 hTgt1).app (op ⦋0⦌)
        (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge := by
    have hCong : ∀ {σ₁ σ₂ : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}} (hσ : σ₁ = σ₂)
        (ha1 : (SSet.yonedaEquiv σ₁).obj (thickObj 2 0) = op A_src)
        (hb1 : (SSet.yonedaEquiv σ₁).obj (thickObj 2 2) = op D),
        ((SSet.yonedaEquiv σ₂).map (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌)
            thickTriangleEdge.{u + 2}.edge =
          (Edge.id (((SSet.yonedaEquiv σ₂).map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge →
        (homMap (SSet.yonedaEquiv σ₁) ha1 hb1).app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge =
          (Edge.id ((homMap (SSet.yonedaEquiv σ₁) ha1 hb1).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge := by
      rintro σ _ rfl ha1 hb1 hId
      dsimp only [homMap]
      let eqM : ((SSet.yonedaEquiv σ).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
          (SSet.yonedaEquiv σ).obj (thickObj 2 2)) ⟶ (op A_src ⟶[SSet.{u + 2}] op D) :=
        eqToHom (by rw [ha1, hb1])
      change eqM.app (op ⦋1⦌) (((SSet.yonedaEquiv σ).map (thickObj 2 0) (thickObj 2 2)).app
        (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge) = _
      rw [hId]
      exact congrArg Edge.edge (Edge.map_id _ eqM)
    exact hCong hτ₁_eq hSrc1 hTgt1 hDegen1
  have hHM2 : (homMap (SSet.yonedaEquiv τ₂_amb) hSrc2 hTgt2).app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge =
      (Edge.id ((homMap (SSet.yonedaEquiv τ₂_amb) hSrc2 hTgt2).app (op ⦋0⦌)
        (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge := by
    rw [hCompMap]
    let compK := SimplicialPresheafDiagram.component (coefficientRepresentablePre k) (op A_src)
    change compK.app (op ⦋1⦌) ((homMap _ hSrc1 hTgt1).app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge) = _
    rw [hHM1]
    exact congrArg Edge.edge (Edge.map_id _ compK)
  -- Strip the outer `eqToHom` from `homMap`:
  have hUnwrap : ∀ {X Y : SSet.{u + 2}} (hXY : X = Y)
      (f : (thickObj.{u + 2} 2 0 ⟶[SSet.{u + 2}] thickObj 2 2) ⟶ X),
      (f ≫ eqToHom hXY).app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge =
        (Edge.id ((f ≫ eqToHom hXY).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge →
      f.app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge =
        (Edge.id (f.app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge := by
    rintro X _ rfl f h; simp only [eqToHom_refl, Category.comp_id] at h; exact h
  exact hUnwrap _ _ hHM2

/-- Any edge in `catInfinity.lift qcArrow` with equal source and target represents `𝟙 _` in
`HomotopyCategory (catInfinity.lift qcArrow)`, because `qcArrow = Δ[1]` is thin (the nerve of `Fin 2`). -/
private theorem homMk_eq_id_of_qcArrow_endomorphism
    {x : (catInfinity.lift qcArrow.{u}) _⦋0⦌} (e : Edge x x) :
    homMk e = 𝟙 (HomotopyCategory.mk x) := by
  have hEdge : e.edge = (Edge.id x).edge := by
    rcases x with ⟨x⟩; rcases e with ⟨⟨e⟩, hsrc, htgt⟩
    apply ULift.ext; apply stdSimplex.ext; intro j
    have h0 : stdSimplex.objEquiv e (0 : Fin 2) = stdSimplex.obj₀Equiv x := by
      have := congrArg (fun z : (catInfinity.lift qcArrow.{u}) _⦋0⦌ ↦ stdSimplex.obj₀Equiv z.down) hsrc
      exact this
    have h1 : stdSimplex.objEquiv e (1 : Fin 2) = stdSimplex.obj₀Equiv x := by
      have := congrArg (fun z : (catInfinity.lift qcArrow.{u}) _⦋0⦌ ↦ stdSimplex.obj₀Equiv z.down) htgt
      exact this
    fin_cases j
    · exact h0
    · exact h1
  have hEq : e = Edge.id x := Edge.ext hEdge
  rw [hEq, HomotopyCategory.homMk_id]

/-- Any isomorphism edge in `catInfinity.lift qcArrow` is degenerate (`Edge.id`). -/
private theorem edge_eq_id_of_isIso_qcArrow
    {C : SmallQuasicategory.{u + 1}} (hC : C = qcArrow.{u})
    {e1 : (catInfinity.lift C) _⦋1⦌}
    (hIso : IsIso (homMk (Edge.mk' e1))) :
    e1 = (Edge.id ((catInfinity.lift C).δ (1 : Fin 2) e1)).edge := by
  subst hC
  have : (catInfinity.lift qcArrow.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  rcases e1 with ⟨e1⟩
  apply ULift.ext; apply stdSimplex.ext; intro j
  have hLe : stdSimplex.objEquiv e1 0 ≤ stdSimplex.objEquiv e1 1 :=
    (stdSimplex.objEquiv e1).toOrderHom.monotone (by decide)
  obtain ⟨eInv, _⟩ := exists_homMk_eq (inv (homMk (Edge.mk' (X := catInfinity.lift qcArrow.{u}) (ULift.up e1))))
  have hRev : stdSimplex.objEquiv eInv.edge.down 0 ≤ stdSimplex.objEquiv eInv.edge.down 1 :=
    (stdSimplex.objEquiv eInv.edge.down).toOrderHom.monotone (by decide)
  have hS : stdSimplex.objEquiv eInv.edge.down 0 = stdSimplex.objEquiv e1 1 :=
    congrArg (fun z : (catInfinity.lift qcArrow.{u}) _⦋0⦌ ↦ stdSimplex.obj₀Equiv z.down) eInv.src_eq
  have hT : stdSimplex.objEquiv eInv.edge.down 1 = stdSimplex.objEquiv e1 0 :=
    congrArg (fun z : (catInfinity.lift qcArrow.{u}) _⦋0⦌ ↦ stdSimplex.obj₀Equiv z.down) eInv.tgt_eq
  rw [hS, hT] at hRev
  have hEq01 : stdSimplex.objEquiv e1 0 = stdSimplex.objEquiv e1 1 := le_antisymm hLe hRev
  fin_cases j
  · rfl
  · exact hEq01.symm

set_option maxHeartbeats 400000 in
/-- From a 3-simplex `σ : Δ[3] ⟶ largeCatInfinity` with `σ(0) = qcPoint`, `σ(3) = C_U`,
whose `δ 0` face has trivial 2-cell (`Edge.id`) and whose `δ 3` face either has trivial 2-cell
or lands in `qcArrow`, the evaluated 2-cells of `δ 2 ≫ σ` and `δ 1 ≫ σ` coincide in
`Ho(catInfinity.lift C_U)`. -/
private theorem threeSimplex_square_eq_of_triv
    {C_U : SmallQuasicategory.{u + 1}}
    (σ : (Δ[3] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (h0 : (SSet.yonedaEquiv σ).obj (thickObj 3 0) = qcPoint.{u})
    (h3 : (SSet.yonedaEquiv σ).obj (thickObj 3 3) = C_U)
    (hδ0_id : ∃ v₀, (twoSimplexHomEdge (stdSimplex.δ (0 : Fin 4) ≫ σ)).edge = (Edge.id v₀).edge)
    (hδ3_triv : (∃ v₃, (twoSimplexHomEdge (stdSimplex.δ (3 : Fin 4) ≫ σ)).edge = (Edge.id v₃).edge) ∨
      (SSet.yonedaEquiv σ).obj (thickObj 3 2) = qcArrow.{u}) :
    let hFace (k : Fin 4) := yonedaEquiv_stdSimplex_map_comp_nerve (SimplexCategory.δ k) σ
    let x2 := (evalPointHom C_U).app (op ⦋1⦌) (twoSimplexHomEdge1 (stdSimplex.δ (2 : Fin 4) ≫ σ)
      (by rw [stdSimplex_δ_eq_map, hFace 2]; exact h0) (by rw [stdSimplex_δ_eq_map, hFace 2]; exact h3))
    let x1 := (evalPointHom C_U).app (op ⦋1⦌) (twoSimplexHomEdge1 (stdSimplex.δ (1 : Fin 4) ≫ σ)
      (by rw [stdSimplex_δ_eq_map, hFace 1]; exact h0) (by rw [stdSimplex_δ_eq_map, hFace 1]; exact h3))
    ∃ (u v : (catInfinity.lift C_U) _⦋0⦌) (e2 e1 : Edge u v),
      e2.edge = x2 ∧ e1.edge = x1 ∧ homMk e2 = homMk e1 := by
  intro hFace x2 x1
  obtain ⟨ha₂, ha₀, ha₁, ha₃, hha₂, hha₀, hha₁, hha₃, hSq⟩ :=
    catInfinity_threeSimplex_square_evalPoint σ h0
  have hMapId : ∀ {A B : SSet.{u + 2}} (f : A ⟶ B) {e : A _⦋1⦌} {w : A _⦋0⦌},
      e = (Edge.id w).edge → ∃ z, f.app (op ⦋1⦌) e = (Edge.id z).edge := by
    rintro _ _ f _ _ h
    exact ⟨f.app (op ⦋0⦌) _, by rw [h]; exact congrArg Edge.edge (Edge.map_id _ f)⟩
  have hha₀_edge : ∃ z₀, ha₀.edge = (Edge.id z₀).edge := by
    rcases hδ0_id with ⟨v₀, hv₀⟩
    have h0_0 : (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 4) ≫ σ)).obj (thickObj 2 0) =
        (SSet.yonedaEquiv σ).obj (thickObj 3 1) := by rw [stdSimplex_δ_eq_map, hFace 0]; rfl
    have h2_0 : (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 4) ≫ σ)).obj (thickObj 2 2) =
        (SSet.yonedaEquiv σ).obj (thickObj 3 3) := by rw [stdSimplex_δ_eq_map, hFace 0]; rfl
    obtain ⟨w₀, hw₀⟩ := hMapId (eqToHom (by rw [h0_0, h2_0])) hv₀
    obtain ⟨z₀, hz₀⟩ := hMapId _ hw₀
    exact ⟨z₀, hha₀.trans hz₀⟩
  have hha₃_edge : ∃ z₃, ha₃.edge = (Edge.id z₃).edge := by
    let C₂ := (SSet.yonedaEquiv σ).obj (thickObj 3 2)
    have h0_3 : (SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ σ)).obj (thickObj 2 0) = qcPoint.{u} := by
      rw [stdSimplex_δ_eq_map, hFace 3]; exact h0
    have h2_3 : (SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ σ)).obj (thickObj 2 2) = C₂ := by
      rw [stdSimplex_δ_eq_map, hFace 3]; rfl
    rcases hδ3_triv with ⟨v₃, hv₃⟩ | hQ3
    · obtain ⟨w₃, hw₃⟩ := hMapId (eqToHom (by rw [h0_3, h2_3])) hv₃
      obtain ⟨z₃, hz₃⟩ := hMapId _ hw₃
      exact ⟨z₃, hha₃.trans hz₃⟩
    · let e_hom := twoSimplexHomEdge1 (stdSimplex.δ (3 : Fin 4) ≫ σ) h0_3 h2_3
      have : (qcPoint.{u} ⟶[SSet.{u + 2}] C₂).KanComplex := inferInstance
      have hK : IsIso (homMk (Edge.mk' e_hom)) := isIso_homMk_of_kanComplex e_hom
      have hIso3 : IsIso (homMk (Edge.mk' ((evalPointHom C₂).app (op ⦋1⦌) e_hom))) :=
        isIso_homMk_of_edge_eq ((Edge.mk' e_hom).map (evalPointHom C₂)) _ rfl
          ((mapHomotopyCategory (evalPointHom C₂)).map_isIso (homMk (Edge.mk' e_hom)))
      have hIdC2 := edge_eq_id_of_isIso_qcArrow hQ3 hIso3
      obtain ⟨z₃, hz₃⟩ := hMapId ((SSet.uliftFunctor.{u + 2, u + 1}).map _) hIdC2
      exact ⟨z₃, hha₃.trans hz₃⟩
  -- Collapse `ha₀` and `ha₃` in `hSq` using a clean generic lemma on `Edge`:
  have hCollapse : ∀ {X : SSet.{u + 2}} [X.Quasicategory] {a b c d : X _⦋0⦌}
      (k2 : Edge a b) (k0 : Edge b c) (k1 : Edge a d) (k3 : Edge d c),
      (∃ z0, k0.edge = (Edge.id z0).edge) →
      (∃ z3, k3.edge = (Edge.id z3).edge) →
      homMk k2 ≫ homMk k0 = homMk k1 ≫ homMk k3 →
      ∃ (hb : d = b), homMk k2 = homMk (k1.ofEq rfl hb) := by
    rintro X _ a b c d k2 k0 k1 k3 ⟨z0, h0e⟩ ⟨z3, h3e⟩ hEq
    have h0s : b = z0 := k0.src_eq.symm.trans ((congrArg (X.δ (1 : Fin 2)) h0e).trans (Edge.id z0).src_eq)
    have h0t : c = z0 := k0.tgt_eq.symm.trans ((congrArg (X.δ (0 : Fin 2)) h0e).trans (Edge.id z0).tgt_eq)
    have h3s : d = z3 := k3.src_eq.symm.trans ((congrArg (X.δ (1 : Fin 2)) h3e).trans (Edge.id z3).src_eq)
    have h3t : c = z3 := k3.tgt_eq.symm.trans ((congrArg (X.δ (0 : Fin 2)) h3e).trans (Edge.id z3).tgt_eq)
    have hbc : b = c := h0s.trans h0t.symm
    have hdc : d = c := h3s.trans h3t.symm
    subst hbc; subst hdc
    have h0eq : homMk k0 = 𝟙 _ := by
      subst h0t; obtain rfl := Edge.ext h0e; exact HomotopyCategory.homMk_id _
    have h3eq : homMk k3 = 𝟙 _ := by
      subst h3t; obtain rfl := Edge.ext h3e; exact HomotopyCategory.homMk_id _
    rw [h0eq, h3eq, Category.comp_id, Category.comp_id] at hEq
    exact ⟨rfl, hEq⟩
  obtain ⟨hTgtEq, hSq'⟩ := hCollapse ha₂ ha₀ ha₁ ha₃ hha₀_edge hha₃_edge hSq
  have hCast : ∀ {X : SmallQuasicategory.{u + 1}} (hX : X = C_U)
      {a b : (catInfinity.lift X) _⦋0⦌}
      (k2 k1 : Edge a b),
      homMk k2 = homMk k1 →
      ∃ (u v : (catInfinity.lift C_U) _⦋0⦌) (e2 e1 : Edge u v),
        e2.edge = (eqToHom (congrArg catInfinity.lift hX)).app (op ⦋1⦌) k2.edge ∧
        e1.edge = (eqToHom (congrArg catInfinity.lift hX)).app (op ⦋1⦌) k1.edge ∧
        homMk e2 = homMk e1 := by
    rintro _ rfl a b k2 k1 hEq
    exact ⟨a, b, k2, k1, rfl, rfl, hEq⟩
  obtain ⟨u, v, e2, e1, he2, he1, hEq⟩ := hCast h3 ha₂ (ha₁.ofEq rfl hTgtEq) hSq'
  have hEq2 : (eqToHom (congrArg catInfinity.lift h3)).app (op ⦋1⦌) ha₂.edge = x2 := by
    rw [hha₂]; dsimp only [x2]; generalize_proofs; subst h3; simp
  have hEq1 : (eqToHom (congrArg catInfinity.lift h3)).app (op ⦋1⦌) (ha₁.ofEq rfl hTgtEq).edge = x1 := by
    change (eqToHom (congrArg catInfinity.lift h3)).app (op ⦋1⦌) ha₁.edge = x1
    rw [hha₁]; dsimp only [x1]; generalize_proofs; subst h3; simp
  exact ⟨u, v, e2, e1, he2.trans hEq2, he1.trans hEq1, hEq⟩

private theorem opTwoSimplex_twoSimplexHomEdge_id_of_amb
    {A B : SmallQuasicategory.{u + 1}}
    (τ : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (h0Amb : (SSet.yonedaEquiv τ).obj (thickObj 2 0) = op B)
    (h2Amb : (SSet.yonedaEquiv τ).obj (thickObj 2 2) = op A)
    (hId : ((SSet.yonedaEquiv τ).map (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌)
        thickTriangleEdge.{u + 2}.edge =
      (Edge.id (((SSet.yonedaEquiv τ).map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
        (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge) :
    ∃ v, (twoSimplexHomEdge (opTwoSimplex τ)).edge = (Edge.id v).edge := by
  have hOp := oppositeIso_twoSimplexHomEdge_eq τ h0Amb h2Amb
  have h0' : (SSet.yonedaEquiv (opTwoSimplex τ)).obj (thickObj 2 0) = A := by
    have := opTwoSimplex_obj τ 0; rw [this]; exact congrArg Opposite.unop h2Amb
  have h2' : (SSet.yonedaEquiv (opTwoSimplex τ)).obj (thickObj 2 2) = B := by
    have := opTwoSimplex_obj τ 2; rw [this]; exact congrArg Opposite.unop h0Amb
  have hUnwrap : ∀ {X Y : SSet.{u + 2}} (hXY : X = Y) (e : X _⦋1⦌) (w : Y _⦋0⦌),
      (eqToHom hXY).app (op ⦋1⦌) e = (Edge.id w).edge →
      ∃ v, e = (Edge.id v).edge := by
    rintro X _ rfl e w h; exact ⟨w, by simpa only [eqToHom_refl, NatTrans.id_app, types_id_apply] using h⟩
  have hEq : twoSimplexHomEdge1 (opTwoSimplex τ) h0' h2' =
      (Edge.id ((eqToHom (by rw [h0Amb, h2Amb]; rfl) :
        ((SSet.yonedaEquiv τ).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
          (SSet.yonedaEquiv τ).obj (thickObj 2 2)) ⟶ (A ⟶[SSet.{u + 2}] B)).app (op ⦋0⦌)
        (((SSet.yonedaEquiv τ).map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide)))))).edge := by
    rw [← hOp]
    dsimp only [homMap]
    change (eqToHom (by rw [h0Amb, h2Amb]; rfl) :
      ((SSet.yonedaEquiv τ).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
        (SSet.yonedaEquiv τ).obj (thickObj 2 2)) ⟶ (A ⟶[SSet.{u + 2}] B)).app (op ⦋1⦌)
      (((SSet.yonedaEquiv τ).map (thickObj 2 0) (thickObj 2 2)).app
        (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge) = _
    rw [hId]
    exact congrArg Edge.edge (Edge.map_id _ _)
  exact hUnwrap _ (twoSimplexHomEdge (opTwoSimplex τ)).edge _ hEq

private theorem opTwoSimplex_preAmb_twoSimplexHomEdge_id
    {C D A_src : SmallQuasicategory.{u + 1}} (k : C.1 ⟶ D.1)
    (p₁ : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (hp₁_0 : stdSimplex.δ (1 : Fin 2) ≫ p₁ = SSet.const (coherentNerveVertex
      (show ambientOppositeQuasicategories.{u + 1} from op A_src)))
    (hp₁_1 : stdSimplex.δ (0 : Fin 2) ≫ p₁ = SSet.const (coherentNerveVertex
      (show ambientOppositeQuasicategories.{u + 1} from op D))) :
    let e_1 := preAmbDegenerateEdge p₁ hp₁_1
    let τ₂_amb : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
      (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
        (simplicialOvercategoryHomEquiv
          (coherentUnstraighteningNervePoint (coefficientObject C)) (Δ[1] : SSet.{u + 2})
          (e_1 ≫ (preAmb k).left)).val
    ∃ v, (twoSimplexHomEdge (opTwoSimplex τ₂_amb)).edge = (Edge.id v).edge := by
  intro e_1 τ₂_amb
  refine opTwoSimplex_twoSimplexHomEdge_id_of_amb (A := C) (B := A_src) τ₂_amb ?_ ?_
    (preAmb_oneSimplex_twoSimplexHomEdge_id k p₁ hp₁_0 hp₁_1)
  · apply coherentNerve_obj_eq_of_const
    have hInl : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) ≫
        (simplicialJoinStdIso.{u + 2} 1 0).inv =
        stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0] := by
      rw [← cancel_mono (simplicialJoinStdIso.{u + 2} 1 0).hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Category.assoc, simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have he1_proj : e_1 ≫ simplicialOvercategoryProjection _ = p₁ := by
      rw [simplicialOvercategoryProjection_homEquiv]
      dsimp only [e_1, preAmbDegenerateEdge]
      rw [Equiv.apply_symm_apply, ← Category.assoc, simplicialJoinStdIso_inl]
      have hInl1 : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫
          stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 2}) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      rw [← Category.assoc, hInl1, Category.id_comp]
    have hW : (preAmb k).left ≫ simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject C)) =
        simplicialOvercategoryProjection
          (coherentUnstraighteningNervePoint (coefficientObject D)) := Over.w (preAmb k)
    dsimp only [τ₂_amb]
    rw [← Category.assoc, hInl, Category.assoc, ← simplicialOvercategoryProjection_homEquiv,
      Category.assoc, hW, he1_proj, hp₁_0]
  · apply coherentNerve_obj_eq_of_const
    have hInr : SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) ≫
        (simplicialJoinStdIso.{u + 2} 1 0).inv = simplicialJoinInr (Δ[1] : SSet.{u + 2}) Δ[0] := by
      rw [← cancel_mono (simplicialJoinStdIso.{u + 2} 1 0).hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    dsimp only [τ₂_amb]
    rw [← Category.assoc, hInr, (simplicialOvercategoryHomEquiv _ _ _).property]

private theorem const_comp_joinIso20_inv_inl (i : Fin 3) :
    (SSet.const (stdSimplex.obj₀Equiv.symm i.castSucc) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[3]) ≫
      (simplicialJoinStdIso.{u + 2} 2 0).inv =
    (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[2]) ≫
      simplicialJoinInl (Δ[2] : SSet.{u + 2}) Δ[0] := by
  rw [← cancel_mono (simplicialJoinStdIso.{u + 2} 2 0).hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.assoc, simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases i <;> fin_cases j <;> rfl

private theorem const_comp_joinIso20_inv_inr :
    (SSet.const (stdSimplex.obj₀Equiv.symm (3 : Fin 4)) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[3]) ≫
      (simplicialJoinStdIso.{u + 2} 2 0).inv =
    simplicialJoinInr (Δ[2] : SSet.{u + 2}) Δ[0] := by
  rw [← cancel_mono (simplicialJoinStdIso.{u + 2} 2 0).hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl

private def toThreeAmbPt (T : (Δ[2] : SSet.{u + 2}) ⟶
    simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) :
    (Δ[3] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
  (simplicialJoinStdIso.{u + 2} 2 0).inv ≫
    (simplicialOvercategoryHomEquiv
      (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})) (Δ[2] : SSet.{u + 2}) T).val

private theorem toThreeAmbPt_face (T : (Δ[2] : SSet.{u + 2}) ⟶
    simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})))
    (k : Fin 3) :
    stdSimplex.δ k.castSucc ≫ toThreeAmbPt T =
      (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
        (simplicialOvercategoryHomEquiv
          (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})) (Δ[1] : SSet.{u + 2})
          (stdSimplex.δ k ≫ T)).val := by
  have hNat := simplicialJoinStdIso_naturality.{u + 2} (SimplexCategory.δ k) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at hNat
  have hMap : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ k) (𝟙 ⦋0⦌) =
      SimplexCategory.δ k.castSucc := by ext j; fin_cases k <;> fin_cases j <;> rfl
  rw [hMap] at hNat
  have hNat' : stdSimplex.δ k.castSucc ≫ (simplicialJoinStdIso.{u + 2} 2 0).inv =
      (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ k ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) := by
    rw [Iso.comp_inv_eq, Category.assoc]
    exact (Iso.eq_inv_comp (simplicialJoinStdIso.{u + 2} 1 0)).2 hNat.symm
  dsimp only [toThreeAmbPt]
  rw [← Category.assoc, hNat', Category.assoc, ← simplicialOvercategoryHomEquiv_naturality]

private theorem toThreeAmbPt_δ3 (T : (Δ[2] : SSet.{u + 2}) ⟶
    simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) :
    stdSimplex.δ (3 : Fin 4) ≫ toThreeAmbPt T = T ≫ simplicialOvercategoryProjection _ := by
  have hInl : stdSimplex.δ (3 : Fin 4) ≫ (simplicialJoinStdIso.{u + 2} 2 0).inv =
      simplicialJoinInl (Δ[2] : SSet.{u + 2}) Δ[0] := by
    rw [← cancel_mono (simplicialJoinStdIso.{u + 2} 2 0).hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
  dsimp only [toThreeAmbPt]
  rw [← Category.assoc, hInl, ← simplicialOvercategoryProjection_homEquiv]

private theorem opThreeSimplex_toThreeAmbPt_obj0 (T : (Δ[2] : SSet.{u + 2}) ⟶
    simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) :
    (SSet.yonedaEquiv (opThreeSimplex (toThreeAmbPt T))).obj (thickObj 3 0) = qcPoint.{u} := by
  rw [opThreeSimplex_obj]
  change ((SSet.yonedaEquiv (toThreeAmbPt T)).obj (thickObj 3 3)).unop = qcPoint.{u}
  have h3 : (SSet.yonedaEquiv (toThreeAmbPt T)).obj (thickObj 3 3) = op qcPoint.{u} := by
    apply coherentNerve_obj_eq_of_const
    dsimp only [toThreeAmbPt]
    rw [← Category.assoc, const_comp_joinIso20_inv_inr, (simplicialOvercategoryHomEquiv _ _ T).property]
  rw [h3]

private theorem opThreeSimplex_toThreeAmbPt_obj_of_proj (T : (Δ[2] : SSet.{u + 2}) ⟶
    simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})))
    (i : Fin 3) (A : SmallQuasicategory.{u + 1})
    (hProj : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[2]) ≫
      T ≫ simplicialOvercategoryProjection _ =
      SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A))) :
    (SSet.yonedaEquiv (opThreeSimplex (toThreeAmbPt T))).obj (thickObj 3 i.castSucc.rev) = A := by
  rw [opThreeSimplex_obj, Fin.rev_rev]
  change ((SSet.yonedaEquiv (toThreeAmbPt T)).obj (thickObj 3 i.castSucc)).unop = A
  have hi : (SSet.yonedaEquiv (toThreeAmbPt T)).obj (thickObj 3 i.castSucc) = op A := by
    apply coherentNerve_obj_eq_of_const
    dsimp only [toThreeAmbPt]
    rw [← Category.assoc, const_comp_joinIso20_inv_inl i, Category.assoc,
      ← simplicialOvercategoryProjection_homEquiv, hProj]
  rw [hi]

set_option maxHeartbeats 2000000 in
/-- **Identification of `H_D(x_D)` with `hd₀` in `Ho(catInfinity.lift C_U)`:**
For any coherent cylinder `H_D` satisfying `exists_coherentCylinder_qD` and any vertex `x_D` of
`simplicialOvercategory q_D` over `op C_U`, the evaluated 2-cell of the fiber 1-simplex
`H_D(x_D, -)` equals the evaluated 2-cell `hd₀` of the 2-simplex `τ_D` underlying `x_D`! -/
private theorem H_D_vertex_edge_eq_hd0 :
    let δ₀ : qcPoint.{u}.1 ⟶ qcArrow.{u}.1 := stdSimplex.δ (0 : Fin 2)
    let q_D : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} := edgePosetDiagram δ₀
    let r_D0 : simplicialOvercategory q_D ⟶
        simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (edgePosetDiagram_δ_zero δ₀)
    let r_D1 : simplicialOvercategory q_D ⟶
        simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcArrow.{u})) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) (edgePosetDiagram_δ_one δ₀)
    ∀ (H_D : simplicialOvercategory q_D ⊗ coherentIso.{u + 2} ⟶
        simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})))
      (_hHD_proj : H_D ≫ simplicialOvercategoryProjection _ =
        fst _ _ ≫ simplicialOvercategoryProjection q_D)
      (_hHD_0 : lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H_D = r_D0)
      (_hHD_1 : lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H_D = r_D1 ≫ (preAmb δ₀).left)
      (C_U : SmallQuasicategory.{u + 1})
      (x_D : (simplicialOvercategory q_D) _⦋0⦌)
      (_hx_proj : (simplicialOvercategoryProjection q_D).app (op ⦋0⦌) x_D =
        coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)),
      let u_HD : (Δ[1] : SSet.{u + 2}) ⟶
          simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})) :=
        lift (SSet.const x_D) (SSet.yonedaEquiv.symm coherentIso.hom.edge) ≫ H_D
      let τ_HD_amb : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
        (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          (simplicialOvercategoryHomEquiv
            (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))
            (Δ[1] : SSet.{u + 2}) u_HD).val
      let τ_HD : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := opTwoSimplex τ_HD_amb
      let τ_D_amb : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
        (simplicialJoinStdIso.{u + 2} 0 1).inv ≫
          (simplicialOvercategoryHomEquiv q_D (Δ[0] : SSet.{u + 2}) (SSet.const x_D)).val
      let τ_D : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := opTwoSimplex τ_D_amb
      ∃ (h0_HD : (SSet.yonedaEquiv τ_HD).obj (thickObj 2 0) = qcPoint.{u})
        (h2_HD : (SSet.yonedaEquiv τ_HD).obj (thickObj 2 2) = C_U)
        (h0_D : (SSet.yonedaEquiv τ_D).obj (thickObj 2 0) = qcPoint.{u})
        (h2_D : (SSet.yonedaEquiv τ_D).obj (thickObj 2 2) = C_U)
        (a b : (catInfinity.lift C_U) _⦋0⦌) (e_HD e_D : Edge a b),
        e_HD.edge = (evalPointHom C_U).app (op ⦋1⦌) (twoSimplexHomEdge1 τ_HD h0_HD h2_HD) ∧
        e_D.edge = (evalPointHom C_U).app (op ⦋1⦌) (twoSimplexHomEdge1 τ_D h0_D h2_D) ∧
        homMk e_HD = homMk e_D := by
  intro δ₀ q_D r_D0 r_D1 H_D hHD_proj hHD_0 hHD_1 C_U x_D hx_proj u_HD τ_HD_amb τ_HD τ_D_amb τ_D
  let x_1 := coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})
  let x_0 := coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcPoint.{u})
  let y₁ := r_D1.app (op ⦋0⦌) x_D
  let p₁ : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} := overcategoryVertexEdgeMap y₁
  have hp₁_0 : stdSimplex.δ (1 : Fin 2) ≫ p₁ = SSet.const (coherentNerveVertex (op C_U)) := by
    dsimp only [p₁, overcategoryVertexEdgeMap]
    rw [← Category.assoc]
    have hInl : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]; exact congrArg stdSimplex.map (by decide)
    rw [hInl, simplicialOvercategoryVertexEquiv_apply_val, ← simplicialOvercategoryProjection_homEquiv]
    have hProj : r_D1 ≫ simplicialOvercategoryProjection _ = simplicialOvercategoryProjection q_D :=
      simplicialOvercategoryRestrict_projection _ _
    change SSet.yonedaEquiv.symm y₁ ≫ simplicialOvercategoryProjection _ = _
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    congr 1
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hProj (op ⦋0⦌)) x_D).trans hx_proj
  have hp₁_1 : stdSimplex.δ (0 : Fin 2) ≫ p₁ = SSet.const x_1 := by
    dsimp only [p₁, overcategoryVertexEdgeMap]
    rw [← Category.assoc]
    have hInr : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]; exact congrArg stdSimplex.map (by decide)
    rw [hInr, (simplicialOvercategoryVertexEquiv _ y₁).property]
  -- Build the degenerate edge `e_1 : y₁ ⟶ overcategoryIdVertex x_1` in `Over(op qcArrow)`:
  let e_1 := preAmbDegenerateEdge p₁ hp₁_1
  have he₁_0 : stdSimplex.δ (1 : Fin 2) ≫ e_1 = SSet.const y₁ := by
    apply (simplicialOvercategoryHomEquiv _ (Δ[0] : SSet.{u + 2})).injective; apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality]
    dsimp only [e_1, preAmbDegenerateEdge]; rw [Equiv.apply_symm_apply]
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
    rw [CategoryTheory.Functor.map_id] at hNat
    rw [stdSimplex_δ_eq_map, ← Category.assoc, hNat, Category.assoc]
    have hMap : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)) ≫
        stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 2}) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [← Category.assoc (stdSimplex.map _), hMap, Category.id_comp]
    dsimp only [p₁, overcategoryVertexEdgeMap]
    rw [Iso.hom_inv_id_assoc, simplicialOvercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero]
  have he₁_1 : stdSimplex.δ (0 : Fin 2) ≫ e_1 = SSet.const (overcategoryIdVertex x_1) := by
    apply (simplicialOvercategoryHomEquiv _ (Δ[0] : SSet.{u + 2})).injective; apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality]
    dsimp only [e_1, preAmbDegenerateEdge]; rw [Equiv.apply_symm_apply]; dsimp only
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
    rw [CategoryTheory.Functor.map_id] at hNat
    rw [stdSimplex_δ_eq_map, ← Category.assoc, hNat, Category.assoc]
    have hMap : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)) ≫
        stdSimplex.σ (1 : Fin 2) = stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [← Category.assoc (stdSimplex.map _), hMap, Category.assoc, hp₁_1, SSet.comp_const, SSet.comp_const]
    have hId : (simplicialOvercategoryHomEquiv _ (Δ[0] : SSet.{u + 2})
        (SSet.const (overcategoryIdVertex x_1))).val = SSet.const x_1 := by
      have h := overcategoryVertexEdgeMap_overcategoryIdVertex x_1
      dsimp only [overcategoryVertexEdgeMap] at h
      rw [simplicialOvercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero] at h
      have h2 := congrArg ((simplicialJoinStdIso.{u + 2} 0 0).hom ≫ ·) h
      rw [Iso.hom_inv_id_assoc, SSet.comp_const] at h2
      exact h2
    exact hId.symm
  have he₁_proj : e_1 ≫ simplicialOvercategoryProjection _ = p₁ := by
    rw [simplicialOvercategoryProjection_homEquiv]
    dsimp only [e_1, preAmbDegenerateEdge]; rw [Equiv.apply_symm_apply, ← Category.assoc, simplicialJoinStdIso_inl]
    have hInl : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫
        stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 2}) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [← Category.assoc, hInl, Category.id_comp]
  -- Lift `e_1` along the trivial Kan fibration `r_D1` to `e_D : x_D ⟶ t_D`!
  have hrD1_triv : trivialKanFibrations r_D1 :=
    Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      (stdSimplex.δ (1 : Fin 2))
      ((isLeftAnodyne_iff_leftAnodyneExtensions _).1 isLeftAnodyne_stdSimplex_δ_one)
      (edgePosetDiagram_δ_one δ₀)
  obtain ⟨t_D, ht_D⟩ := exists_lift_vertex_of_trivialKanFibrations hrD1_triv (overcategoryIdVertex x_1)
  obtain ⟨e_D, heD_0, heD_1, heD_r1⟩ := exists_edge_lift_of_trivialKanFibrations hrD1_triv e_1 x_D t_D
    he₁_0 (by rw [ht_D]; exact he₁_1)
  have heD_proj : e_D ≫ simplicialOvercategoryProjection q_D = p₁ := by
    rw [← simplicialOvercategoryRestrict_projection (stdSimplex.δ (1 : Fin 2)) (edgePosetDiagram_δ_one δ₀),
      ← Category.assoc, heD_r1, he₁_proj]
  -- Step 1: 3-simplex `σ_eD` from `e_D : Δ[1] ⟶ Over(q_D)` proves `r_D0(e_D) = hd₀`!
  let σ_eD_amb : (Δ[3] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    (simplicialJoinStdIso.{u + 2} 1 1).inv ≫
      (simplicialOvercategoryHomEquiv q_D (Δ[1] : SSet.{u + 2}) e_D).val
  let σ_eD : (Δ[3] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := opThreeSimplex σ_eD_amb
  have hσeD_amb_δ2 : stdSimplex.δ (2 : Fin 4) ≫ σ_eD_amb =
      (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
        (simplicialOvercategoryHomEquiv _ (Δ[1] : SSet.{u + 2}) (e_D ≫ r_D0)).val := by
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 2))
    rw [CategoryTheory.Functor.map_id] at hNat
    have hMap : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 2)) =
        SimplexCategory.δ (2 : Fin 4) := by ext j; fin_cases j <;> rfl
    rw [hMap] at hNat
    have hNat' : stdSimplex.δ (2 : Fin 4) ≫ (simplicialJoinStdIso.{u + 2} 1 1).inv =
        (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 2}) ×ₘ stdSimplex.δ (0 : Fin 2)) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso.{u + 2} 1 0)).2 hNat.symm
    dsimp only [σ_eD_amb]
    rw [← Category.assoc, hNat', Category.assoc, ← simplicialOvercategoryHomEquiv_restrict]
  have hσeD_amb_δ3 : stdSimplex.δ (3 : Fin 4) ≫ σ_eD_amb = stdSimplex.σ (1 : Fin 2) ≫ p₁ := by
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 2))
    rw [CategoryTheory.Functor.map_id] at hNat
    have hMap : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 2)) =
        SimplexCategory.δ (3 : Fin 4) := by ext j; fin_cases j <;> rfl
    rw [hMap] at hNat
    have hNat' : stdSimplex.δ (3 : Fin 4) ≫ (simplicialJoinStdIso.{u + 2} 1 1).inv =
        (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 2}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso.{u + 2} 1 0)).2 hNat.symm
    dsimp only [σ_eD_amb]
    rw [← Category.assoc, hNat', Category.assoc,
      ← simplicialOvercategoryHomEquiv_restrict (stdSimplex.δ (1 : Fin 2)) (edgePosetDiagram_δ_one δ₀),
      show simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) (edgePosetDiagram_δ_one δ₀) = r_D1 from rfl,
      heD_r1]
    dsimp only [e_1, preAmbDegenerateEdge]; rw [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
  have hσeD_amb_δ1 : stdSimplex.δ (1 : Fin 4) ≫ σ_eD_amb = τ_D_amb := by
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌)
    rw [CategoryTheory.Functor.map_id] at hNat
    have hMap : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌) =
        SimplexCategory.δ (1 : Fin 4) := by ext j; fin_cases j <;> rfl
    rw [hMap] at hNat
    have hNat' : stdSimplex.δ (1 : Fin 4) ≫ (simplicialJoinStdIso.{u + 2} 1 1).inv =
        (simplicialJoinStdIso.{u + 2} 0 1).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[1] : SSet.{u + 2})) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso.{u + 2} 0 1)).2 hNat.symm
    dsimp only [σ_eD_amb, τ_D_amb]
    rw [← Category.assoc, hNat', Category.assoc, ← simplicialOvercategoryHomEquiv_naturality, heD_0]
  have hσeD_obj0 : (SSet.yonedaEquiv σ_eD).obj (thickObj 3 0) = qcPoint.{u} := by
    rw [opThreeSimplex_obj]
    change ((SSet.yonedaEquiv σ_eD_amb).obj (thickObj 3 3)).unop = qcPoint.{u}
    have h3 : (SSet.yonedaEquiv σ_eD_amb).obj (thickObj 3 3) = op qcPoint.{u} := by
      apply coherentNerve_obj_eq_of_const
      have hInr : SSet.const (stdSimplex.obj₀Equiv.symm (3 : Fin 4)) ≫
          (simplicialJoinStdIso.{u + 2} 1 1).inv =
          stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr (Δ[1] : SSet.{u + 2}) Δ[1] := by
        rw [← cancel_mono (simplicialJoinStdIso.{u + 2} 1 1).hom, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.assoc, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      dsimp only [σ_eD_amb]
      rw [← Category.assoc, hInr, Category.assoc, (simplicialOvercategoryHomEquiv q_D _ e_D).property]
      exact edgePosetDiagram_δ_zero δ₀
    rw [h3]
  have hσeD_obj1 : (SSet.yonedaEquiv σ_eD).obj (thickObj 3 1) = qcArrow.{u} := by
    rw [opThreeSimplex_obj]
    change ((SSet.yonedaEquiv σ_eD_amb).obj (thickObj 3 2)).unop = qcArrow.{u}
    have h2 : (SSet.yonedaEquiv σ_eD_amb).obj (thickObj 3 2) = op qcArrow.{u} := by
      apply coherentNerve_obj_eq_of_const
      have hInr : SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 4)) ≫
          (simplicialJoinStdIso.{u + 2} 1 1).inv =
          stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInr (Δ[1] : SSet.{u + 2}) Δ[1] := by
        rw [← cancel_mono (simplicialJoinStdIso.{u + 2} 1 1).hom, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.assoc, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      dsimp only [σ_eD_amb]
      rw [← Category.assoc, hInr, Category.assoc, (simplicialOvercategoryHomEquiv q_D _ e_D).property]
      exact edgePosetDiagram_δ_one δ₀
    rw [h2]
  have hσeD_obj2 : (SSet.yonedaEquiv σ_eD).obj (thickObj 3 2) = qcArrow.{u} := by
    rw [opThreeSimplex_obj]
    change ((SSet.yonedaEquiv σ_eD_amb).obj (thickObj 3 1)).unop = qcArrow.{u}
    have h1 : (SSet.yonedaEquiv σ_eD_amb).obj (thickObj 3 1) = op qcArrow.{u} := by
      apply coherentNerve_obj_eq_of_const
      have hInl : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 4)) ≫
          (simplicialJoinStdIso.{u + 2} 1 1).inv =
          stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[1] := by
        rw [← cancel_mono (simplicialJoinStdIso.{u + 2} 1 1).hom, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.assoc, simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      dsimp only [σ_eD_amb]
      rw [← Category.assoc, hInl, Category.assoc, ← simplicialOvercategoryProjection_homEquiv,
        heD_proj, hp₁_1]
    rw [h1]
  have hσeD_obj3 : (SSet.yonedaEquiv σ_eD).obj (thickObj 3 3) = C_U := by
    rw [opThreeSimplex_obj]
    change ((SSet.yonedaEquiv σ_eD_amb).obj (thickObj 3 0)).unop = C_U
    have h0 : (SSet.yonedaEquiv σ_eD_amb).obj (thickObj 3 0) = op C_U := by
      apply coherentNerve_obj_eq_of_const
      have hInl : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 4)) ≫
          (simplicialJoinStdIso.{u + 2} 1 1).inv =
          stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[1] := by
        rw [← cancel_mono (simplicialJoinStdIso.{u + 2} 1 1).hom, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.assoc, simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      dsimp only [σ_eD_amb]
      rw [← Category.assoc, hInl, Category.assoc, ← simplicialOvercategoryProjection_homEquiv,
        heD_proj, hp₁_0]
    rw [h0]
  -- Step 2: Build the square `sq : Δ[1] ⊗ Δ[1] ⟶ Over(op qcPoint)` from `H_D` on `e_D ⊗ coherentIso.hom`,
  -- and its two triangles `T₁` (`(0,0) → (1,0) → (1,1)`) and `T₂` (`(0,0) → (0,1) → (1,1)`)!
  let sq : (Δ[1] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶
      simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})) :=
    (e_D ⊗ₘ SSet.yonedaEquiv.symm coherentIso.hom.edge) ≫ H_D
  let ι_T1 : (Δ[2] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) :=
    lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2))
  let ι_T2 : (Δ[2] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) :=
    lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2))
  let T1 := ι_T1 ≫ sq
  let T2 := ι_T2 ≫ sq
  let diag_edge : (Δ[1] : SSet.{u + 2}) ⟶
      simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})) :=
    lift (𝟙 (Δ[1] : SSet.{u + 2})) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ sq
  -- Verify all 3 faces + base projection of `T1` and `T2`:
  have hT1_δ2 : stdSimplex.δ (2 : Fin 3) ≫ T1 = e_D ≫ r_D0 := by
    dsimp only [T1, ι_T1, sq]
    have hLift : stdSimplex.δ (2 : Fin 3) ≫ lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2)) =
        lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst]; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      · rw [Category.assoc, lift_snd, lift_snd]; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [← Category.assoc, hLift, ← Category.assoc]
    have hEnd : lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        (e_D ⊗ₘ SSet.yonedaEquiv.symm coherentIso.hom.edge) =
        e_D ≫ lift (𝟙 _) (SSet.const coherentIso.x₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd, SSet.comp_const]
        have hC0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1]) =
            stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
        rw [hC0, Category.assoc, coherentIso.hom.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
          SSet.comp_const]
    rw [hEnd, Category.assoc, hHD_0]
  have hT1_δ1 : stdSimplex.δ (1 : Fin 3) ≫ T1 = diag_edge := by
    dsimp only [T1, ι_T1, diag_edge]
    rw [← Category.assoc]; congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    · rw [Category.assoc, lift_snd, lift_snd]; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
  have hT1_δ0 : stdSimplex.δ (0 : Fin 3) ≫ T1 =
      lift (SSet.const t_D) (SSet.yonedaEquiv.symm coherentIso.hom.edge) ≫ H_D := by
    dsimp only [T1, ι_T1, sq]
    rw [← Category.assoc, ← Category.assoc]; congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst]
      have h0 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
          stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      rw [← Category.assoc, h0, Category.assoc, heD_1, SSet.comp_const]
    · rw [Category.assoc, Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd]
      have h1 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 2}) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      rw [← Category.assoc, h1, Category.id_comp]
  have hT1_proj : T1 ≫ simplicialOvercategoryProjection _ = stdSimplex.σ (1 : Fin 2) ≫ p₁ := by
    dsimp only [T1, ι_T1, sq]
    rw [Category.assoc, Category.assoc, hHD_proj, ← Category.assoc (e_D ⊗ₘ _), tensorHom_fst,
      ← Category.assoc, lift_fst_assoc, Category.assoc, heD_proj]
  have hT2_δ2 : stdSimplex.δ (2 : Fin 3) ≫ T2 = u_HD := by
    dsimp only [T2, ι_T2, sq, u_HD]
    rw [← Category.assoc, ← Category.assoc]; congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst]
      have h0 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
          stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      rw [← Category.assoc, h0, Category.assoc, heD_0, SSet.comp_const]
    · rw [Category.assoc, Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd]
      have h1 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 2}) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      rw [← Category.assoc, h1, Category.id_comp]
  have hT2_δ1 : stdSimplex.δ (1 : Fin 3) ≫ T2 = diag_edge := by
    dsimp only [T2, ι_T2, diag_edge]
    rw [← Category.assoc]; congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    · rw [Category.assoc, lift_snd, lift_snd]; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
  have hT2_δ0 : stdSimplex.δ (0 : Fin 3) ≫ T2 = e_1 ≫ (preAmb δ₀).left := by
    dsimp only [T2, ι_T2, sq]
    have hLift : stdSimplex.δ (0 : Fin 3) ≫ lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2)) =
        lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst]; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      · rw [Category.assoc, lift_snd, lift_snd]; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [← Category.assoc, hLift, ← Category.assoc]
    have hEnd : lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
        (e_D ⊗ₘ SSet.yonedaEquiv.symm coherentIso.hom.edge) =
        e_D ≫ lift (𝟙 _) (SSet.const coherentIso.x₁) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd, SSet.comp_const]
        have hC1 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1]) =
            stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
        rw [hC1, Category.assoc, coherentIso.hom.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
          SSet.comp_const]
    rw [hEnd, Category.assoc, hHD_1, ← Category.assoc, heD_r1]
  have hT2_proj : T2 ≫ simplicialOvercategoryProjection _ = stdSimplex.σ (0 : Fin 2) ≫ p₁ := by
    dsimp only [T2, ι_T2, sq]
    rw [Category.assoc, Category.assoc, hHD_proj, ← Category.assoc (e_D ⊗ₘ _), tensorHom_fst,
      ← Category.assoc, lift_fst_assoc, Category.assoc, heD_proj]
  -- Apply `threeSimplex_square_eq_of_triv` to the 3 three-simplices: `σ_eD`,
  -- `σ_T1 = opThreeSimplex (toThreeAmbPt T1)`, `σ_T2 = opThreeSimplex (toThreeAmbPt T2)`!
  -- 1) On `σ_eD`: `δ 2 = τ_D`, `δ 1 = op(e_D ≫ r_D0)`!
  have hσeD_δ0_id : ∃ v, (twoSimplexHomEdge (stdSimplex.δ (0 : Fin 4) ≫ σ_eD)).edge = (Edge.id v).edge := by
    rw [opThreeSimplex_face, show (0 : Fin 4).rev = 3 from rfl, hσeD_amb_δ3, opTwoSimplex_σ]
    exact ⟨_, twoSimplexHomEdge_of_σ_zero _⟩
  obtain ⟨u1, v1, eD_1, eRD0_1, heD_1, heRD0_1, hEq1⟩ :=
    threeSimplex_square_eq_of_triv σ_eD hσeD_obj0 hσeD_obj3 hσeD_δ0_id (Or.inr hσeD_obj2)
  -- 2) On `σ_T1`: `δ 2 = op(diag_edge)`, `δ 1 = op(e_D ≫ r_D0)`!
  let σ_T1 : (Δ[3] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := opThreeSimplex (toThreeAmbPt T1)
  have hσT1_δ0_id : ∃ v, (twoSimplexHomEdge (stdSimplex.δ (0 : Fin 4) ≫ σ_T1)).edge = (Edge.id v).edge := by
    rw [opThreeSimplex_face, show (0 : Fin 4).rev = 3 from rfl, toThreeAmbPt_δ3, hT1_proj, opTwoSimplex_σ]
    exact ⟨_, twoSimplexHomEdge_of_σ_zero _⟩
  have hσT1_obj0 : (SSet.yonedaEquiv σ_T1).obj (thickObj 3 0) = qcPoint.{u} :=
    opThreeSimplex_toThreeAmbPt_obj0 T1
  have hσT1_obj2 : (SSet.yonedaEquiv σ_T1).obj (thickObj 3 2) = qcArrow.{u} := by
    refine opThreeSimplex_toThreeAmbPt_obj_of_proj T1 1 qcArrow.{u} ?_
    rw [hT1_proj]
    have hpt : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[2]) ≫
        stdSimplex.σ (1 : Fin 2) = stdSimplex.δ (0 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    rw [← Category.assoc, hpt, hp₁_1]
  have hσT1_obj3 : (SSet.yonedaEquiv σ_T1).obj (thickObj 3 3) = C_U := by
    refine opThreeSimplex_toThreeAmbPt_obj_of_proj T1 0 C_U ?_
    rw [hT1_proj]
    have hpt : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[2]) ≫
        stdSimplex.σ (1 : Fin 2) = stdSimplex.δ (1 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    rw [← Category.assoc, hpt, hp₁_0]
  obtain ⟨u2, v2, eDiag_2, eRD0_2, heDiag_2, heRD0_2, hEq2⟩ :=
    threeSimplex_square_eq_of_triv σ_T1 hσT1_obj0 hσT1_obj3 hσT1_δ0_id (Or.inr hσT1_obj2)
  -- 3) On `σ_T2`: `δ 2 = op(diag_edge)`, `δ 1 = τ_HD`, `δ 3 = op(e_1 ≫ preAmb δ₀)` (id by `preAmb_oneSimplex_twoSimplexHomEdge_id`!)
  let σ_T2 : (Δ[3] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := opThreeSimplex (toThreeAmbPt T2)
  have hσT2_δ0_id : ∃ v, (twoSimplexHomEdge (stdSimplex.δ (0 : Fin 4) ≫ σ_T2)).edge = (Edge.id v).edge := by
    rw [opThreeSimplex_face, show (0 : Fin 4).rev = 3 from rfl, toThreeAmbPt_δ3, hT2_proj, opTwoSimplex_σ]
    exact ⟨_, twoSimplexHomEdge_of_σ_one _⟩
  have hσT2_obj0 : (SSet.yonedaEquiv σ_T2).obj (thickObj 3 0) = qcPoint.{u} :=
    opThreeSimplex_toThreeAmbPt_obj0 T2
  have hσT2_obj3 : (SSet.yonedaEquiv σ_T2).obj (thickObj 3 3) = C_U := by
    refine opThreeSimplex_toThreeAmbPt_obj_of_proj T2 0 C_U ?_
    rw [hT2_proj]
    have hpt : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[2]) ≫
        stdSimplex.σ (0 : Fin 2) = stdSimplex.δ (1 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    rw [← Category.assoc, hpt, hp₁_0]
  have hσT2_δ3_id : ∃ v, (twoSimplexHomEdge (stdSimplex.δ (3 : Fin 4) ≫ σ_T2)).edge = (Edge.id v).edge := by
    have hF3 : stdSimplex.δ (3 : Fin 4) ≫ σ_T2 =
        opTwoSimplex ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          (simplicialOvercategoryHomEquiv _ (Δ[1] : SSet.{u + 2}) (e_1 ≫ (preAmb δ₀).left)).val) := by
      rw [opThreeSimplex_face]
      change opTwoSimplex (stdSimplex.δ (0 : Fin 3).castSucc ≫ toThreeAmbPt T2) = _
      rw [toThreeAmbPt_face T2 0, hT2_δ0]
    rw [hF3]
    exact opTwoSimplex_preAmb_twoSimplexHomEdge_id δ₀ p₁ hp₁_0 hp₁_1
  obtain ⟨u3, v3, eDiag_3, eHD_3, heDiag_3, heHD_3, hEq3⟩ :=
    threeSimplex_square_eq_of_triv σ_T2 hσT2_obj0 hσT2_obj3 hσT2_δ0_id (Or.inl hσT2_δ3_id)
  -- Chain `hEq1`, `hEq2`, `hEq3`: `eHD_3 = eDiag_3 = eDiag_2 = eRD0_2 = eRD0_1 = eD_1`!
  have hFace_eD2 : stdSimplex.δ (2 : Fin 4) ≫ σ_eD = τ_D := by
    rw [opThreeSimplex_face, show (2 : Fin 4).rev = 1 from rfl, hσeD_amb_δ1]
  have hFace_eD1 : stdSimplex.δ (1 : Fin 4) ≫ σ_eD = stdSimplex.δ (1 : Fin 4) ≫ σ_T1 := by
    rw [opThreeSimplex_face, opThreeSimplex_face]
    change opTwoSimplex (stdSimplex.δ (2 : Fin 4) ≫ σ_eD_amb) =
      opTwoSimplex (stdSimplex.δ (2 : Fin 3).castSucc ≫ toThreeAmbPt T1)
    rw [hσeD_amb_δ2, toThreeAmbPt_face T1 2, hT1_δ2]
  have hFace_T12 : stdSimplex.δ (2 : Fin 4) ≫ σ_T1 = stdSimplex.δ (2 : Fin 4) ≫ σ_T2 := by
    rw [opThreeSimplex_face, opThreeSimplex_face]
    change opTwoSimplex (stdSimplex.δ (1 : Fin 3).castSucc ≫ toThreeAmbPt T1) =
      opTwoSimplex (stdSimplex.δ (1 : Fin 3).castSucc ≫ toThreeAmbPt T2)
    rw [toThreeAmbPt_face T1 1, toThreeAmbPt_face T2 1, hT1_δ1, hT2_δ1]
  have hFace_T21 : stdSimplex.δ (1 : Fin 4) ≫ σ_T2 = τ_HD := by
    rw [opThreeSimplex_face]
    change opTwoSimplex (stdSimplex.δ (2 : Fin 3).castSucc ≫ toThreeAmbPt T2) = _
    rw [toThreeAmbPt_face T2 2, hT2_δ2]
  have hEdgeEq {σ₁ σ₂ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}} (hσ : σ₁ = σ₂)
      (ha1 : (SSet.yonedaEquiv σ₁).obj (thickObj 2 0) = qcPoint.{u})
      (hb1 : (SSet.yonedaEquiv σ₁).obj (thickObj 2 2) = C_U)
      (ha2 : (SSet.yonedaEquiv σ₂).obj (thickObj 2 0) = qcPoint.{u})
      (hb2 : (SSet.yonedaEquiv σ₂).obj (thickObj 2 2) = C_U) :
      (evalPointHom C_U).app (op ⦋1⦌) (twoSimplexHomEdge1 σ₁ ha1 hb1) =
        (evalPointHom C_U).app (op ⦋1⦌) (twoSimplexHomEdge1 σ₂ ha2 hb2) := by
    subst hσ; rfl
  have h0_HD : (SSet.yonedaEquiv τ_HD).obj (thickObj 2 0) = qcPoint.{u} := by
    rw [← hFace_T21, stdSimplex_δ_eq_map, yonedaEquiv_stdSimplex_map_comp_nerve]; exact hσT2_obj0
  have h2_HD : (SSet.yonedaEquiv τ_HD).obj (thickObj 2 2) = C_U := by
    rw [← hFace_T21, stdSimplex_δ_eq_map, yonedaEquiv_stdSimplex_map_comp_nerve]; exact hσT2_obj3
  have h0_D : (SSet.yonedaEquiv τ_D).obj (thickObj 2 0) = qcPoint.{u} := by
    rw [← hFace_eD2, stdSimplex_δ_eq_map, yonedaEquiv_stdSimplex_map_comp_nerve]; exact hσeD_obj0
  have h2_D : (SSet.yonedaEquiv τ_D).obj (thickObj 2 2) = C_U := by
    rw [← hFace_eD2, stdSimplex_δ_eq_map, yonedaEquiv_stdSimplex_map_comp_nerve]; exact hσeD_obj3
  have hChain : ∀ {X : SSet.{u + 2}} [X.Quasicategory]
      {a₁ b₁ a₂ b₂ a₃ b₃ : X _⦋0⦌}
      (f₁ g₁ : Edge a₁ b₁) (f₂ g₂ : Edge a₂ b₂) (f₃ g₃ : Edge a₃ b₃),
      g₁.edge = g₂.edge → f₂.edge = f₃.edge →
      homMk f₁ = homMk g₁ → homMk f₂ = homMk g₂ → homMk f₃ = homMk g₃ →
      ∃ (a b : X _⦋0⦌) (eL eR : Edge a b), eL.edge = g₃.edge ∧ eR.edge = f₁.edge ∧ homMk eL = homMk eR := by
    intro X _ a₁ b₁ a₂ b₂ a₃ b₃ f₁ g₁ f₂ g₂ f₃ g₃ hg hf h1 h2 h3
    obtain rfl : a₁ = a₂ := by rw [← g₁.src_eq, hg, g₂.src_eq]
    obtain rfl : b₁ = b₂ := by rw [← g₁.tgt_eq, hg, g₂.tgt_eq]
    obtain rfl : a₁ = a₃ := by rw [← f₂.src_eq, hf, f₃.src_eq]
    obtain rfl : b₁ = b₃ := by rw [← f₂.tgt_eq, hf, f₃.tgt_eq]
    obtain rfl := Edge.ext hg
    obtain rfl := Edge.ext hf
    exact ⟨a₁, b₁, g₃, f₁, rfl, rfl, h3.symm.trans (h2.trans h1.symm)⟩
  obtain ⟨a, b, e_HD, e_D, heHD, heD, hEqFin⟩ :=
    hChain eD_1 eRD0_1 eDiag_2 eRD0_2 eDiag_3 eHD_3
      (heRD0_1.trans ((hEdgeEq hFace_eD1 _ _ _ _).trans heRD0_2.symm))
      (heDiag_2.trans ((hEdgeEq hFace_T12 _ _ _ _).trans heDiag_3.symm))
      hEq1 hEq2 hEq3
  refine ⟨h0_HD, h2_HD, h0_D, h2_D, a, b, e_HD, e_D,
    heHD.trans (heHD_3.trans (hEdgeEq hFace_T21 _ _ h0_HD h2_HD)),
    heD.trans (heD_1.trans (hEdgeEq hFace_eD2 _ _ h0_D h2_D)), hEqFin⟩

end HDComputation

end

end HigherToposTheory.EtaleSliceFullFaithfulness
