module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep3g
import HigherToposTheory.Chapter2.CoherentNerveRightMapping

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

/-! ### Section 7c4-1: Strict 1-simplex theorem on `coherentUnstraighteningFiber` -/

section CoefficientPointEdgeTransport

private theorem dFibEdge_comp_sourceInclusion_fst {S : SSet.{u + 2}}
    (p : S ⟶ (largeCatInfinity.{u}).op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hp : CartesianFibrationClassifiedBy Z p)
    (e : (Δ[1] : SSet.{u + 2}) ⟶ S) :
    dFibEdge p Z hZ hp e 0 ≫ (IntervalCorrespondence.ofEdge Z.hom.hom e).sourceInclusion ≫
        pullback.fst Z.hom.hom e =
      coherentUnstraighteningFunctorFiberComparison (ambientClassifierLabel p)
          ambientMarkedEvaluation.{u + 1}.diagram (edgeVertex e 0) ≫
        pullback.fst (evaluationFibration p).hom.hom (SSet.const (edgeVertex e 0)) ≫
        (cartesianClassifierPullbackIso p).inv.left.hom ≫
        (cartesianClassifierTransport p Z hZ hp).left.hom := by
  let b₀ : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const (edgeVertex e 0)
  have hSrcFst : (IntervalCorrespondence.ofEdge Z.hom.hom e).sourceInclusion ≫
      pullback.fst Z.hom.hom e = pullback.fst Z.hom.hom b₀ := by
    dsimp only [IntervalCorrespondence.ofEdge, IntervalCorrespondence.sourceInclusion, b₀]
    rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
  have hFstP : (PreservesPullback.iso MarkedSSet.forget Z.hom (MarkedSSet.sharp.map b₀)).hom ≫
      pullback.fst Z.hom.hom b₀ = (pullback.fst Z.hom (MarkedSSet.sharp.map b₀)).hom :=
    PreservesPullback.iso_hom_fst MarkedSSet.forget Z.hom (MarkedSSet.sharp.map b₀)
  have hPBMap : ((Over.pullback (MarkedSSet.sharp.map b₀)).map
      ((cartesianClassifierPullbackIso p).inv ≫ cartesianClassifierTransport p Z hZ hp)).left.hom ≫
      (pullback.fst Z.hom (MarkedSSet.sharp.map b₀)).hom =
      (pullback.fst (evaluationFibration p).hom (MarkedSSet.sharp.map b₀)).hom ≫
      (cartesianClassifierPullbackIso p).inv.left.hom ≫
      (cartesianClassifierTransport p Z hZ hp).left.hom := by
    have hM : ((Over.pullback (MarkedSSet.sharp.map b₀)).map
        ((cartesianClassifierPullbackIso p).inv ≫ cartesianClassifierTransport p Z hZ hp)).left ≫
        pullback.fst Z.hom (MarkedSSet.sharp.map b₀) =
        pullback.fst (evaluationFibration p).hom (MarkedSSet.sharp.map b₀) ≫
        ((cartesianClassifierPullbackIso p).inv ≫ cartesianClassifierTransport p Z hZ hp).left :=
      pullback.lift_fst _ _ _
    simpa only [MarkedSSet.comp_hom, Over.comp_left, Category.assoc] using congrArg MarkedSSet.Hom.hom hM
  have hVTE := valueToEvaluationVertexFiber_total p (edgeVertex e 0)
  rw [hSrcFst]
  dsimp only [dFibEdge, dFib]
  rw [Category.assoc, Category.assoc, hFstP, hPBMap, reassoc_of% hVTE]
  rfl

set_option maxHeartbeats 800000 in
/-- Fiberwise 1-simplex evaluation of `coefficientPointEval`:
for any 1-simplex `u` in the `0`-fiber of `P_0_e` over `v₀ = edgeVertex e 0`, pushing `u`
through `coefficientPointEvalEdge` gives `(evalPointHom C₀ ≫ d₀) (twoSimplexHomEdge1 τ_u)`
strictly on the nose! -/
theorem fiber_coefficientPointEvalEdge_oneSimplex {S : SSet.{u + 2}}
    (p : S ⟶ (largeCatInfinity.{u}).op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hp : CartesianFibrationClassifiedBy Z p)
    (e : (Δ[1] : SSet.{u + 2}) ⟶ S)
    (u_e : (Δ[1] : SSet.{u + 2}) ⟶ pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})))
      (e ≫ p ≫ catInfinity.oppositeIso.{u + 1}.hom))
    (hu_e : u_e ≫ pullback.snd _ _ = SSet.const (stdSimplex.obj₀Equiv.symm 0)) :
    let pAmb := p ≫ catInfinity.oppositeIso.{u + 1}.hom
    let eAmb := e ≫ pAmb
    let C₀ := ambientOppositeEdgeSource eAmb
    let M_Z := IntervalCorrespondence.ofEdge Z.hom.hom e
    let d₀ : catInfinity.lift C₀ ⟶ pullback Z.hom.hom (edgeEndpointPoint e 0) :=
      eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦ catInfinity.lift a.unop)
        (evaluatedLabel_edgeVertex p e 0).symm) ≫ dFibEdge p Z hZ hp e 0
    let τ_u_amb : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
      (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
        (simplicialOvercategoryHomEquiv
          (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))
          (Δ[1] : SSet.{u + 2}) (u_e ≫ pullback.fst _ eAmb)).val
    let τ_u : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
      SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
        (SSet.yonedaEquiv τ_u_amb)))
    ∃ (h0 : (SSet.yonedaEquiv τ_u).obj (thickObj 2 0) = qcPoint.{u})
      (h2 : (SSet.yonedaEquiv τ_u).obj (thickObj 2 2) = C₀),
      u_e ≫ coefficientPointEvalEdge p Z hZ hp e =
        SSet.yonedaEquiv.symm ((evalPointHom C₀ ≫ d₀ ≫ M_Z.sourceInclusion).app (op ⦋1⦌)
          (twoSimplexHomEdge1 τ_u h0 h2)) := by
  intro pAmb eAmb C₀ M_Z d₀ τ_u_amb τ_u
  let φ := ambientClassifierLabel p
  let a := coefficientObject qcPoint.{u}
  let v₀ := edgeVertex e 0
  let b₀ : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v₀
  have hBase : (coherentRealizationAdjunction.homEquiv S _) φ = pAmb :=
    Equiv.apply_symm_apply _ _
  let eCong : pullback (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) pAmb ≅
      (coherentUnstraightening φ a).left := pullback.congrHom rfl hBase.symm
  -- Lift `u_e` directly into `coherentUnstraighteningFiber φ a v₀`!
  let u_fib_map : (Δ[1] : SSet.{u + 2}) ⟶ coherentUnstraighteningFiber φ a v₀ :=
    pullback.lift
      (pullback.lift (u_e ≫ pullback.fst _ eAmb) (SSet.const v₀)
        (by rw [Category.assoc, pullback.condition, ← Category.assoc, hu_e, SSet.const_comp, SSet.const_comp]; rfl) ≫
        eCong.hom)
      (stdSimplex.isTerminalObj₀.from _)
      (by
        rw [Category.assoc]
        have hw : eCong.hom ≫ (coherentUnstraightening φ a).hom = pullback.snd _ pAmb := by
          dsimp only [eCong, pullback.congrHom]
          exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
        rw [hw, pullback.lift_snd, SSet.comp_const])
  let u_fib : (coherentUnstraighteningFiber φ a v₀) _⦋1⦌ := SSet.yonedaEquiv u_fib_map
  have h1S := coherentUnstraighteningFiberComparison_oneSimplex φ a v₀ u_fib
  dsimp only at h1S
  have hLab0 : coherentUnstraighteningLabel φ v₀ = op C₀ := evaluatedLabel_edgeVertex p e 0
  have hτ_eq : (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
      (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[1] : SSet.{u + 2})
        (coherentNerveVertex (coherentUnstraighteningLabel φ v₀)) (coherentNerveVertex a)
        (SSet.yonedaEquiv.symm ((coherentUnstraighteningFiberRightMappingIso φ a v₀).hom.app
          (op ⦋1⦌) u_fib))).val = τ_u_amb := by
    dsimp only [τ_u_amb]; congr 1
    rw [HigherToposTheory.rightMappingSpaceHomEquiv_val, ← SSet.yonedaEquiv_symm_comp,
      show SSet.yonedaEquiv.symm u_fib = u_fib_map from Equiv.symm_apply_apply _ _]
    change (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) Δ[1]
      (u_fib_map ≫ (coherentUnstraighteningFiberRightMappingIso φ a v₀).hom ≫
        pullback.fst _ _)).val = _
    rw [coherentUnstraighteningFiber_restriction]
    congr 2
    dsimp only [u_fib_map, eCong]
    rw [pullback.lift_fst_assoc, Category.assoc]
    have hF : (pullback.congrHom rfl hBase.symm).hom ≫
        pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
          ((coherentRealizationAdjunction.homEquiv S _) φ) =
        pullback.fst _ pAmb := by simp [pullback.congrHom]
    rw [hF, pullback.lift_fst]
  have h0Amb : (SSet.yonedaEquiv τ_u_amb).obj (thickObj 2 0) = op C₀ := by
    rw [← hτ_eq, ← hLab0]
    have hPt : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) ≫
        ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[1] : SSet.{u + 2})
            (coherentNerveVertex (coherentUnstraighteningLabel φ v₀)) (coherentNerveVertex a)
            (SSet.yonedaEquiv.symm ((coherentUnstraighteningFiberRightMappingIso φ a v₀).hom.app
              (op ⦋1⦌) u_fib))).val) =
        coherentUnstraighteningNervePoint (coherentUnstraighteningLabel φ v₀) := by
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
    rw [coherentNerveVertexEquiv_eval, stdSimplex_δ_eq_map, stdSimplex_δ_eq_map, ← stdSimplex.map_comp, yonedaEquiv_stdSimplex_map_comp_nerve]; rfl
  have h2Amb : (SSet.yonedaEquiv τ_u_amb).obj (thickObj 2 2) = op qcPoint.{u} := by
    rw [← hτ_eq]
    have hPt : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)) ≫
        ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[1] : SSet.{u + 2})
            (coherentNerveVertex (coherentUnstraighteningLabel φ v₀)) (coherentNerveVertex a)
            (SSet.yonedaEquiv.symm ((coherentUnstraighteningFiberRightMappingIso φ a v₀).hom.app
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
    rw [coherentNerveVertexEquiv_eval, stdSimplex_δ_eq_map, stdSimplex_δ_eq_map, ← stdSimplex.map_comp, yonedaEquiv_stdSimplex_map_comp_nerve]; rfl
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
  have h2 : (SSet.yonedaEquiv τ_u).obj (thickObj 2 2) = C₀ := by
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
  let e_u := twoSimplexHomEdge1 τ_u h0 h2
  have hu_fib_eq : u_fib_map = SSet.yonedaEquiv.symm e_u ≫
      eqToHom (by rw [hLab0]; rfl) ≫ coherentUnstraighteningFiberComparison φ a v₀ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change u_fib = (coherentUnstraighteningFiberComparison φ a v₀).app (op ⦋1⦌)
      ((eqToHom (by rw [hLab0]; rfl) : (qcPoint.{u} ⟶[SSet.{u + 2}] C₀) ⟶
        (coherentUnstraighteningLabel φ v₀ ⟶[SSet.{u + 2}] a)).app (op ⦋1⦌) e_u)
    rw [← h1S]; congr 1
    dsimp only [e_u]
    rw [← hOp]
    have hCong : ∀ {σ₁ σ₂ : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
        (hσ : σ₁ = σ₂)
        (ha1 : (SSet.yonedaEquiv σ₁).obj (thickObj 2 0) = coherentUnstraighteningLabel φ v₀)
        (hb1 : (SSet.yonedaEquiv σ₁).obj (thickObj 2 2) = a)
        (ha2 : (SSet.yonedaEquiv σ₂).obj (thickObj 2 0) = op C₀)
        (hb2 : (SSet.yonedaEquiv σ₂).obj (thickObj 2 2) = op qcPoint.{u}),
        (eqToHom (by rw [hLab0]; rfl) : (qcPoint.{u} ⟶[SSet.{u + 2}] C₀) ⟶
          (coherentUnstraighteningLabel φ v₀ ⟶[SSet.{u + 2}] a)).app (op ⦋1⦌)
          ((homMap (SSet.yonedaEquiv σ₂) ha2 hb2).app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge) =
        (homMap (SSet.yonedaEquiv σ₁) ha1 hb1).app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge := by
      rintro σ _ rfl ha1 hb1 ha2 hb2
      have h1 : (homMap (SSet.yonedaEquiv σ) ha2 hb2) ≫
          (eqToHom (by rw [hLab0]) : (op C₀ ⟶[SSet.{u + 2}] op qcPoint.{u}) ⟶
            (coherentUnstraighteningLabel φ v₀ ⟶[SSet.{u + 2}] a)) =
          homMap (SSet.yonedaEquiv σ) ha1 hb1 := by
        dsimp only [homMap]; simp only [Category.assoc, eqToHom_trans]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋1⦌)) thickTriangleEdge.{u + 2}.edge
    exact (hCong hτ_eq _ _ h0Amb h2Amb).symm
  apply pullback.hom_ext
  · let eRep := classifierOverAmbIso p qcPoint.{u} ≪≫ classifierCoefficientRepresentableIso p qcPoint.{u}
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
    have hLHS : (u_e ≫ coefficientPointEvalEdge p Z hZ hp e) ≫ pullback.fst Z.hom.hom e =
        u_fib_map ≫ pullback.fst (coherentUnstraightening φ a).hom b₀ ≫
          (coherentRepresentableUnstraighteningIso φ a).inv.left ≫
          ((coherentMarkedUnstraighteningFunctor φ).map
            (coefficientEvaluationAtVertex qcPoint.{u} qcPointZero.{u})).left.hom ≫
          (cartesianClassifierPullbackIso p).inv.left.hom ≫
          (cartesianClassifierTransport p Z hZ hp).left.hom := by
      dsimp only [coefficientPointEvalEdge]
      rw [Category.assoc, Category.assoc, pullback.lift_fst, coefficientPointEval_factor p Z hZ hp, heRep_hom]
      let pbPaste := IsPullback.paste_horiz
        (IsPullback.of_hasPullback (pullback.snd (simplicialOvercategoryProjection
          (coherentUnstraighteningNervePoint a)) pAmb) e)
        (IsPullback.of_hasPullback (simplicialOvercategoryProjection
          (coherentUnstraighteningNervePoint a)) pAmb)
      have hU_lift : u_e ≫ pbPaste.isoPullback.inv ≫ pullback.fst _ e =
          pullback.lift (u_e ≫ pullback.fst _ eAmb) (SSet.const v₀)
            (by rw [Category.assoc, pullback.condition, ← Category.assoc, hu_e, SSet.const_comp, SSet.const_comp]; rfl) := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst]
          have h1 := pbPaste.isoPullback_hom_fst
          have h2 := congrArg (pbPaste.isoPullback.inv ≫ ·) h1
          rw [Iso.inv_hom_id_assoc] at h2
          exact congrArg (u_e ≫ ·) h2.symm
        · simp only [Category.assoc, pullback.lift_snd]
          rw [pullback.condition]
          have hSnd := pbPaste.isoPullback_inv_snd
          rw [reassoc_of% hSnd, ← Category.assoc, hu_e, SSet.const_comp]
      have hU_fib : u_fib_map ≫ pullback.fst (coherentUnstraightening φ a).hom b₀ =
          pullback.lift (u_e ≫ pullback.fst _ eAmb) (SSet.const v₀)
            (by rw [Category.assoc, pullback.condition, ← Category.assoc, hu_e, SSet.const_comp, SSet.const_comp]; rfl) ≫
            eCong.hom := pullback.lift_fst _ _ _
      have hLeftEq : (u_e ≫ pbPaste.isoPullback.inv) ≫ pullback.fst _ e ≫ eCong.hom =
          u_fib_map ≫ pullback.fst (coherentUnstraightening φ a).hom b₀ := by
        rw [← Category.assoc, Category.assoc u_e, hU_lift, ← hU_fib]
      simp only [Category.assoc]
      calc u_e ≫ pbPaste.isoPullback.inv ≫ pullback.fst _ e ≫ eCong.hom ≫
            (coherentRepresentableUnstraighteningIso φ a).inv.left ≫
            ((coherentMarkedUnstraighteningFunctor φ).map
              (coefficientEvaluationAtVertex qcPoint.{u} qcPointZero.{u})).left.hom ≫
            (cartesianClassifierPullbackIso p).inv.left.hom ≫
            (cartesianClassifierTransport p Z hZ hp).left.hom
          = ((u_e ≫ pbPaste.isoPullback.inv) ≫ pullback.fst _ e ≫ eCong.hom) ≫
            (coherentRepresentableUnstraighteningIso φ a).inv.left ≫
            ((coherentMarkedUnstraighteningFunctor φ).map
              (coefficientEvaluationAtVertex qcPoint.{u} qcPointZero.{u})).left.hom ≫
            (cartesianClassifierPullbackIso p).inv.left.hom ≫
            (cartesianClassifierTransport p Z hZ hp).left.hom := by simp only [Category.assoc]
        _ = (u_fib_map ≫ pullback.fst (coherentUnstraightening φ a).hom b₀) ≫
            (coherentRepresentableUnstraighteningIso φ a).inv.left ≫
            ((coherentMarkedUnstraighteningFunctor φ).map
              (coefficientEvaluationAtVertex qcPoint.{u} qcPointZero.{u})).left.hom ≫
            (cartesianClassifierPullbackIso p).inv.left.hom ≫
            (cartesianClassifierTransport p Z hZ hp).left.hom := congrArg (· ≫ _) hLeftEq
        _ = _ := by simp only [Category.assoc]
    have hRep := coherentUnstraighteningFunctorFiberComparison_representable φ qcPoint.{u} v₀
    have hRepInv : coherentUnstraighteningFiberComparison φ a v₀ ≫
        pullback.fst (coherentUnstraightening φ a).hom b₀ ≫
        (coherentRepresentableUnstraighteningIso φ a).inv.left =
        coherentUnstraighteningFunctorFiberComparison φ (coefficientRepresentable qcPoint.{u}) v₀ ≫
        pullback.fst (coherentRepresentableUnstraightening φ a).hom b₀ := by
      have h1 := congrArg (· ≫ pullback.fst (coherentUnstraightening φ a).hom b₀ ≫
        (coherentRepresentableUnstraighteningIso φ a).inv.left) hRep
      dsimp only [vertexFiberMap, b₀] at h1
      have hC : (coherentRepresentableUnstraighteningIso φ a).hom.left ≫
          (coherentRepresentableUnstraighteningIso φ a).inv.left = 𝟙 _ :=
        congrArg Over.Hom.left (coherentRepresentableUnstraighteningIso φ a).hom_inv_id
      rw [Category.assoc, pullback.lift_fst_assoc, Category.assoc, hC, Category.comp_id] at h1
      exact h1.symm
    have hNatFib : coherentUnstraighteningFunctorFiberComparison φ (coefficientRepresentable qcPoint.{u}) v₀ ≫
        pullback.fst (coherentRepresentableUnstraightening φ a).hom b₀ ≫
        ((coherentMarkedUnstraighteningFunctor φ).map
          (coefficientEvaluationAtVertex qcPoint.{u} qcPointZero.{u})).left.hom =
        SimplicialPresheafDiagram.component
          (coefficientEvaluationAtVertexHom qcPoint.{u} qcPointZero.{u})
          (coherentUnstraighteningLabel φ v₀) ≫
        coherentUnstraighteningFunctorFiberComparison φ ambientMarkedEvaluation.{u + 1}.diagram v₀ ≫
        pullback.fst (evaluationFibration p).hom.hom b₀ := by
      have hNat := coherentFiberComparison_map φ
        (coefficientEvaluationAtVertexHom qcPoint.{u} qcPointZero.{u}) v₀
      have hF := congrArg (· ≫ pullback.fst (evaluationFibration p).hom.hom b₀) hNat
      have hPbFst : coherentFirstFiberMap v₀
            ((coherentUnstraighteningFunctor φ).map (coefficientEvaluationAtVertexHom qcPoint.{u} qcPointZero.{u})) ≫
          pullback.fst (evaluationFibration p).hom.hom b₀ =
          pullback.fst (coherentRepresentableUnstraightening φ a).hom b₀ ≫
            ((coherentMarkedUnstraighteningFunctor φ).map
              (coefficientEvaluationAtVertex qcPoint.{u} qcPointZero.{u})).left.hom :=
        pullback.lift_fst _ _ _
      rw [Category.assoc, hPbFst, Category.assoc] at hF
      exact hF
    have hEvCong : eqToHom (by rw [hLab0]; rfl) ≫
        SimplicialPresheafDiagram.component
          (coefficientEvaluationAtVertexHom qcPoint.{u} qcPointZero.{u})
          (coherentUnstraighteningLabel φ v₀) =
        evalPointHom C₀ ≫ eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦
          catInfinity.lift a.unop) hLab0.symm) := by
      have hGen : ∀ {x : ambientOppositeQuasicategories.{u + 1}} (hx : x = op C₀),
          eqToHom (by rw [hx]; rfl) ≫
            SimplicialPresheafDiagram.component
              (coefficientEvaluationAtVertexHom qcPoint.{u} qcPointZero.{u}) x =
          evalPointHom C₀ ≫ eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦
            catInfinity.lift a.unop) hx.symm) := by
        rintro _ rfl
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact coefficientEvaluationAtVertexHom_component_eq_evalPointHom C₀
      exact hGen hLab0
    have hMid : d₀ ≫ M_Z.sourceInclusion ≫ pullback.fst Z.hom.hom e =
        eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦ catInfinity.lift a.unop) hLab0.symm) ≫
        coherentUnstraighteningFunctorFiberComparison φ ambientMarkedEvaluation.{u + 1}.diagram v₀ ≫
        pullback.fst (evaluationFibration p).hom.hom b₀ ≫
        (cartesianClassifierPullbackIso p).inv.left.hom ≫
        (cartesianClassifierTransport p Z hZ hp).left.hom := by
      dsimp only [d₀]
      rw [Category.assoc]
      exact congrArg (eqToHom _ ≫ ·) (dFibEdge_comp_sourceInclusion_fst p Z hZ hp e)
    rw [hLHS, hu_fib_eq]
    rw [Category.assoc, Category.assoc, reassoc_of% hRepInv, reassoc_of% hNatFib,
      reassoc_of% hEvCong, ← hMid, ← SSet.yonedaEquiv_symm_comp]
    simp only [Category.assoc]; rfl
  · have hL : (u_e ≫ coefficientPointEvalEdge p Z hZ hp e) ≫ pullback.snd Z.hom.hom e =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      rw [Category.assoc]
      have hOver : coefficientPointEvalEdge p Z hZ hp e ≫ pullback.snd Z.hom.hom e =
          pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) eAmb := by
        dsimp only [coefficientPointEvalEdge]; rw [Category.assoc, pullback.lift_snd, IsPullback.isoPullback_inv_snd]
      rw [hOver, hu_e]
    have hR : SSet.yonedaEquiv.symm ((evalPointHom C₀ ≫ d₀ ≫ M_Z.sourceInclusion).app (op ⦋1⦌) e_u) ≫
        pullback.snd Z.hom.hom e = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, Category.assoc, Category.assoc]
      have hSrc : M_Z.sourceInclusion ≫ pullback.snd Z.hom.hom e =
          SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        dsimp only [M_Z, IntervalCorrespondence.ofEdge, IntervalCorrespondence.sourceInclusion]
        rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
      rw [hSrc, SSet.comp_const, SSet.comp_const, SSet.comp_const]
    exact hL.trans hR.symm

/-! ### Helper lemmas for `coefficientPointEval_edge_eq_twoSimplex` -/

private theorem opIso_inv_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (σ_amb : (Δ[n] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :
    stdSimplex.map f ≫ SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋n⦌))
      (SSet.yonedaEquiv σ_amb))) =
    SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋m⦌))
      (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.rev.map f) ≫ σ_amb)))) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
  have hRev : (catInfinity.{u + 1}).map f.op
      (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋n⦌)) (SSet.yonedaEquiv σ_amb))) =
      opObjEquiv ((catInfinity.{u + 1}).op.map (SimplexCategory.rev.map f).op
        ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋n⦌)) (SSet.yonedaEquiv σ_amb))) := by
    rw [SSet.op_map]
    exact congrArg (fun g : ⦋m⦌ ⟶ ⦋n⦌ ↦ (catInfinity.{u + 1}).map g.op
      (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋n⦌)) (SSet.yonedaEquiv σ_amb))))
      (SimplexCategory.rev_map_rev_map f).symm
  have hNat := (ConcreteCategory.congr_hom
    (catInfinity.oppositeIso.{u + 1}.inv.naturality (SimplexCategory.rev.map f).op)
    (SSet.yonedaEquiv σ_amb)).symm
  dsimp only [types_comp_apply, SimplexCategory.rev_obj] at hNat
  change (catInfinity.{u + 1}).map f.op _ = _
  refine hRev.trans ((congrArg opObjEquiv hNat).trans ?_)
  congr 2
  exact SSet.yonedaEquiv_naturality (SimplexCategory.rev.map f) σ_amb

private theorem rev_map_δ_fin3 (k : Fin 3) :
    SimplexCategory.rev.map (SimplexCategory.δ k) = SimplexCategory.δ k.rev := by
  ext j; fin_cases k <;> fin_cases j <;> rfl

private theorem rev_map_δ_fin4 (k : Fin 4) :
    SimplexCategory.rev.map (SimplexCategory.δ k) = SimplexCategory.δ k.rev := by
  ext j; fin_cases k <;> fin_cases j <;> rfl

private theorem rev_map_σ_fin2 (k : Fin 2) :
    SimplexCategory.rev.map (SimplexCategory.σ k) = SimplexCategory.σ k.rev := by
  ext j; fin_cases k <;> fin_cases j <;> rfl

private theorem opIso_inv_edge_hom {A B : SmallQuasicategory.{u + 1}}
    (e : CoherentNerveEdge (C := ambientOppositeQuasicategories.{u + 1}) (op B) (op A)) :
    let e_op : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
      SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋1⦌))
        (SSet.yonedaEquiv e.val)))
    ∀ (h0 : (SSet.yonedaEquiv e_op).obj (thickObj 1 0) = A)
      (h1 : (SSet.yonedaEquiv e_op).obj (thickObj 1 1) = B),
      (eqToHom (by rw [h0, h1]) :
        ((SSet.yonedaEquiv e_op).obj (thickObj 1 0) ⟶[SSet.{u + 2}]
          (SSet.yonedaEquiv e_op).obj (thickObj 1 1)) ⟶ (A ⟶[SSet.{u + 2}] B)).app (op ⦋0⦌)
        (((SSet.yonedaEquiv e_op).map (thickObj 1 0) (thickObj 1 1)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 1) 0 1 (by decide)))) =
      coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op B) (op A) e := by
  intro e_op h0 h1
  rw [coherentNerveEdgeEquiv_apply]
  have hRev : SSet.yonedaEquiv e.val =
      NativeCoherentOpposite.revForward.{u + 2} ⦋1⦌ ≫
        NativeCoherentOpposite.enrichedOp.map (SSet.yonedaEquiv e_op) := by
    dsimp only [e_op]; rw [Equiv.apply_symm_apply]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      catInfinity.oppositeIso.{u + 1}.inv_hom_id (op ⦋1⦌)) (SSet.yonedaEquiv e.val)).symm
  have hSubPath : ∀ p q : thickObj.{u + 2} 1 0 ⟶ thickObj.{u + 2} 1 1, p = q := fun p q ↦ by
    ext ⟨k⟩; fin_cases k
    · exact iff_of_true p.left q.left
    · exact iff_of_true p.right q.right
  have hPt : (SSet.unitHomEquiv (op B ⟶[SSet.{u + 2}] op A))
      (coherentIntervalPathIso.hom ≫
        homMap (SSet.yonedaEquiv e.val)
          ((coherentNerveEdge_source e.val).symm.trans e.property.1)
          ((coherentNerveEdge_target e.val).symm.trans e.property.2)) =
      (homMap (SSet.yonedaEquiv e.val)
        ((coherentNerveEdge_source e.val).symm.trans e.property.1)
        ((coherentNerveEdge_target e.val).symm.trans e.property.2)).app (op ⦋0⦌)
        (thickVert (thickPath.{u + 2} (n := 1) 0 1 (by decide))) := by
    have hIso : (coherentIntervalPathIso.{u + 2}.hom.app (op ⦋0⦌)) PUnit.unit =
        thickVert (thickPath.{u + 2} (n := 1) 0 1 (by decide)) :=
      ComposableArrows.ext₀ (hSubPath _ _)
    change ((coherentIntervalPathIso.hom ≫
      homMap (SSet.yonedaEquiv e.val)
        ((coherentNerveEdge_source e.val).symm.trans e.property.1)
        ((coherentNerveEdge_target e.val).symm.trans e.property.2)).app (op ⦋0⦌)) PUnit.unit = _
    simp only [NatTrans.comp_app, types_comp_apply, hIso]
  rw [hPt]
  have hComp := homMap_comp (F := NativeCoherentOpposite.revForward.{u + 2} ⦋1⦌)
    (G := NativeCoherentOpposite.enrichedOp.map (SSet.yonedaEquiv e_op))
    (H := SSet.yonedaEquiv e.val) hRev.symm
    (rfl : (NativeCoherentOpposite.revForward.{u + 2} ⦋1⦌).obj (thickObj 1 0) =
      Opposite.op (thickObj 1 1))
    (rfl : (NativeCoherentOpposite.revForward.{u + 2} ⦋1⦌).obj (thickObj 1 1) =
      Opposite.op (thickObj 1 0))
    (congrArg Opposite.op h1) (congrArg Opposite.op h0)
    ((coherentNerveEdge_source e.val).symm.trans e.property.1)
    ((coherentNerveEdge_target e.val).symm.trans e.property.2)
  rw [← hComp]
  have hPathRev : (homMap (NativeCoherentOpposite.revForward.{u + 2} ⦋1⦌)
        (rfl : (NativeCoherentOpposite.revForward.{u + 2} ⦋1⦌).obj (thickObj 1 0) = Opposite.op (thickObj 1 1))
        (rfl : (NativeCoherentOpposite.revForward.{u + 2} ⦋1⦌).obj (thickObj 1 1) = Opposite.op (thickObj 1 0))).app
        (op ⦋0⦌) (thickVert (thickPath.{u + 2} (n := 1) 0 1 (by decide))) =
      thickVert (thickPath.{u + 2} (n := 1) 0 1 (by decide)) :=
    ComposableArrows.ext₀ (hSubPath _ _)
  simp only [NatTrans.comp_app, types_comp_apply, hPathRev]
  rfl

private theorem edgeVertex_one_eq_coherentNerveVertex_target
    (eAmb : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :
    eAmb.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from
        op (ambientOppositeEdgeTarget eAmb)) := by
  have hv₁_eq : stdSimplex.δ (0 : Fin 2) ≫ eAmb = SSet.const (edgeVertex eAmb 1) := by
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]
  have hC1 : op (ambientOppositeEdgeTarget eAmb) =
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1} (edgeVertex eAmb 1) := by
    refine (Opposite.op_unop _).trans ?_
    change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv (edgeEndpointPoint eAmb 1)) = _
    rw [edgeEndpointPoint_one eAmb, hv₁_eq, SSet.yonedaEquiv_const]
  change edgeVertex eAmb 1 =
    (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).symm
      (op (ambientOppositeEdgeTarget eAmb))
  rw [hC1, Equiv.symm_apply_apply]

private theorem repEdgeCylinder_snd
    (eAmb : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (k₁ : (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget eAmb) _⦋0⦌) :
    IntervalCorrespondence.intervalEdge k₁ ≫ repEdgeCylinder eAmb ≫
      pullback.snd (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) eAmb =
    𝟙 (Δ[1] : SSet.{u + 2}) := by
  let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
  let a := coefficientObject qcPoint.{u}
  let pbId : (Over.pullback eAmb).obj (coherentUnstraightening ψ a) ≅
      Over.mk (pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) eAmb) :=
    (Over.pullback eAmb).mapIso (coherentUnstraighteningCounitIso a)
  have hCyl : repEdgeCylinder eAmb ≫
      pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) eAmb =
      snd (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget eAmb) (Δ[1] : SSet.{u + 2}) := by
    dsimp only [repEdgeCylinder]
    rw [Category.assoc, Category.assoc, Category.assoc]
    have h1 : pbId.hom.left ≫ pullback.snd (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint a)) eAmb =
        ((Over.pullback eAmb).obj (coherentUnstraightening ψ a)).hom := Over.w pbId.hom
    have h2 : ((Over.pullback eAmb).map (coherentRepresentableUnstraighteningIso ψ a).hom).left ≫
        ((Over.pullback eAmb).obj (coherentUnstraightening ψ a)).hom =
        ((Over.pullback eAmb).obj (coherentRepresentableUnstraightening ψ a)).hom :=
      Over.w ((Over.pullback eAmb).map (coherentRepresentableUnstraighteningIso ψ a).hom)
    have h3 : (forgetMarkedPullbackIso eAmb
          ((coherentMarkedUnstraighteningFunctor ψ).obj (markedRepresentable qcPoint.{u}))).hom.left ≫
        ((Over.pullback eAmb).obj (coherentRepresentableUnstraightening ψ a)).hom =
        ((Over.pullback (MarkedSSet.sharp.map eAmb)).obj
          ((coherentMarkedUnstraighteningFunctor ψ).obj (markedRepresentable qcPoint.{u}))).hom.hom :=
      Over.w (forgetMarkedPullbackIso eAmb
        ((coherentMarkedUnstraighteningFunctor ψ).obj (markedRepresentable qcPoint.{u}))).hom
    have h4 := congrArg MarkedSSet.Hom.hom (Over.w (markedDiagramEdgeCylinder eAmb (markedRepresentable qcPoint.{u})
      (MarkedSSet.sharp.obj (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget eAmb))
      (edgeThickeningDiagramHom_rep eAmb)))
    rw [h1, h2, h3]
    exact h4
  rw [hCyl]
  exact lift_snd _ _

private theorem homMk_eq_eqToHom_of_edge_eq_id {X : SSet.{v}} [X.Quasicategory]
    {x y z : X _⦋0⦌} (k : Edge x y) (hk : k.edge = (Edge.id z).edge) :
    ∃ hxy : x = y, homMk k = eqToHom (congrArg HomotopyCategory.mk hxy) := by
  have hxz : x = z := k.src_eq.symm.trans ((congrArg (X.δ 1) hk).trans (Edge.id z).src_eq)
  have hyz : y = z := k.tgt_eq.symm.trans ((congrArg (X.δ 0) hk).trans (Edge.id z).tgt_eq)
  refine ⟨hxz.trans hyz.symm, ?_⟩
  subst hxz; subst hyz
  obtain rfl := Edge.ext hk
  simp [HomotopyCategory.homMk_id]

set_option maxHeartbeats 800000 in
private theorem evalPoint_twoSimplexHomEdge1_tgt_eq
    {C₀ C₁ : SmallQuasicategory.{u + 1}}
    (eAmb : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (hC0 : C₀ = ambientOppositeEdgeSource eAmb)
    (hC1 : C₁ = ambientOppositeEdgeTarget eAmb)
    (τ_γ_amb : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (w₁ : (HigherToposTheory.rightMappingSpace
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C₁))
      (coherentNerveVertex (coefficientObject qcPoint.{u}))) _⦋0⦌)
    (hδ0_amb : stdSimplex.δ (0 : Fin 3) ≫ τ_γ_amb =
      (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
        (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[0] : SSet.{u + 2})
          (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C₁))
          (coherentNerveVertex (coefficientObject qcPoint.{u}))
          (SSet.yonedaEquiv.symm w₁)).val)
    (hδ2_amb : stdSimplex.δ (2 : Fin 3) ≫ τ_γ_amb = eAmb)
    (h0_γ : (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (opObjEquiv
      ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌)) (SSet.yonedaEquiv τ_γ_amb))))).obj
      (thickObj 2 0) = qcPoint.{u})
    (h2_γ : (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (opObjEquiv
      ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌)) (SSet.yonedaEquiv τ_γ_amb))))).obj
      (thickObj 2 2) = C₀) :
    let τ_γ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
      SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
        (SSet.yonedaEquiv τ_γ_amb)))
    let k₁ : (qcPoint.{u} ⟶[SSet.{u + 2}] C₁) _⦋0⦌ := fiberVertexHom qcPoint.{u} C₁ w₁
    let a₁ : (catInfinity.lift C₁) _⦋0⦌ := (evalPointHom C₁).app (op ⦋0⦌) k₁
    let F : C₁.1 ⟶ C₀.1 :=
      eqToHom (congrArg Subtype.val hC1) ≫ ambientOppositeEdgeFunctor eAmb ≫
        eqToHom (congrArg Subtype.val hC0.symm)
    ∃ (h1_γ : (SSet.yonedaEquiv τ_γ).obj (thickObj 2 1) = C₁),
      (catInfinity.lift C₀).δ (0 : Fin 2) ((evalPointHom C₀).app (op ⦋1⦌)
        (twoSimplexHomEdge1 τ_γ h0_γ h2_γ)) =
      ((SSet.uliftFunctor.{u + 2, u + 1}).map F).app (op ⦋0⦌) a₁ ∧
      a₁ = (evalPointHom C₁).app (op ⦋0⦌)
        ((eqToHom (by rw [h0_γ, h1_γ]) :
          ((SSet.yonedaEquiv τ_γ).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
            (SSet.yonedaEquiv τ_γ).obj (thickObj 2 1)) ⟶
          (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)).app (op ⦋0⦌)
          (((SSet.yonedaEquiv τ_γ).map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide))))) := by
  subst hC0; subst hC1
  intro τ_γ k₁ a₁ F
  have hF_eq : F = ambientOppositeEdgeFunctor eAmb := by
    dsimp only [F]; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [hF_eq]
  have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ τ_γ =
      SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋1⦌))
        (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ τ_γ_amb)))) := by
    change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ _ = _
    rw [opIso_inv_map, rev_map_δ_fin3]; rfl
  have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ τ_γ =
      SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋1⦌))
        (SSet.yonedaEquiv eAmb))) := by
    change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ _ = _
    rw [opIso_inv_map, rev_map_δ_fin3]; rw [← hδ2_amb]; rfl
  have hC1_γ : (SSet.yonedaEquiv τ_γ).obj (thickObj 2 1) = ambientOppositeEdgeTarget eAmb := by
    have hInv := ConcreteCategory.congr_hom (NatTrans.congr_app
      catInfinity.oppositeIso.{u + 1}.inv_hom_id (op ⦋2⦌)) (SSet.yonedaEquiv τ_γ_amb)
    have h1o := congrArg (fun G : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ ambientOppositeQuasicategories.{u + 1} ↦
      (G.obj (thickObj 2 1)).unop) hInv
    simp only [NatTrans.id_app, types_id_apply] at h1o
    refine h1o.trans ?_
    have hPt : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫ τ_γ_amb =
        SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from
          op (ambientOppositeEdgeTarget eAmb))) := by
      have hFact : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
        rw [stdSimplex_δ_eq_map, stdSimplex_δ_eq_map, ← stdSimplex.map_comp]
        congr 1; ext j; fin_cases j; rfl
      rw [hFact, Category.assoc, hδ2_amb, stdSimplex.δ_zero_eq_const, SSet.const_comp]
      exact congrArg SSet.const (edgeVertex_one_eq_coherentNerveVertex_target eAmb)
    have hV := congrArg (fun k : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} ↦
      (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1} (SSet.yonedaEquiv k)).unop) hPt
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at hV
    refine Eq.trans ?_ hV
    rw [coherentNerveVertexEquiv_eval, yonedaEquiv_stdSimplex_map_comp_nerve]; rfl
  have h01_eq_k1 :
      (eqToHom (by rw [h0_γ, hC1_γ]) :
        ((SSet.yonedaEquiv τ_γ).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
          (SSet.yonedaEquiv τ_γ).obj (thickObj 2 1)) ⟶
        (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget eAmb)).app (op ⦋0⦌)
        (((SSet.yonedaEquiv τ_γ).map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide)))) = k₁ := by
    let e_w₁ : CoherentNerveEdge (C := ambientOppositeQuasicategories.{u + 1})
        (op (ambientOppositeEdgeTarget eAmb)) (op qcPoint.{u}) :=
      ⟨(simplicialJoinStdIso.{u + 2} 0 0).inv ≫
          (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[0] : SSet.{u + 2})
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from
              op (ambientOppositeEdgeTarget eAmb)))
            (coherentNerveVertex (coefficientObject qcPoint.{u}))
            (SSet.yonedaEquiv.symm w₁)).val,
        by
          have h1 : stdSimplex.δ (1 : Fin 2) ≫
              (simplicialJoinStdIso.{u + 2} 0 0).inv =
              simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[0] := by
            rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
          change coherentNerveVertexEquiv _ (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ _)) = _
          rw [← Category.assoc, h1, (HigherToposTheory.rightMappingSpaceHomEquiv _ _ _ _).property.1]
          exact (congrArg (coherentNerveVertexEquiv _) (SSet.yonedaEquiv_const _)).trans
            (Equiv.apply_symm_apply _ _),
        by
          have h0 : stdSimplex.δ (0 : Fin 2) ≫
              (simplicialJoinStdIso.{u + 2} 0 0).inv =
              simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0] := by
            rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
          change coherentNerveVertexEquiv _ (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ _)) = _
          rw [← Category.assoc, h0, (HigherToposTheory.rightMappingSpaceHomEquiv _ _ _ _).property.2]
          exact (congrArg (coherentNerveVertexEquiv _) (SSet.yonedaEquiv_const _)).trans
            (Equiv.apply_symm_apply _ _)⟩
    have hFace2 : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τ_γ) =
        cosimplicialThickening.map (SimplexCategory.δ (2 : Fin 3)) ≫ SSet.yonedaEquiv τ_γ :=
      yonedaEquiv_stdSimplex_map_comp_nerve (SimplexCategory.δ (2 : Fin 3)) τ_γ
    have hEqF : SSet.yonedaEquiv (SSet.yonedaEquiv.symm (opObjEquiv
        ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋1⦌)) (SSet.yonedaEquiv e_w₁.val)))) =
        cosimplicialThickening.map (SimplexCategory.δ (2 : Fin 3)) ≫ SSet.yonedaEquiv τ_γ := by
      rw [← hFace2, hδ2, hδ0_amb]
    have hTransport : ∀ {G₁ G₂ : cosimplicialThickening.{u + 2}.obj ⦋1⦌ ⟶ catInfinitySimplicial.{u + 1}}
        (hG : G₁ = G₂) (ha1 : G₁.obj (thickObj 1 0) = qcPoint.{u})
        (hb1 : G₁.obj (thickObj 1 1) = ambientOppositeEdgeTarget eAmb)
        (ha2 : G₂.obj (thickObj 1 0) = qcPoint.{u})
        (hb2 : G₂.obj (thickObj 1 1) = ambientOppositeEdgeTarget eAmb),
        (eqToHom (by rw [ha2, hb2]) :
          (G₂.obj (thickObj 1 0) ⟶[SSet.{u + 2}] G₂.obj (thickObj 1 1)) ⟶
            (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget eAmb)).app (op ⦋0⦌)
          ((G₂.map (thickObj 1 0) (thickObj 1 1)).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 1) 0 1 (by decide)))) =
        (eqToHom (by rw [ha1, hb1]) :
          (G₁.obj (thickObj 1 0) ⟶[SSet.{u + 2}] G₁.obj (thickObj 1 1)) ⟶
            (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget eAmb)).app (op ⦋0⦌)
          ((G₁.map (thickObj 1 0) (thickObj 1 1)).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 1) 0 1 (by decide)))) := by
      rintro _ _ rfl _ _ _ _; rfl
    have hMap2 : ((cosimplicialThickening.map (SimplexCategory.δ (2 : Fin 3)) ≫ SSet.yonedaEquiv τ_γ).map
        (thickObj 1 0) (thickObj 1 1)).app (op ⦋0⦌) (thickVert (thickPath.{u + 2} (n := 1) 0 1 (by decide))) =
        ((SSet.yonedaEquiv τ_γ).map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide))) := by
      change ((SSet.yonedaEquiv τ_γ).map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌) _ = _
      congr 1; apply ComposableArrows.ext₀
      exact SimplicialThickening.Path.ext (Set.image_pair _ _ _)
    have hMain := opIso_inv_edge_hom e_w₁ (hEqF ▸ h0_γ) (hEqF ▸ hC1_γ)
    refine (congrArg _ hMap2.symm).trans
      ((hTransport hEqF (hEqF ▸ h0_γ) (hEqF ▸ hC1_γ) h0_γ hC1_γ).trans (hMain.trans ?_))
    dsimp only [k₁, fiberVertexHom]
    exact congrArg (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) _ _)
      (Subtype.ext (by simp [e_w₁, HigherToposTheory.rightMappingSpaceHomEquiv_val]))
  refine ⟨hC1_γ, ?_, congrArg ((evalPointHom (ambientOppositeEdgeTarget eAmb)).app (op ⦋0⦌)) h01_eq_k1.symm⟩
  have hComp := evalPointHom_eComp_right (ambientOppositeEdgeFunctor eAmb)
  have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app hComp (op ⦋0⦌)) k₁
  refine Eq.trans ?_ hApp
  rw [← SSet.δ_naturality_apply]
  change (evalPointHom (ambientOppositeEdgeSource eAmb)).app (op ⦋0⦌) _ =
    (evalPointHom (ambientOppositeEdgeSource eAmb)).app (op ⦋0⦌)
      ((lift (𝟙 (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget eAmb))
        (SSet.const ((catInfinity.homVertexEquiv (ambientOppositeEdgeTarget eAmb)
          (ambientOppositeEdgeSource eAmb)).symm (ambientOppositeEdgeFunctor eAmb))) ≫
        eComp SSet.{u + 2} qcPoint.{u} (ambientOppositeEdgeTarget eAmb)
          (ambientOppositeEdgeSource eAmb)).app (op ⦋0⦌) k₁)
  congr 1
  change (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeSource eAmb).δ (0 : Fin 2)
    ((eqToHom (by rw [h0_γ, h2_γ]) :
      ((SSet.yonedaEquiv τ_γ).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
        (SSet.yonedaEquiv τ_γ).obj (thickObj 2 2)) ⟶
      (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeSource eAmb)).app
      (op ⦋1⦌) (twoSimplexHomEdge τ_γ).edge) = _
  rw [← SSet.δ_naturality_apply, (twoSimplexHomEdge τ_γ).tgt_eq]
  have hP := thickeningVertexOfPath_comp (thickPath.{u + 2} (n := 2) 0 1 (by decide))
    (thickPath.{u + 2} (n := 2) 1 2 (by decide))
  have hLHS : ((SSet.yonedaEquiv τ_γ).map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
      (thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide) ≫
        thickPath.{u + 2} (n := 2) 1 2 (by decide))) =
      (eComp SSet.{u + 2} _ _ _).app (op ⦋0⦌)
        (((SSet.yonedaEquiv τ_γ).map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌)
          (thickVert (thickPath (n := 2) 0 1 (by decide))),
         ((SSet.yonedaEquiv τ_γ).map (thickObj 2 1) (thickObj 2 2)).app (op ⦋0⦌)
          (thickVert (thickPath (n := 2) 1 2 (by decide)))) := by
    have hY := congrArg (fun m ↦ SSet.yonedaEquiv
      (m ≫ (SSet.yonedaEquiv τ_γ).map (thickObj 2 0) (thickObj 2 2))) hP
    rw [Category.assoc, (SSet.yonedaEquiv τ_γ).map_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at hY
    have hThickComp : SSet.yonedaEquiv (thickeningVertexOfPath
        (thickPath.{u + 2} (n := 2) 0 1 (by decide) ≫ thickPath.{u + 2} (n := 2) 1 2 (by decide))) =
        thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide) ≫
          thickPath.{u + 2} (n := 2) 1 2 (by decide)) := Equiv.apply_symm_apply _ _
    have hThick01 : SSet.yonedaEquiv (thickeningVertexOfPath (thickPath.{u + 2} (n := 2) 0 1 (by decide))) =
        thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide)) := Equiv.apply_symm_apply _ _
    have hThick12 : SSet.yonedaEquiv (thickeningVertexOfPath (thickPath.{u + 2} (n := 2) 1 2 (by decide))) =
        thickVert (thickPath.{u + 2} (n := 2) 1 2 (by decide)) := Equiv.apply_symm_apply _ _
    have hTens : (((SSet.yonedaEquiv τ_γ).map (thickObj 2 0) (thickObj 2 1) ⊗ₘ
          (SSet.yonedaEquiv τ_γ).map (thickObj 2 1) (thickObj 2 2)).app (op ⦋0⦌))
        (SSet.yonedaEquiv (lift (thickeningVertexOfPath (thickPath.{u + 2} (n := 2) 0 1 (by decide)))
          (thickeningVertexOfPath (thickPath.{u + 2} (n := 2) 1 2 (by decide))))) =
        (((SSet.yonedaEquiv τ_γ).map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide))),
         ((SSet.yonedaEquiv τ_γ).map (thickObj 2 1) (thickObj 2 2)).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 2) 1 2 (by decide)))) := by
      rw [← SSet.yonedaEquiv_comp]
      apply Prod.ext
      · have h1 := congrArg SSet.yonedaEquiv (by
          rw [Category.assoc, tensorHom_fst, lift_fst_assoc] :
          (lift (thickeningVertexOfPath (thickPath.{u + 2} (n := 2) 0 1 (by decide)))
            (thickeningVertexOfPath (thickPath.{u + 2} (n := 2) 1 2 (by decide))) ≫
            ((SSet.yonedaEquiv τ_γ).map (thickObj 2 0) (thickObj 2 1) ⊗ₘ
              (SSet.yonedaEquiv τ_γ).map (thickObj 2 1) (thickObj 2 2))) ≫ fst _ _ =
          thickeningVertexOfPath (thickPath.{u + 2} (n := 2) 0 1 (by decide)) ≫
            (SSet.yonedaEquiv τ_γ).map (thickObj 2 0) (thickObj 2 1))
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, hThick01] at h1; exact h1
      · have h2 := congrArg SSet.yonedaEquiv (by
          rw [Category.assoc, tensorHom_snd, lift_snd_assoc] :
          (lift (thickeningVertexOfPath (thickPath.{u + 2} (n := 2) 0 1 (by decide)))
            (thickeningVertexOfPath (thickPath.{u + 2} (n := 2) 1 2 (by decide))) ≫
            ((SSet.yonedaEquiv τ_γ).map (thickObj 2 0) (thickObj 2 1) ⊗ₘ
              (SSet.yonedaEquiv τ_γ).map (thickObj 2 1) (thickObj 2 2))) ≫ snd _ _ =
          thickeningVertexOfPath (thickPath.{u + 2} (n := 2) 1 2 (by decide)) ≫
            (SSet.yonedaEquiv τ_γ).map (thickObj 2 1) (thickObj 2 2))
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, hThick12] at h2; exact h2
    exact (congrArg (((SSet.yonedaEquiv τ_γ).map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌))
      hThickComp.symm).trans (hY.symm.trans (congrArg ((eComp SSet.{u + 2} _ _ _).app (op ⦋0⦌)) hTens))
  refine (congrArg ((eqToHom (by rw [h0_γ, h2_γ]) :
    ((SSet.yonedaEquiv τ_γ).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
      (SSet.yonedaEquiv τ_γ).obj (thickObj 2 2)) ⟶
    (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeSource eAmb)).app (op ⦋0⦌)) hLHS).trans ?_
  have hKey : ∀ {A B C : SmallQuasicategory.{u + 1}} (hA : A = qcPoint.{u})
      (hB : B = ambientOppositeEdgeTarget eAmb) (hC : C = ambientOppositeEdgeSource eAmb)
      (x : (A ⟶[SSet.{u + 2}] B) _⦋0⦌) (y : (B ⟶[SSet.{u + 2}] C) _⦋0⦌),
      (eqToHom (by rw [hA, hB]) : (A ⟶[SSet.{u + 2}] B) ⟶
        (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget eAmb)).app (op ⦋0⦌) x = k₁ →
      (eqToHom (by rw [hB, hC]) : (B ⟶[SSet.{u + 2}] C) ⟶
        (ambientOppositeEdgeTarget eAmb ⟶[SSet.{u + 2}] ambientOppositeEdgeSource eAmb)).app (op ⦋0⦌) y =
        (catInfinity.homVertexEquiv (ambientOppositeEdgeTarget eAmb) (ambientOppositeEdgeSource eAmb)).symm
          (ambientOppositeEdgeFunctor eAmb) →
      (eqToHom (by rw [hA, hC]) : (A ⟶[SSet.{u + 2}] C) ⟶
        (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeSource eAmb)).app (op ⦋0⦌)
        ((eComp SSet.{u + 2} A B C).app (op ⦋0⦌) (x, y)) =
      (lift (𝟙 (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget eAmb))
        (SSet.const ((catInfinity.homVertexEquiv (ambientOppositeEdgeTarget eAmb)
          (ambientOppositeEdgeSource eAmb)).symm (ambientOppositeEdgeFunctor eAmb))) ≫
        eComp SSet.{u + 2} qcPoint.{u} (ambientOppositeEdgeTarget eAmb)
          (ambientOppositeEdgeSource eAmb)).app (op ⦋0⦌) k₁ := by
    rintro _ _ _ rfl rfl rfl x y hx hy
    simp only [eqToHom_refl, NatTrans.id_app, types_id_apply] at hx hy ⊢
    rw [hx, hy]
    dsimp only [NatTrans.comp_app, types_comp_apply]
    congr 1
    apply Prod.ext
    · have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (lift_fst (𝟙 (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget eAmb))
          (SSet.const ((catInfinity.homVertexEquiv (ambientOppositeEdgeTarget eAmb)
            (ambientOppositeEdgeSource eAmb)).symm (ambientOppositeEdgeFunctor eAmb)))) (op ⦋0⦌)) k₁
      exact h1.symm
    · have h2 := congrArg SSet.yonedaEquiv (by
        rw [Category.assoc, lift_snd, SSet.comp_const] :
        (SSet.yonedaEquiv.symm k₁ ≫ lift (𝟙 (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget eAmb))
          (SSet.const ((catInfinity.homVertexEquiv (ambientOppositeEdgeTarget eAmb)
            (ambientOppositeEdgeSource eAmb)).symm (ambientOppositeEdgeFunctor eAmb)))) ≫
          snd (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget eAmb)
            (ambientOppositeEdgeTarget eAmb ⟶[SSet.{u + 2}] ambientOppositeEdgeSource eAmb) =
        SSet.const ((catInfinity.homVertexEquiv (ambientOppositeEdgeTarget eAmb)
          (ambientOppositeEdgeSource eAmb)).symm (ambientOppositeEdgeFunctor eAmb)))
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h2
      exact h2.symm
  refine hKey h0_γ hC1_γ h2_γ _ _ h01_eq_k1 ?_
  · -- `1→2` of `τ_γ` is `δ 0 τ_γ = op(eAmb)` = `ambientOppositeEdgeFunctor eAmb`!
    let e_amb := ambientOppositeEdgeAsNerveEdge eAmb
    have hFace0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ τ_γ) =
        cosimplicialThickening.map (SimplexCategory.δ (0 : Fin 3)) ≫ SSet.yonedaEquiv τ_γ :=
      yonedaEquiv_stdSimplex_map_comp_nerve (SimplexCategory.δ (0 : Fin 3)) τ_γ
    have hEqF : SSet.yonedaEquiv (SSet.yonedaEquiv.symm (opObjEquiv
        ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋1⦌)) (SSet.yonedaEquiv e_amb.val)))) =
        cosimplicialThickening.map (SimplexCategory.δ (0 : Fin 3)) ≫ SSet.yonedaEquiv τ_γ := by
      rw [← hFace0, hδ0]; rfl
    have hTransport : ∀ {G₁ G₂ : cosimplicialThickening.{u + 2}.obj ⦋1⦌ ⟶ catInfinitySimplicial.{u + 1}}
        (hG : G₁ = G₂) (ha1 : G₁.obj (thickObj 1 0) = ambientOppositeEdgeTarget eAmb)
        (hb1 : G₁.obj (thickObj 1 1) = ambientOppositeEdgeSource eAmb)
        (ha2 : G₂.obj (thickObj 1 0) = ambientOppositeEdgeTarget eAmb)
        (hb2 : G₂.obj (thickObj 1 1) = ambientOppositeEdgeSource eAmb),
        (eqToHom (by rw [ha2, hb2]) :
          (G₂.obj (thickObj 1 0) ⟶[SSet.{u + 2}] G₂.obj (thickObj 1 1)) ⟶
            (ambientOppositeEdgeTarget eAmb ⟶[SSet.{u + 2}] ambientOppositeEdgeSource eAmb)).app (op ⦋0⦌)
          ((G₂.map (thickObj 1 0) (thickObj 1 1)).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 1) 0 1 (by decide)))) =
        (eqToHom (by rw [ha1, hb1]) :
          (G₁.obj (thickObj 1 0) ⟶[SSet.{u + 2}] G₁.obj (thickObj 1 1)) ⟶
            (ambientOppositeEdgeTarget eAmb ⟶[SSet.{u + 2}] ambientOppositeEdgeSource eAmb)).app (op ⦋0⦌)
          ((G₁.map (thickObj 1 0) (thickObj 1 1)).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 1) 0 1 (by decide)))) := by
      rintro _ _ rfl _ _ _ _; rfl
    have hMap0 : ((cosimplicialThickening.map (SimplexCategory.δ (0 : Fin 3)) ≫ SSet.yonedaEquiv τ_γ).map
        (thickObj 1 0) (thickObj 1 1)).app (op ⦋0⦌) (thickVert (thickPath.{u + 2} (n := 1) 0 1 (by decide))) =
        ((SSet.yonedaEquiv τ_γ).map (thickObj 2 1) (thickObj 2 2)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 1 2 (by decide))) := by
      change ((SSet.yonedaEquiv τ_γ).map (thickObj 2 1) (thickObj 2 2)).app (op ⦋0⦌) _ = _
      congr 1; apply ComposableArrows.ext₀
      exact SimplicialThickening.Path.ext (Set.image_pair _ _ _)
    have hMain := opIso_inv_edge_hom e_amb (hEqF ▸ hC1_γ) (hEqF ▸ h2_γ)
    refine (congrArg _ hMap0.symm).trans
      ((hTransport hEqF (hEqF ▸ hC1_γ) (hEqF ▸ h2_γ) hC1_γ h2_γ).trans (hMain.trans ?_))
    dsimp only [ambientOppositeEdgeFunctor]
    exact (Equiv.symm_apply_apply _ _).symm

set_option maxHeartbeats 400000 in
private theorem repEdgeCylinder_target_eq
    (eAmb : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (γ_e : (Δ[1] : SSet.{u + 2}) ⟶
      pullback (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) eAmb)
    (hγ_e : γ_e ≫ pullback.snd _ eAmb = 𝟙 (Δ[1] : SSet.{u + 2}))
    (hRepTarget :
      ∀ (e' : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
        (k₁ : (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget e') _⦋0⦌),
        let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
        let a := coefficientObject qcPoint.{u}
        let C₁ := ambientOppositeEdgeTarget e'
        let v₁ := edgeVertex e' 1
        have hId : (coherentRealizationAdjunction.homEquiv _ _) ψ = 𝟙 ambientOppositeCatInfinity.{u + 1} := by
          rw [Adjunction.homEquiv_apply, coherentRealizationAdjunction.right_triangle_components]
        let pbId0 := coherentUnstraighteningCounitIso a
        have hLab1 : coherentUnstraighteningLabel ψ v₁ = op C₁ := by
          have hT := coherentTranspose_vertex ψ v₁
          rw [hId] at hT
          have hEq := congrArg (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}) hT
          change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1} v₁ =
            coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
              ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).symm
                (coherentUnstraighteningLabel ψ v₁)) at hEq
          rw [Equiv.apply_symm_apply] at hEq
          have hv₁_eq : stdSimplex.δ (0 : Fin 2) ≫ e' = SSet.const v₁ := by
            rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]
          have hC1 : op C₁ = coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1} v₁ := by
            refine (Opposite.op_unop _).trans ?_
            change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
              (SSet.yonedaEquiv (edgeEndpointPoint e' 1)) = _
            rw [edgeEndpointPoint_one e', hv₁_eq, SSet.yonedaEquiv_const]
          exact hEq.symm.trans hC1.symm
        let w₁_fib : (coherentUnstraighteningFiber ψ a v₁) _⦋0⦌ :=
          (coherentUnstraighteningFiberComparison ψ a v₁).app (op ⦋0⦌)
            ((eqToHom (by rw [hLab1]; rfl) : (qcPoint.{u} ⟶[SSet.{u + 2}] C₁) ⟶
              (coherentUnstraighteningLabel ψ v₁ ⟶[SSet.{u + 2}] a)).app (op ⦋0⦌) k₁)
        stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge k₁ ≫ repEdgeCylinder e' =
          pullback.lift
            (SSet.yonedaEquiv.symm w₁_fib ≫ pullback.fst (coherentUnstraightening ψ a).hom (SSet.const v₁) ≫
              pbId0.hom.left)
            (SSet.const (stdSimplex.obj₀Equiv.symm 1))
            (by
              have hFstW : SSet.yonedaEquiv.symm w₁_fib ≫
                  pullback.fst (coherentUnstraightening ψ a).hom (SSet.const v₁) ≫
                  (coherentUnstraightening ψ a).hom = SSet.const v₁ := by
                rw [pullback.condition, ← Category.assoc, SSet.comp_const]
              have hPbW : pbId0.hom.left ≫ simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a) =
                  (coherentUnstraightening ψ a).hom := Over.w pbId0.hom
              rw [Category.assoc, Category.assoc, hPbW, hFstW, SSet.const_comp])) :
    let a := coefficientObject qcPoint.{u}
    let C₁ := ambientOppositeEdgeTarget eAmb
    let w₁ : (HigherToposTheory.rightMappingSpace (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C₁))
        (coherentNerveVertex a)) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (stdSimplex.δ (0 : Fin 2) ≫ γ_e ≫ pullback.fst _ eAmb) (𝟙 _)
        (by
          rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc (stdSimplex.δ (0 : Fin 2)),
            ← Category.assoc (stdSimplex.δ (0 : Fin 2) ≫ γ_e), Category.assoc (stdSimplex.δ (0 : Fin 2)),
            hγ_e, Category.comp_id, stdSimplex.δ_zero_eq_const, SSet.const_comp, Category.id_comp]
          exact congrArg SSet.const (edgeVertex_one_eq_coherentNerveVertex_target eAmb)))
    let k₁ : (qcPoint.{u} ⟶[SSet.{u + 2}] C₁) _⦋0⦌ := fiberVertexHom qcPoint.{u} C₁ w₁
    stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge k₁ ≫ repEdgeCylinder eAmb =
      stdSimplex.δ (0 : Fin 2) ≫ γ_e := by
  intro a C₁ w₁ k₁
  let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
  rw [hRepTarget eAmb k₁]
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    have hId : (coherentRealizationAdjunction.homEquiv _ _) ψ = 𝟙 ambientOppositeCatInfinity.{u + 1} := by
      rw [Adjunction.homEquiv_apply, coherentRealizationAdjunction.right_triangle_components]
    have hLab1_e : coherentUnstraighteningLabel ψ (edgeVertex eAmb 1) = op C₁ := by
      have hT := coherentTranspose_vertex ψ (edgeVertex eAmb 1)
      rw [hId] at hT
      have hEq := congrArg (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}) hT
      change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1} (edgeVertex eAmb 1) =
        coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
          ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).symm
            (coherentUnstraighteningLabel ψ (edgeVertex eAmb 1))) at hEq
      rw [Equiv.apply_symm_apply] at hEq
      have hV := congrArg (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1})
        (edgeVertex_one_eq_coherentNerveVertex_target eAmb)
      rw [Equiv.apply_symm_apply] at hV
      exact hEq.symm.trans hV
    let w₁' : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (coherentUnstraighteningLabel ψ (edgeVertex eAmb 1)))
        (coherentNerveVertex a)) _⦋0⦌ :=
      (eqToHom (by rw [hLab1_e]; rfl) :
        HigherToposTheory.rightMappingSpace (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C₁))
          (coherentNerveVertex a) ⟶
        HigherToposTheory.rightMappingSpace
          (coherentNerveVertex (coherentUnstraighteningLabel ψ (edgeVertex eAmb 1)))
          (coherentNerveVertex a)).app (op ⦋0⦌) w₁
    have hApp := coherentUnstraighteningFiberComparison_rightMapping_app ψ qcPoint.{u} (edgeVertex eAmb 1) w₁'
    have hFst := congrArg (fun m ↦ SSet.yonedaEquiv.symm m ≫
      pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
        (SSet.const (coherentNerveVertex (coherentUnstraighteningLabel ψ (edgeVertex eAmb 1))))) hApp
    have hW : SSet.yonedaEquiv.symm w₁ ≫ pullback.fst _ _ = stdSimplex.δ (0 : Fin 2) ≫ γ_e ≫ pullback.fst _ eAmb := by
      dsimp only [w₁]; rw [Equiv.symm_apply_apply, pullback.lift_fst]
    have hW' : SSet.yonedaEquiv.symm w₁' ≫
        pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
          (SSet.const (coherentNerveVertex (coherentUnstraighteningLabel ψ (edgeVertex eAmb 1)))) =
        SSet.yonedaEquiv.symm w₁ ≫ pullback.fst _ _ := by
      have key : ∀ {x : ambientOppositeQuasicategories.{u + 1}} (hx : x = op C₁),
          SSet.yonedaEquiv.symm
            ((eqToHom (by rw [hx]) :
              HigherToposTheory.rightMappingSpace (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C₁))
                (coherentNerveVertex a) ⟶
              HigherToposTheory.rightMappingSpace (coherentNerveVertex x) (coherentNerveVertex a)).app (op ⦋0⦌) w₁) ≫
            pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
              (SSet.const (coherentNerveVertex x)) =
          SSet.yonedaEquiv.symm w₁ ≫ pullback.fst _ _ := by
        rintro _ rfl; simp
      exact key hLab1_e
    have hCompFst : (coherentUnstraighteningFiberRightMappingIso ψ a (edgeVertex eAmb 1)).hom ≫
        pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
          (SSet.const (coherentNerveVertex (coherentUnstraighteningLabel ψ (edgeVertex eAmb 1)))) =
        pullback.fst (coherentUnstraightening ψ a).hom (SSet.const (edgeVertex eAmb 1)) ≫
        (coherentUnstraighteningCounitIso a).hom.left := by
      refine (coherentUnstraighteningFiber_restriction ψ a (edgeVertex eAmb 1)).trans ?_
      congr 1
      dsimp only [coherentUnstraighteningCounitIso, Over.isoMk, pullbackIdIso, Iso.trans_hom]
      simp [pullback.congrHom]
      rfl
    have hFibEq : (eqToHom (by rw [hLab1_e]; rfl) : (qcPoint.{u} ⟶[SSet.{u + 2}] C₁) ⟶
          (coherentUnstraighteningLabel ψ (edgeVertex eAmb 1) ⟶[SSet.{u + 2}] a)).app (op ⦋0⦌) k₁ =
        fiberVertexHom qcPoint.{u} (coherentUnstraighteningLabel ψ (edgeVertex eAmb 1)).unop w₁' := by
      have key : ∀ {x : ambientOppositeQuasicategories.{u + 1}} (hx : x = op C₁),
          (eqToHom (by rw [hx]; rfl) : (qcPoint.{u} ⟶[SSet.{u + 2}] C₁) ⟶
            (x ⟶[SSet.{u + 2}] a)).app (op ⦋0⦌) k₁ =
          fiberVertexHom qcPoint.{u} x.unop
            ((eqToHom (by rw [hx]) :
              HigherToposTheory.rightMappingSpace (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C₁))
                (coherentNerveVertex a) ⟶
              HigherToposTheory.rightMappingSpace (coherentNerveVertex x) (coherentNerveVertex a)).app (op ⦋0⦌) w₁) := by
        rintro _ rfl; simp only [eqToHom_refl, NatTrans.id_app, types_id_apply]; rfl
      exact key hLab1_e
    have hLHS_eq : SSet.yonedaEquiv.symm
        ((coherentUnstraighteningFiberComparison ψ a (edgeVertex eAmb 1)).app (op ⦋0⦌)
          ((eqToHom (by rw [hLab1_e]; rfl) : (qcPoint.{u} ⟶[SSet.{u + 2}] C₁) ⟶
            (coherentUnstraighteningLabel ψ (edgeVertex eAmb 1) ⟶[SSet.{u + 2}] a)).app (op ⦋0⦌) k₁)) ≫
        pullback.fst (coherentUnstraightening ψ a).hom (SSet.const (edgeVertex eAmb 1)) ≫
        (coherentUnstraighteningCounitIso a).hom.left =
        SSet.yonedaEquiv.symm w₁' ≫
          pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
            (SSet.const (coherentNerveVertex (coherentUnstraighteningLabel ψ (edgeVertex eAmb 1)))) := by
      rw [← hCompFst, ← Category.assoc, SSet.yonedaEquiv_symm_comp, hFibEq]
      exact hFst
    exact hLHS_eq.trans (hW'.trans hW)
  · rw [pullback.lift_snd, Category.assoc, hγ_e, Category.comp_id, stdSimplex.δ_zero_eq_const]

set_option maxHeartbeats 400000 in
private theorem evalPoint_twoSimplexHomEdge1_tgt_of_edge
    (eAmb : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (γ_e : (Δ[1] : SSet.{u + 2}) ⟶
      pullback (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) eAmb)
    (hγ_e : γ_e ≫ pullback.snd _ eAmb = 𝟙 (Δ[1] : SSet.{u + 2}))
    (h0_γ : (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (opObjEquiv
      ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
        (SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          (simplicialOvercategoryHomEquiv
            (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})) (Δ[1] : SSet.{u + 2})
            (γ_e ≫ pullback.fst _ eAmb)).val)))))).obj (thickObj 2 0) = qcPoint.{u})
    (h2_γ : (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (opObjEquiv
      ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
        (SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          (simplicialOvercategoryHomEquiv
            (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})) (Δ[1] : SSet.{u + 2})
            (γ_e ≫ pullback.fst _ eAmb)).val)))))).obj (thickObj 2 2) = ambientOppositeEdgeSource eAmb) :
    let a := coefficientObject qcPoint.{u}
    let C₀ := ambientOppositeEdgeSource eAmb
    let C₁ := ambientOppositeEdgeTarget eAmb
    let F := ambientOppositeEdgeFunctor eAmb
    let w₁ : (HigherToposTheory.rightMappingSpace (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C₁))
        (coherentNerveVertex a)) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (stdSimplex.δ (0 : Fin 2) ≫ γ_e ≫ pullback.fst _ eAmb) (𝟙 _)
        (by
          rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc (stdSimplex.δ (0 : Fin 2)),
            ← Category.assoc (stdSimplex.δ (0 : Fin 2) ≫ γ_e), Category.assoc (stdSimplex.δ (0 : Fin 2)),
            hγ_e, Category.comp_id, stdSimplex.δ_zero_eq_const, SSet.const_comp, Category.id_comp]
          exact congrArg SSet.const (edgeVertex_one_eq_coherentNerveVertex_target eAmb)))
    let k₁ : (qcPoint.{u} ⟶[SSet.{u + 2}] C₁) _⦋0⦌ := fiberVertexHom qcPoint.{u} C₁ w₁
    let a₁ : (catInfinity.lift C₁) _⦋0⦌ := (evalPointHom C₁).app (op ⦋0⦌) k₁
    let τ_γ_amb : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
      (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
        (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) (Δ[1] : SSet.{u + 2})
          (γ_e ≫ pullback.fst _ eAmb)).val
    let τ_γ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
      SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
        (SSet.yonedaEquiv τ_γ_amb)))
    ∃ (h1_γ : (SSet.yonedaEquiv τ_γ).obj (thickObj 2 1) = C₁),
      (catInfinity.lift C₀).δ (0 : Fin 2) ((evalPointHom C₀).app (op ⦋1⦌)
        (twoSimplexHomEdge1 τ_γ h0_γ h2_γ)) =
      ((SSet.uliftFunctor.{u + 2, u + 1}).map F).app (op ⦋0⦌) a₁ ∧
      a₁ = (evalPointHom C₁).app (op ⦋0⦌)
        ((eqToHom (by rw [h0_γ, h1_γ]) :
          ((SSet.yonedaEquiv τ_γ).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
            (SSet.yonedaEquiv τ_γ).obj (thickObj 2 1)) ⟶
          (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)).app (op ⦋0⦌)
          (((SSet.yonedaEquiv τ_γ).map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide))))) := by
  intro a C₀ C₁ F w₁ k₁ a₁ τ_γ_amb τ_γ
  have hδ0_amb : stdSimplex.δ (0 : Fin 3) ≫ τ_γ_amb =
      (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
        (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[0] : SSet.{u + 2})
          (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C₁))
          (coherentNerveVertex a) (SSet.yonedaEquiv.symm w₁)).val := by
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
    rw [CategoryTheory.Functor.map_id] at hNat
    have hMap : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) =
        SimplexCategory.δ (0 : Fin 3) := by ext j; fin_cases j <;> rfl
    rw [hMap] at hNat
    have hNat' : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{u + 2} 1 0).inv =
        (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso.{u + 2} 0 0)).2 hNat.symm
    dsimp only [τ_γ_amb]
    rw [← Category.assoc, hNat', Category.assoc, ← simplicialOvercategoryHomEquiv_naturality,
      HigherToposTheory.rightMappingSpaceHomEquiv_val]
    dsimp only [w₁]; rw [Equiv.symm_apply_apply]
    change _ = _ ≫ (simplicialOvercategoryHomEquiv _ _ (pullback.lift _ _ _ ≫ pullback.fst _ _)).val
    rw [pullback.lift_fst]
  have hδ2_amb : stdSimplex.δ (2 : Fin 3) ≫ τ_γ_amb = eAmb := by
    have hInl : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u + 2} 1 0).inv =
        simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0] := by
      rw [← cancel_mono (simplicialJoinStdIso.{u + 2} 1 0).hom, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    dsimp only [τ_γ_amb]
    rw [← Category.assoc, hInl, ← simplicialOvercategoryProjection_homEquiv,
      Category.assoc, pullback.condition, ← Category.assoc, hγ_e, Category.id_comp]
  exact evalPoint_twoSimplexHomEdge1_tgt_eq eAmb rfl rfl τ_γ_amb w₁ hδ0_amb hδ2_amb h0_γ h2_γ

set_option maxHeartbeats 800000 in
private theorem homMk_twoSimplexHomEdge1_eq_of_horn
    (eAmb : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (γ_e : (Δ[1] : SSet.{u + 2}) ⟶
      pullback (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) eAmb)
    (α : (Δ[2] : SSet.{u + 2}) ⟶
      pullback (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) eAmb)
    (k₁ : (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget eAmb) _⦋0⦌)
    (hα_δ1 : stdSimplex.δ (1 : Fin 3) ≫ α = γ_e)
    (hα_δ0 : stdSimplex.δ (0 : Fin 3) ≫ α = IntervalCorrespondence.intervalEdge k₁ ≫ repEdgeCylinder eAmb)
    (hα_snd : α ≫ pullback.snd _ eAmb = stdSimplex.σ (0 : Fin 2))
    (h0_u : (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (opObjEquiv
      ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
        (SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          (simplicialOvercategoryHomEquiv
            (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})) (Δ[1] : SSet.{u + 2})
            ((stdSimplex.δ (2 : Fin 3) ≫ α) ≫ pullback.fst _ eAmb)).val)))))).obj (thickObj 2 0) = qcPoint.{u})
    (h2_u : (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (opObjEquiv
      ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
        (SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          (simplicialOvercategoryHomEquiv
            (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})) (Δ[1] : SSet.{u + 2})
            ((stdSimplex.δ (2 : Fin 3) ≫ α) ≫ pullback.fst _ eAmb)).val)))))).obj (thickObj 2 2) =
      ambientOppositeEdgeSource eAmb)
    (hIdDeg :
      let γ_deg := IntervalCorrespondence.intervalEdge k₁ ≫ repEdgeCylinder eAmb
      let τ_deg_amb := (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
        (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))
          (Δ[1] : SSet.{u + 2}) (γ_deg ≫ pullback.fst _ eAmb)).val
      let H_deg := SSet.yonedaEquiv τ_deg_amb
      (H_deg.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge =
        (Edge.id ((H_deg.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge) :
    let a := coefficientObject qcPoint.{u}
    let C₀ := ambientOppositeEdgeSource eAmb
    let τ_γ_e : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
      SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
        (SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) (Δ[1] : SSet.{u + 2})
            (γ_e ≫ pullback.fst _ eAmb)).val))))
    let τ_u : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
      SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
        (SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) (Δ[1] : SSet.{u + 2})
            ((stdSimplex.δ (2 : Fin 3) ≫ α) ≫ pullback.fst _ eAmb)).val))))
    have : (catInfinity.lift C₀).Quasicategory := (quasicategory_ulift_iff C₀.1).2 C₀.2
    ∃ (h0_γ : (SSet.yonedaEquiv τ_γ_e).obj (thickObj 2 0) = qcPoint.{u})
      (h2_γ : (SSet.yonedaEquiv τ_γ_e).obj (thickObj 2 2) = C₀),
      let a_γ := (evalPointHom C₀).app (op ⦋1⦌) (twoSimplexHomEdge1 τ_γ_e h0_γ h2_γ)
      let a_u := (evalPointHom C₀).app (op ⦋1⦌) (twoSimplexHomEdge1 τ_u h0_u h2_u)
      (catInfinity.lift C₀).δ (1 : Fin 2) a_γ = (catInfinity.lift C₀).δ (1 : Fin 2) a_u ∧
      (catInfinity.lift C₀).δ (0 : Fin 2) a_u = (catInfinity.lift C₀).δ (0 : Fin 2) a_γ ∧
      ∀ {s t : (catInfinity.lift C₀) _⦋0⦌} (e_γ e_u : Edge s t),
        e_γ.edge = a_γ → e_u.edge = a_u → homMk e_γ = homMk e_u := by
  intro a C₀ τ_γ_e τ_u _
  let γ_deg := IntervalCorrespondence.intervalEdge k₁ ≫ repEdgeCylinder eAmb
  let σ3_amb : (Δ[3] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    (simplicialJoinStdIso.{u + 2} 2 0).inv ≫
      (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) (Δ[2] : SSet.{u + 2})
        (α ≫ pullback.fst _ eAmb)).val
  let σ3 : (Δ[3] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
    SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋3⦌))
      (SSet.yonedaEquiv σ3_amb)))
  have hσ3_face (k : Fin 4) :
      stdSimplex.δ k ≫ σ3 =
      SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
        (SSet.yonedaEquiv (stdSimplex.δ k.rev ≫ σ3_amb)))) := by
    change stdSimplex.map (SimplexCategory.δ k) ≫ _ = _
    rw [opIso_inv_map, rev_map_δ_fin4]; rfl
  have hσ3_amb_face (k : Fin 3) :
      stdSimplex.δ k.castSucc ≫ σ3_amb =
      (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
        (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) (Δ[1] : SSet.{u + 2})
          ((stdSimplex.δ k ≫ α) ≫ pullback.fst _ eAmb)).val := by
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (SimplexCategory.δ k) (𝟙 ⦋0⦌)
    rw [CategoryTheory.Functor.map_id] at hNat
    have hMap : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ k) (𝟙 ⦋0⦌) =
        SimplexCategory.δ k.castSucc := by
      ext j; fin_cases k <;> fin_cases j <;> rfl
    rw [hMap] at hNat
    have hNat' : stdSimplex.δ k.castSucc ≫ (simplicialJoinStdIso.{u + 2} 2 0).inv =
        (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ k ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso.{u + 2} 1 0)).2 hNat.symm
    dsimp only [σ3_amb]
    rw [← Category.assoc, hNat', Category.assoc, ← simplicialOvercategoryHomEquiv_naturality, Category.assoc]
  have hδ2_σ3 : stdSimplex.δ (2 : Fin 4) ≫ σ3 = τ_γ_e := by
    rw [hσ3_face 2]
    change SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3).castSucc ≫ σ3_amb)))) = _
    rw [hσ3_amb_face 1, hα_δ1]
  have hδ1_σ3 : stdSimplex.δ (1 : Fin 4) ≫ σ3 = τ_u := by
    rw [hσ3_face 1]
    change SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
      (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3).castSucc ≫ σ3_amb)))) = _
    rw [hσ3_amb_face 2]
  have hδ3_σ3 : stdSimplex.δ (3 : Fin 4) ≫ σ3 =
      SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
        (SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) (Δ[1] : SSet.{u + 2})
            (γ_deg ≫ pullback.fst _ eAmb)).val)))) := by
    rw [hσ3_face 3]
    change SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3).castSucc ≫ σ3_amb)))) = _
    rw [hσ3_amb_face 0, hα_δ0]
  have hδ0_σ3 : ∃ e_op : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u},
      stdSimplex.δ (0 : Fin 4) ≫ σ3 = stdSimplex.σ (1 : Fin 2) ≫ e_op := by
    refine ⟨SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋1⦌))
      (SSet.yonedaEquiv eAmb))), ?_⟩
    rw [hσ3_face 0]
    have hδ3_amb : stdSimplex.δ (3 : Fin 4) ≫ σ3_amb = stdSimplex.σ (0 : Fin 2) ≫ eAmb := by
      have hInl : stdSimplex.δ (3 : Fin 4) ≫ (simplicialJoinStdIso.{u + 2} 2 0).inv =
          simplicialJoinInl (Δ[2] : SSet.{u + 2}) Δ[0] := by
        rw [← cancel_mono (simplicialJoinStdIso.{u + 2} 2 0).hom, Category.assoc,
          Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      dsimp only [σ3_amb]
      rw [← Category.assoc, hInl, ← simplicialOvercategoryProjection_homEquiv,
        Category.assoc, pullback.condition, ← Category.assoc, hα_snd]
    change SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
      (SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ σ3_amb)))) = _
    rw [hδ3_amb]
    symm
    change stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ _ = _
    rw [opIso_inv_map, rev_map_σ_fin2]; rfl
  have hC0_σ3 : (SSet.yonedaEquiv σ3).obj (thickObj 3 0) = qcPoint.{u} := by
    have h1 := congrArg (fun G : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ catInfinitySimplicial.{u + 1} ↦
      G.obj (thickObj 2 0)) ((yonedaEquiv_stdSimplex_map_comp_nerve (SimplexCategory.δ (1 : Fin 4)) σ3).symm.trans
        (congrArg SSet.yonedaEquiv hδ1_σ3))
    exact h1.trans h0_u
  have hC3_σ3 : (SSet.yonedaEquiv σ3).obj (thickObj 3 3) = C₀ := by
    have h1 := congrArg (fun G : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ catInfinitySimplicial.{u + 1} ↦
      G.obj (thickObj 2 2)) ((yonedaEquiv_stdSimplex_map_comp_nerve (SimplexCategory.δ (1 : Fin 4)) σ3).symm.trans
        (congrArg SSet.yonedaEquiv hδ1_σ3))
    exact h1.trans h2_u
  have h0_γ : (SSet.yonedaEquiv τ_γ_e).obj (thickObj 2 0) = qcPoint.{u} := by
    rw [← hδ2_σ3, stdSimplex_δ_eq_map, yonedaEquiv_stdSimplex_map_comp_nerve]; exact hC0_σ3
  have h2_γ : (SSet.yonedaEquiv τ_γ_e).obj (thickObj 2 2) = C₀ := by
    rw [← hδ2_σ3, stdSimplex_δ_eq_map, yonedaEquiv_stdSimplex_map_comp_nerve]; exact hC3_σ3
  obtain ⟨ha₂, ha₀, ha₁, ha₃, hha₂, hha₀, hha₁, hha₃, hSqEval⟩ :=
    catInfinity_threeSimplex_square_evalPoint σ3 hC0_σ3
  have : (catInfinity.lift ((SSet.yonedaEquiv σ3).obj (thickObj 3 3))).Quasicategory :=
    (quasicategory_ulift_iff _).2 ((SSet.yonedaEquiv σ3).obj (thickObj 3 3)).2
  have hEd₀ : ∃ z, ha₀.edge = (Edge.id z).edge := by
    obtain ⟨e_op, he_op⟩ := hδ0_σ3
    have hIdEdge := twoSimplexHomEdge_of_σ_one e_op
    have hT : ∃ z₀, twoSimplexHomEdge1 (stdSimplex.δ (0 : Fin 4) ≫ σ3)
        (A := (SSet.yonedaEquiv σ3).obj (thickObj 3 1))
        (B := (SSet.yonedaEquiv σ3).obj (thickObj 3 3))
        (by rw [stdSimplex_δ_eq_map, yonedaEquiv_stdSimplex_map_comp_nerve]; rfl)
        (by rw [stdSimplex_δ_eq_map, yonedaEquiv_stdSimplex_map_comp_nerve]; rfl) = (Edge.id z₀).edge := by
      have hCong : ∀ {σ₁ σ₂ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}} (hσ : σ₁ = σ₂)
          {A B : SmallQuasicategory.{u + 1}}
          (ha : (SSet.yonedaEquiv σ₁).obj (thickObj 2 0) = A)
          (hb : (SSet.yonedaEquiv σ₁).obj (thickObj 2 2) = B),
          (∃ z, (twoSimplexHomEdge σ₂).edge = (Edge.id z).edge) →
          ∃ z₀, twoSimplexHomEdge1 σ₁ ha hb = (Edge.id z₀).edge := by
        rintro σ₁ _ rfl A B ha hb ⟨z, hId⟩
        let fEq : ((SSet.yonedaEquiv σ₁).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
            (SSet.yonedaEquiv σ₁).obj (thickObj 2 2)) ⟶ (A ⟶[SSet.{u + 2}] B) :=
          eqToHom (by rw [ha, hb])
        refine ⟨fEq.app (op ⦋0⦌) z, ?_⟩
        change fEq.app (op ⦋1⦌) (twoSimplexHomEdge σ₁).edge = _
        rw [hId]
        exact congrArg Edge.edge (Edge.map_id z fEq)
      exact hCong he_op _ _ ⟨_, hIdEdge⟩
    obtain ⟨z₀, hz₀⟩ := hT
    rw [hha₀, hz₀]
    exact ⟨_, by rw [← Edge.map_edge]; exact congrArg Edge.edge (Edge.map_id z₀ _)⟩
  have hEd₃ : ∃ z, ha₃.edge = (Edge.id z).edge := by
    have hT : ∃ z₃, twoSimplexHomEdge1 (stdSimplex.δ (3 : Fin 4) ≫ σ3)
        (A := qcPoint.{u}) (B := (SSet.yonedaEquiv σ3).obj (thickObj 3 2))
        (by rw [stdSimplex_δ_eq_map, yonedaEquiv_stdSimplex_map_comp_nerve]; exact hC0_σ3)
        (by rw [stdSimplex_δ_eq_map, yonedaEquiv_stdSimplex_map_comp_nerve]; rfl) = (Edge.id z₃).edge := by
      let τ_d_amb := (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
        (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) (Δ[1] : SSet.{u + 2})
          (γ_deg ≫ pullback.fst _ eAmb)).val
      have hOpD := oppositeIso_twoSimplexHomEdge_eq τ_d_amb
        (A := qcPoint.{u}) (B := (SSet.yonedaEquiv σ3).obj (thickObj 3 2))
        (by
          have h1 := congrArg (fun G : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ catInfinitySimplicial.{u + 1} ↦
            op (G.obj (thickObj 2 2))) ((yonedaEquiv_stdSimplex_map_comp_nerve (SimplexCategory.δ (3 : Fin 4)) σ3).symm.trans
              (congrArg SSet.yonedaEquiv hδ3_σ3))
          have hInv := ConcreteCategory.congr_hom (NatTrans.congr_app
            catInfinity.oppositeIso.{u + 1}.inv_hom_id (op ⦋2⦌)) (SSet.yonedaEquiv τ_d_amb)
          have h0o := congrArg (fun G : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ ambientOppositeQuasicategories.{u + 1} ↦
            G.obj (thickObj 2 0)) hInv
          simp only [NatTrans.id_app, types_id_apply] at h0o
          rw [← h0o]; exact h1.symm)
        (by
          have h1 := congrArg (fun G : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ catInfinitySimplicial.{u + 1} ↦
            op (G.obj (thickObj 2 0))) ((yonedaEquiv_stdSimplex_map_comp_nerve (SimplexCategory.δ (3 : Fin 4)) σ3).symm.trans
              (congrArg SSet.yonedaEquiv hδ3_σ3))
          have hInv := ConcreteCategory.congr_hom (NatTrans.congr_app
            catInfinity.oppositeIso.{u + 1}.inv_hom_id (op ⦋2⦌)) (SSet.yonedaEquiv τ_d_amb)
          have h2o := congrArg (fun G : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ ambientOppositeQuasicategories.{u + 1} ↦
            G.obj (thickObj 2 2)) hInv
          simp only [NatTrans.id_app, types_id_apply] at h2o
          rw [← h2o]; exact h1.symm.trans (congrArg Opposite.op hC0_σ3))
      have hCong : ∀ {σ₁ σ₂ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}} (hσ : σ₁ = σ₂)
          {A B : SmallQuasicategory.{u + 1}}
          (ha : (SSet.yonedaEquiv σ₁).obj (thickObj 2 0) = A)
          (hb : (SSet.yonedaEquiv σ₁).obj (thickObj 2 2) = B),
          (∃ z, twoSimplexHomEdge1 σ₂ (hσ ▸ ha) (hσ ▸ hb) = (Edge.id z).edge) →
          ∃ z, twoSimplexHomEdge1 σ₁ ha hb = (Edge.id z).edge := by
        rintro _ _ rfl _ _ _ _ h; exact h
      refine hCong hδ3_σ3 _ _ ?_
      rw [← hOpD]
      dsimp only [homMap, NatTrans.comp_app, types_comp_apply]
      rw [hIdDeg]
      exact ⟨_, by rw [← Edge.map_edge]; exact congrArg Edge.edge (Edge.map_id _ _)⟩
    obtain ⟨z₃, hz₃⟩ := hT
    rw [hha₃, hz₃]
    exact ⟨_, by rw [← Edge.map_edge]; exact congrArg Edge.edge (Edge.map_id z₃ _)⟩
  obtain ⟨z₀, hz₀⟩ := hEd₀
  obtain ⟨z₃, hz₃⟩ := hEd₃
  obtain ⟨hEqTgt₀, hha₀_eq⟩ := homMk_eq_eqToHom_of_edge_eq_id ha₀ hz₀
  obtain ⟨hEqTgt₃, hha₃_eq⟩ := homMk_eq_eqToHom_of_edge_eq_id ha₃ hz₃
  rw [hha₀_eq, hha₃_eq] at hSqEval
  let a_γ := (evalPointHom C₀).app (op ⦋1⦌) (twoSimplexHomEdge1 τ_γ_e h0_γ h2_γ)
  let a_u := (evalPointHom C₀).app (op ⦋1⦌) (twoSimplexHomEdge1 τ_u h0_u h2_u)
  have hEq2 : (eqToHom (congrArg catInfinity.lift hC3_σ3)).app (op ⦋1⦌) ha₂.edge = a_γ := by
    have hGen : ∀ {X : SmallQuasicategory.{u + 1}} (hX : X = C₀)
        {σ_f : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}} (hσ : σ_f = τ_γ_e)
        (h0f : (SSet.yonedaEquiv σ_f).obj (thickObj 2 0) = qcPoint.{u})
        (h2f : (SSet.yonedaEquiv σ_f).obj (thickObj 2 2) = X),
        (eqToHom (congrArg catInfinity.lift hX)).app (op ⦋1⦌)
          ((evalPointHom X).app (op ⦋1⦌) (twoSimplexHomEdge1 σ_f h0f h2f)) = a_γ := by
      rintro _ rfl _ rfl _ _; rfl
    rw [hha₂]; exact hGen hC3_σ3 hδ2_σ3 _ _
  have hEq1 : (eqToHom (congrArg catInfinity.lift hC3_σ3)).app (op ⦋1⦌) ha₁.edge = a_u := by
    have hGen : ∀ {X : SmallQuasicategory.{u + 1}} (hX : X = C₀)
        {σ_f : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}} (hσ : σ_f = τ_u)
        (h0f : (SSet.yonedaEquiv σ_f).obj (thickObj 2 0) = qcPoint.{u})
        (h2f : (SSet.yonedaEquiv σ_f).obj (thickObj 2 2) = X),
        (eqToHom (congrArg catInfinity.lift hX)).app (op ⦋1⦌)
          ((evalPointHom X).app (op ⦋1⦌) (twoSimplexHomEdge1 σ_f h0f h2f)) = a_u := by
      rintro _ rfl _ rfl _ _; rfl
    rw [hha₁]; exact hGen hC3_σ3 hδ1_σ3 _ _
  have hEu_src : (catInfinity.lift C₀).δ (1 : Fin 2) a_γ = (catInfinity.lift C₀).δ (1 : Fin 2) a_u := by
    have key : ∀ {X : SmallQuasicategory.{u + 1}} (hX : X = C₀)
        {x y : (catInfinity.lift X) _⦋1⦌}
        (hxy : (catInfinity.lift X).δ (1 : Fin 2) x = (catInfinity.lift X).δ (1 : Fin 2) y),
        (catInfinity.lift C₀).δ (1 : Fin 2) ((eqToHom (congrArg catInfinity.lift hX)).app (op ⦋1⦌) x) =
        (catInfinity.lift C₀).δ (1 : Fin 2) ((eqToHom (congrArg catInfinity.lift hX)).app (op ⦋1⦌) y) := by
      rintro _ rfl _ _ h; exact h
    rw [← hEq2, ← hEq1]
    exact key hC3_σ3 (ha₂.src_eq.trans ha₁.src_eq.symm)
  have hEu_tgt_eq : (catInfinity.lift C₀).δ (0 : Fin 2) a_u = (catInfinity.lift C₀).δ (0 : Fin 2) a_γ := by
    have key : ∀ {X : SmallQuasicategory.{u + 1}} (hX : X = C₀)
        {x y : (catInfinity.lift X) _⦋1⦌}
        (hxy : (catInfinity.lift X).δ (0 : Fin 2) x = (catInfinity.lift X).δ (0 : Fin 2) y),
        (catInfinity.lift C₀).δ (0 : Fin 2) ((eqToHom (congrArg catInfinity.lift hX)).app (op ⦋1⦌) x) =
        (catInfinity.lift C₀).δ (0 : Fin 2) ((eqToHom (congrArg catInfinity.lift hX)).app (op ⦋1⦌) y) := by
      rintro _ rfl _ _ h; exact h
    rw [← hEq1, ← hEq2]
    exact key hC3_σ3 (ha₁.tgt_eq.trans (hEqTgt₃.trans (hEqTgt₀.symm.trans ha₂.tgt_eq.symm)))
  refine ⟨h0_γ, h2_γ, hEu_src, hEu_tgt_eq, ?_⟩
  intro s t e_γ e_u he_γ he_u
  have hCast : ∀ {X Y : SmallQuasicategory.{u + 1}} (hXY : X = Y)
      {s0 t₁ t₂ t₀ : (catInfinity.lift X) _⦋0⦌}
      (ht₁ : t₁ = t₀) (ht₂ : t₂ = t₀)
      (m₁ : Edge s0 t₁) (m₂ : Edge s0 t₂)
      (hK : homMk m₁ ≫ eqToHom (congrArg HomotopyCategory.mk ht₁) =
        homMk m₂ ≫ eqToHom (congrArg HomotopyCategory.mk ht₂))
      {a0 b0 : (catInfinity.lift Y) _⦋0⦌} (n₁ n₂ : Edge a0 b0),
      n₁.edge = (eqToHom (congrArg catInfinity.lift hXY)).app (op ⦋1⦌) m₁.edge →
      n₂.edge = (eqToHom (congrArg catInfinity.lift hXY)).app (op ⦋1⦌) m₂.edge →
      homMk n₁ = homMk n₂ := by
    rintro X _ rfl s0 t₁ t₂ t₀ rfl rfl m₁ m₂ hK a0 b0 n₁ n₂ hm₁ hm₂
    simp only [eqToHom_refl, NatTrans.id_app, types_id_apply, Category.comp_id] at hK hm₁ hm₂
    obtain rfl : a0 = s0 := n₁.src_eq.symm.trans ((congrArg ((catInfinity.lift X).δ 1) hm₁).trans m₁.src_eq)
    obtain rfl : b0 = t₂ := n₁.tgt_eq.symm.trans ((congrArg ((catInfinity.lift X).δ 0) hm₁).trans m₁.tgt_eq)
    obtain rfl := Edge.ext hm₁
    obtain rfl := Edge.ext hm₂
    exact hK
  exact hCast hC3_σ3 hEqTgt₀ hEqTgt₃ ha₂ ha₁ hSqEval e_γ e_u (he_γ.trans hEq2.symm) (he_u.trans hEq1.symm)

set_option maxHeartbeats 1600000 in
/-- **Main edge-transport theorem (`coefficientPointEval_edge_eq_twoSimplex` / `H_D_edge_eq_twoSimplex`).**
For any edge `γ : Δ[1] ⟶ P_0_amb` lying over `e : Δ[1] ⟶ S` and any associated right functor
`(g_Z, J_Z, hJ_Z)` of `M_Z = IntervalCorrespondence.ofEdge Z.hom.hom e`, the edge
`γ_M : Δ[1] ⟶ M_Z.total` obtained by applying `coefficientPointEval p Z hZ hp` to `γ`
factors in `Ho(M_Z.total)` as:
`homMk γ_M = M_Z.sourceInclusion (d₀ (homMk e_γ) ≫ θ_F.hom.app (mk a₁)) ≫ homMk (J_Z.edge (d₁ a₁))`
where `θ_F` is the natural isomorphism from `exists_dFib_edge_transport` and `e_γ` is the
evaluated `twoSimplexHomEdge` of the 2-simplex `τ_γ : Δ[2] ⟶ largeCatInfinity` underlying `γ`! -/
theorem coefficientPointEval_edge_eq_twoSimplex {S : SSet.{u + 2}}
    (p : S ⟶ (largeCatInfinity.{u}).op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hp : CartesianFibrationClassifiedBy Z p)
    (e : (Δ[1] : SSet.{u + 2}) ⟶ S)
    {g_Z : pullback Z.hom.hom (edgeEndpointPoint e 1) ⟶ pullback Z.hom.hom (edgeEndpointPoint e 0)}
    (J_Z : (IntervalCorrespondence.ofEdge Z.hom.hom e).Cylinder
      (g_Z ≫ (IntervalCorrespondence.ofEdge Z.hom.hom e).sourceInclusion)
      (IntervalCorrespondence.ofEdge Z.hom.hom e).targetInclusion)
    (hJ_Z : ∀ y : (pullback Z.hom.hom (edgeEndpointPoint e 1)) _⦋0⦌,
      IsCartesianEdge (IntervalCorrespondence.ofEdge Z.hom.hom e).projection
        (IntervalCorrespondence.intervalEdge y ≫ J_Z.hom))
    (γ : (Δ[1] : SSet.{u + 2}) ⟶ pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})))
      (p ≫ catInfinity.oppositeIso.{u + 1}.hom))
    (hγ : γ ≫ pullback.snd _ _ = e)
    (hRepTarget :
      ∀ (e' : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
        (k₁ : (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget e') _⦋0⦌),
        let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
        let a := coefficientObject qcPoint.{u}
        let C₁ := ambientOppositeEdgeTarget e'
        let v₁ := edgeVertex e' 1
        let hId : (coherentRealizationAdjunction.homEquiv _ _) ψ = 𝟙 ambientOppositeCatInfinity.{u + 1} := by
          rw [Adjunction.homEquiv_apply, coherentRealizationAdjunction.right_triangle_components]
        let pbId0 : coherentUnstraightening ψ a ≅
            Over.mk (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) :=
          coherentUnstraighteningCounitIso a
        have hLab1 : coherentUnstraighteningLabel ψ v₁ = op C₁ := by
          have hT := coherentTranspose_vertex ψ v₁
          rw [hId] at hT
          have hEq := congrArg (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}) hT
          change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1} v₁ =
            coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
              ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).symm
                (coherentUnstraighteningLabel ψ v₁)) at hEq
          rw [Equiv.apply_symm_apply] at hEq
          have hv₁_eq : stdSimplex.δ (0 : Fin 2) ≫ e' = SSet.const v₁ := by
            rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]
          have hC1 : op C₁ = coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1} v₁ := by
            refine (Opposite.op_unop _).trans ?_
            change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
              (SSet.yonedaEquiv (edgeEndpointPoint e' 1)) = _
            rw [edgeEndpointPoint_one e', hv₁_eq, SSet.yonedaEquiv_const]
          exact hEq.symm.trans hC1.symm
        let w₁_fib : (coherentUnstraighteningFiber ψ a v₁) _⦋0⦌ :=
          (coherentUnstraighteningFiberComparison ψ a v₁).app (op ⦋0⦌)
            ((eqToHom (by rw [hLab1]; rfl) : (qcPoint.{u} ⟶[SSet.{u + 2}] C₁) ⟶
              (coherentUnstraighteningLabel ψ v₁ ⟶[SSet.{u + 2}] a)).app (op ⦋0⦌) k₁)
        stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge k₁ ≫ repEdgeCylinder e' =
          pullback.lift
            (SSet.yonedaEquiv.symm w₁_fib ≫ pullback.fst (coherentUnstraightening ψ a).hom (SSet.const v₁) ≫
              pbId0.hom.left)
            (SSet.const (stdSimplex.obj₀Equiv.symm 1))
            (by
              rw [Category.assoc, Category.assoc]
              have hW : pbId0.hom.left ≫
                  simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a) =
                  (coherentUnstraightening ψ a).hom := Over.w pbId0.hom
              rw [hW, pullback.condition, SSet.comp_const, SSet.const_comp]; rfl))
    (hRepTwoSimplex :
      ∀ (e' : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
        (k₁ : (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget e') _⦋0⦌),
        let γ_deg := IntervalCorrespondence.intervalEdge k₁ ≫ repEdgeCylinder e'
        let τ_deg_amb : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
          (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
            (simplicialOvercategoryHomEquiv
              (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))
              (Δ[1] : SSet.{u + 2}) (γ_deg ≫ pullback.fst _ e')).val
        let H_deg : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ ambientOppositeQuasicategories.{u + 1} :=
          SSet.yonedaEquiv τ_deg_amb
        (H_deg.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge =
          (Edge.id ((H_deg.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge) :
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
      a₁ = (evalPointHom C₁).app (op ⦋0⦌)
        ((eqToHom (by rw [h0, h1]) :
          ((SSet.yonedaEquiv τ_γ).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
            (SSet.yonedaEquiv τ_γ).obj (thickObj 2 1)) ⟶
          (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)).app (op ⦋0⦌)
          (((SSet.yonedaEquiv τ_γ).map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide))))) ∧
      SSet.yonedaEquiv.symm e_M.edge = γ_M ∧
      homMk e_M =
        (mapHomotopyCategory M_Z.sourceInclusion).map
          ((mapHomotopyCategory d₀).map (homMk e_γ) ≫ θ_F.hom.app (HomotopyCategory.mk a₁)) ≫
          homMk (J_Z.edge (d₁.app (op ⦋0⦌) a₁)) := by
  intro pAmb eAmb C₀ C₁ F M_Z d₀ d₁ hZ_cart τ_γ_amb τ_γ γ_M
  have : InnerFibration M_Z.projection :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom e) hZ_cart).innerFibration
  have : InnerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 0)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom _) hZ_cart).innerFibration
  have : InnerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 1)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom _) hZ_cart).innerFibration
  have : (pullback Z.hom.hom (edgeEndpointPoint e 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 0))
  have : (pullback Z.hom.hom (edgeEndpointPoint e 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 1))
  have : M_Z.total.Quasicategory := quasicategory_of_innerFibration M_Z.projection
  have : (catInfinity.lift C₀).Quasicategory := (quasicategory_ulift_iff C₀.1).2 C₀.2
  have : (catInfinity.lift C₁).Quasicategory := (quasicategory_ulift_iff C₁.1).2 C₁.2
  -- Step 1: Obtain `θ_F` from `exists_dFib_edge_transport`!
  obtain ⟨θ_F, hθ_F⟩ := exists_dFib_edge_transport p Z hZ hp e J_Z hJ_Z
  -- Step 2: Lift `γ` to `γ_e : Δ[1] ⟶ P_0_e` and build `γ_deg := intervalEdge k₁ ≫ repEdgeCylinder eAmb`!
  let a := coefficientObject qcPoint.{u}
  let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
  let γ_e : (Δ[1] : SSet.{u + 2}) ⟶ pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint a)) eAmb :=
    pullback.lift (γ ≫ pullback.fst _ pAmb) (𝟙 _)
      (by rw [Category.assoc, pullback.condition, ← Category.assoc, hγ, Category.id_comp])
  have hγ_M_eq : γ_e ≫ coefficientPointEvalEdge p Z hZ hp e = γ_M := by
    let pbPaste := IsPullback.paste_horiz
      (IsPullback.of_hasPullback (pullback.snd (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint a)) pAmb) e)
      (IsPullback.of_hasPullback (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint a)) pAmb)
    apply pullback.hom_ext
    · dsimp only [coefficientPointEvalEdge, γ_M]
      rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc,
        ← Category.assoc]
      refine congrArg (· ≫ (coefficientPointEval p Z hZ hp).hom) ?_
      apply pullback.hom_ext
      · simp only [Category.assoc]
        have h1 := pbPaste.isoPullback_hom_fst
        have h2 := congrArg (pbPaste.isoPullback.inv ≫ ·) h1
        rw [Iso.inv_hom_id_assoc] at h2
        exact (congrArg (γ_e ≫ ·) h2.symm).trans (pullback.lift_fst _ _ _)
      · rw [Category.assoc, Category.assoc, pullback.condition]
        have hSnd := pbPaste.isoPullback_inv_snd
        rw [reassoc_of% hSnd, ← Category.assoc, pullback.lift_snd, Category.id_comp, hγ]
    · dsimp only [coefficientPointEvalEdge, γ_M]
      rw [Category.assoc, Category.assoc, pullback.lift_snd, IsPullback.isoPullback_inv_snd,
        pullback.lift_snd, pullback.lift_snd]
  -- Extract target vertex `w₁ : (rightMappingSpace (op C₁) (op qcPoint)) _⦋0⦌` and `k₁ := fiberVertexHom qcPoint C₁ w₁`!
  have hγ_e_snd : γ_e ≫ pullback.snd _ eAmb = 𝟙 (Δ[1] : SSet.{u + 2}) := pullback.lift_snd _ _ _
  let w₁ : (HigherToposTheory.rightMappingSpace (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C₁))
      (coherentNerveVertex a)) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (stdSimplex.δ (0 : Fin 2) ≫ γ_e ≫ pullback.fst _ eAmb) (𝟙 _)
      (by
        rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc (stdSimplex.δ (0 : Fin 2)),
          ← Category.assoc (stdSimplex.δ (0 : Fin 2) ≫ γ_e), Category.assoc (stdSimplex.δ (0 : Fin 2)),
          hγ_e_snd, Category.comp_id, stdSimplex.δ_zero_eq_const, SSet.const_comp, Category.id_comp]
        exact congrArg SSet.const (edgeVertex_one_eq_coherentNerveVertex_target eAmb)))
  let k₁ : (qcPoint.{u} ⟶[SSet.{u + 2}] C₁) _⦋0⦌ := fiberVertexHom qcPoint.{u} C₁ w₁
  let a₁ : (catInfinity.lift C₁) _⦋0⦌ := (evalPointHom C₁).app (op ⦋0⦌) k₁
  let γ_deg : (Δ[1] : SSet.{u + 2}) ⟶ pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint a)) eAmb :=
    IntervalCorrespondence.intervalEdge k₁ ≫ repEdgeCylinder eAmb
  have hTgtEq : stdSimplex.δ (0 : Fin 2) ≫ γ_deg = stdSimplex.δ (0 : Fin 2) ≫ γ_e :=
    repEdgeCylinder_target_eq eAmb γ_e hγ_e_snd hRepTarget
  -- Step 3: Lift `Λ[2, 2]` against the right fibration `pullback.snd _ eAmb` over `stdSimplex.σ 0`!
  have hRF_P0 : rightFibrations (pullback.snd (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint a)) eAmb) :=
    rightFibrations.pullback_snd _ _ ((isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryProjection _))
  let φ_horn : (Λ[2, 2] : SSet.{u + 2}) ⟶ pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint a)) eAmb :=
    horn₂₂.isPushout.{u + 2}.desc γ_e γ_deg hTgtEq.symm
  have hSqHorn : CommSq φ_horn Λ[2, 2].ι
      (pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) eAmb)
      (stdSimplex.σ (0 : Fin 2)) := by
    refine ⟨horn₂₂.isPushout.{u + 2}.hom_ext ?_ ?_⟩
    · rw [← Category.assoc, horn₂₂.isPushout.inl_desc, ← Category.assoc, horn.ι_ι]
      have hσ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 2}) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      rw [hσ]; exact pullback.lift_snd _ _ _
    · rw [← Category.assoc, horn₂₂.isPushout.inr_desc, ← Category.assoc, horn.ι_ι]
      have hσ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 2}) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      rw [hσ]; dsimp only [γ_deg]; rw [Category.assoc]; exact repEdgeCylinder_snd eAmb k₁
  have : HasLiftingProperty Λ[2, 2].ι
      (pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) eAmb) :=
    ((isRightFibration_iff_rightFibrations _).2 hRF_P0) 1 2 (by decide)
  let α : (Δ[2] : SSet.{u + 2}) ⟶ pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint a)) eAmb := hSqHorn.lift
  have hα_δ1 : stdSimplex.δ (1 : Fin 3) ≫ α = γ_e := by
    rw [show stdSimplex.δ (1 : Fin 3) = horn₂₂.ι₀₂.{u + 2} ≫ Λ[2, 2].ι from (horn.ι_ι _ _ _).symm,
      Category.assoc, hSqHorn.fac_left]; exact horn₂₂.isPushout.inl_desc _ _ _
  have hα_δ0 : stdSimplex.δ (0 : Fin 3) ≫ α = γ_deg := by
    rw [show stdSimplex.δ (0 : Fin 3) = horn₂₂.ι₁₂.{u + 2} ≫ Λ[2, 2].ι from (horn.ι_ι _ _ _).symm,
      Category.assoc, hSqHorn.fac_left]; exact horn₂₂.isPushout.inr_desc _ _ _
  have hα_snd : α ≫ pullback.snd _ eAmb = stdSimplex.σ (0 : Fin 2) := hSqHorn.fac_right
  let u_e : (Δ[1] : SSet.{u + 2}) ⟶ pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint a)) eAmb := stdSimplex.δ (2 : Fin 3) ≫ α
  have hu_e : u_e ≫ pullback.snd _ eAmb = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    dsimp only [u_e]; rw [Category.assoc, hα_snd]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
  -- Step 4: Apply `fiber_coefficientPointEvalEdge_oneSimplex` to `u_e`!
  obtain ⟨h0_u, h2_u, hu_eval⟩ := fiber_coefficientPointEvalEdge_oneSimplex p Z hZ hp e u_e hu_e
  -- Step 5: Apply `homMk_twoSimplexHomEdge1_eq_of_horn` to compare `τ_γ_e` and `τ_u` via the 3-simplex over `α`!
  obtain ⟨h0_γ_e, h2_γ_e, hEu_src_e, hEu_tgt_eq_e, hHomEq_e⟩ :=
    homMk_twoSimplexHomEdge1_eq_of_horn eAmb γ_e α k₁ hα_δ1 hα_δ0 hα_snd h0_u h2_u (hRepTwoSimplex eAmb k₁)
  have hτEq : τ_γ = SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
      (SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
        (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) (Δ[1] : SSet.{u + 2})
          (γ_e ≫ pullback.fst _ eAmb)).val)))) := by
    have hEqFst : γ_e ≫ pullback.fst _ eAmb = γ ≫ pullback.fst _ pAmb := pullback.lift_fst _ _ _
    dsimp only [τ_γ, τ_γ_amb]; rw [hEqFst]
  have h0_γ : (SSet.yonedaEquiv τ_γ).obj (thickObj 2 0) = qcPoint.{u} := hτEq.symm ▸ h0_γ_e
  have h2_γ : (SSet.yonedaEquiv τ_γ).obj (thickObj 2 2) = C₀ := hτEq.symm ▸ h2_γ_e
  -- Step 6: Push `α` through `coefficientPointEvalEdge p Z hZ hp e` into `M_Z.total`!
  let α_Z : (Δ[2] : SSet.{u + 2}) ⟶ M_Z.total := α ≫ coefficientPointEvalEdge p Z hZ hp e
  obtain ⟨eH, heH_eq, hθ_a1⟩ := hθ_F a₁
  have hαZ_δ1 : stdSimplex.δ (1 : Fin 3) ≫ α_Z = γ_M := by
    dsimp only [α_Z]; rw [← Category.assoc, hα_δ1, hγ_M_eq]
  have hαZ_δ0 : stdSimplex.δ (0 : Fin 3) ≫ α_Z = SSet.yonedaEquiv.symm eH.edge := by
    dsimp only [α_Z, γ_deg]
    rw [← Category.assoc, hα_δ0, Category.assoc, repEdgeCylinder_comp_coefficientPointEvalEdge p Z hZ hp e,
      ← Category.assoc]
    have hInt : IntervalCorrespondence.intervalEdge k₁ ≫ (evalPointHom C₁ ▷ (Δ[1] : SSet.{u + 2})) =
        IntervalCorrespondence.intervalEdge a₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalEdge, a₁, SSet.const_comp]
    rw [hInt]; exact heH_eq.symm
  have hαZ_δ2 : stdSimplex.δ (2 : Fin 3) ≫ α_Z =
      SSet.yonedaEquiv.symm ((evalPointHom C₀ ≫ d₀ ≫ M_Z.sourceInclusion).app (op ⦋1⦌)
        (twoSimplexHomEdge1 (SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
          (SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
            (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) (Δ[1] : SSet.{u + 2})
              (u_e ≫ pullback.fst _ eAmb)).val))))) h0_u h2_u)) := by
    dsimp only [α_Z]; rw [← Category.assoc]; exact hu_eval
  let a_γ := (evalPointHom C₀).app (op ⦋1⦌) (twoSimplexHomEdge1 τ_γ h0_γ h2_γ)
  let a_u := (evalPointHom C₀).app (op ⦋1⦌)
    (twoSimplexHomEdge1 (SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
      (SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
        (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) (Δ[1] : SSet.{u + 2})
          (u_e ≫ pullback.fst _ eAmb)).val))))) h0_u h2_u)
  have ha_γ_eq : a_γ = (evalPointHom C₀).app (op ⦋1⦌)
      (twoSimplexHomEdge1 (SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
        (SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) (Δ[1] : SSet.{u + 2})
            (γ_e ≫ pullback.fst _ eAmb)).val))))) h0_γ_e h2_γ_e) := by
    have hCast : ∀ {τ₁ τ₂ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}} (hτ : τ₁ = τ₂)
        (h0₁ : (SSet.yonedaEquiv τ₁).obj (thickObj 2 0) = qcPoint.{u})
        (h2₁ : (SSet.yonedaEquiv τ₁).obj (thickObj 2 2) = C₀)
        (h0₂ : (SSet.yonedaEquiv τ₂).obj (thickObj 2 0) = qcPoint.{u})
        (h2₂ : (SSet.yonedaEquiv τ₂).obj (thickObj 2 2) = C₀),
        twoSimplexHomEdge1 τ₁ h0₁ h2₁ = twoSimplexHomEdge1 τ₂ h0₂ h2₂ := by
      rintro _ _ rfl _ _ _ _; rfl
    exact congrArg ((evalPointHom C₀).app (op ⦋1⦌)) (hCast hτEq h0_γ h2_γ h0_γ_e h2_γ_e)
  have hEu_src : (catInfinity.lift C₀).δ (1 : Fin 2) a_γ = (catInfinity.lift C₀).δ (1 : Fin 2) a_u := by
    rw [ha_γ_eq]; exact hEu_src_e
  have hEu_tgt_eq : (catInfinity.lift C₀).δ (0 : Fin 2) a_u = (catInfinity.lift C₀).δ (0 : Fin 2) a_γ := by
    rw [ha_γ_eq]; exact hEu_tgt_eq_e
  obtain ⟨h1_γ_e, hTgtγ_e, ha₁_eq_e⟩ :=
    evalPoint_twoSimplexHomEdge1_tgt_of_edge eAmb γ_e hγ_e_snd h0_γ_e h2_γ_e
  have h1_γ : (SSet.yonedaEquiv τ_γ).obj (thickObj 2 1) = C₁ := hτEq.symm ▸ h1_γ_e
  have ha₁_eq : a₁ = (evalPointHom C₁).app (op ⦋0⦌)
      ((eqToHom (by rw [h0_γ, h1_γ]) :
        ((SSet.yonedaEquiv τ_γ).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
          (SSet.yonedaEquiv τ_γ).obj (thickObj 2 1)) ⟶
        (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)).app (op ⦋0⦌)
        (((SSet.yonedaEquiv τ_γ).map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide))))) := by
    have hCast : ∀ {τ₁ τ₂ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}} (hτ : τ₁ = τ₂)
        (h0₁ : (SSet.yonedaEquiv τ₁).obj (thickObj 2 0) = qcPoint.{u})
        (h1₁ : (SSet.yonedaEquiv τ₁).obj (thickObj 2 1) = C₁)
        (h0₂ : (SSet.yonedaEquiv τ₂).obj (thickObj 2 0) = qcPoint.{u})
        (h1₂ : (SSet.yonedaEquiv τ₂).obj (thickObj 2 1) = C₁),
        (eqToHom (by rw [h0₁, h1₁]) :
          ((SSet.yonedaEquiv τ₁).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
            (SSet.yonedaEquiv τ₁).obj (thickObj 2 1)) ⟶
          (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)).app (op ⦋0⦌)
          (((SSet.yonedaEquiv τ₁).map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide)))) =
        (eqToHom (by rw [h0₂, h1₂]) :
          ((SSet.yonedaEquiv τ₂).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
            (SSet.yonedaEquiv τ₂).obj (thickObj 2 1)) ⟶
          (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)).app (op ⦋0⦌)
          (((SSet.yonedaEquiv τ₂).map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide)))) := by
      rintro _ _ rfl _ _ _ _; rfl
    exact ha₁_eq_e.trans (congrArg ((evalPointHom C₁).app (op ⦋0⦌)) (hCast hτEq.symm h0_γ_e h1_γ_e h0_γ h1_γ))
  have hTgtγ : (catInfinity.lift C₀).δ (0 : Fin 2) a_γ =
      ((SSet.uliftFunctor.{u + 2, u + 1}).map F).app (op ⦋0⦌) a₁ := by
    rw [ha_γ_eq]; exact hTgtγ_e
  have hEu_tgt : (catInfinity.lift C₀).δ (0 : Fin 2) a_u =
      ((SSet.uliftFunctor.{u + 2, u + 1}).map F).app (op ⦋0⦌) a₁ :=
    hEu_tgt_eq.trans hTgtγ
  let a₀ : (catInfinity.lift C₀) _⦋0⦌ := (catInfinity.lift C₀).δ (1 : Fin 2) a_γ
  let e_γ : Edge a₀ (((SSet.uliftFunctor.{u + 2, u + 1}).map F).app (op ⦋0⦌) a₁) :=
    Edge.mk a_γ rfl hTgtγ
  let e_u : Edge a₀ (((SSet.uliftFunctor.{u + 2, u + 1}).map F).app (op ⦋0⦌) a₁) :=
    Edge.mk a_u hEu_src.symm hEu_tgt
  have hHomEq_γu : homMk e_γ = homMk e_u := hHomEq_e e_γ e_u ha_γ_eq rfl
  -- Build `e_M` from `α_Z` (`Edge.CompStruct`)!
  let e_u_M := e_u.map (d₀ ≫ M_Z.sourceInclusion)
  have hαZ_1 : M_Z.total.δ (1 : Fin 3) (SSet.yonedaEquiv α_Z) = SSet.yonedaEquiv γ_M := by
    change M_Z.total.map (SimplexCategory.δ (1 : Fin 3)).op (SSet.yonedaEquiv α_Z) = _
    rw [SSet.yonedaEquiv_naturality]; exact congrArg SSet.yonedaEquiv hαZ_δ1
  have hαZ_2 : M_Z.total.δ (2 : Fin 3) (SSet.yonedaEquiv α_Z) = e_u_M.edge := by
    change M_Z.total.map (SimplexCategory.δ (2 : Fin 3)).op (SSet.yonedaEquiv α_Z) = _
    rw [SSet.yonedaEquiv_naturality]
    exact (congrArg SSet.yonedaEquiv hαZ_δ2).trans (Equiv.apply_symm_apply _ _)
  have hαZ_0 : M_Z.total.δ (0 : Fin 3) (SSet.yonedaEquiv α_Z) = eH.edge := by
    change M_Z.total.map (SimplexCategory.δ (0 : Fin 3)).op (SSet.yonedaEquiv α_Z) = _
    rw [SSet.yonedaEquiv_naturality]
    exact (congrArg SSet.yonedaEquiv hαZ_δ0).trans (Equiv.apply_symm_apply _ _)
  let e_M : Edge ((d₀ ≫ M_Z.sourceInclusion).app (op ⦋0⦌) a₀)
      ((d₁ ≫ M_Z.targetInclusion).app (op ⦋0⦌) a₁) := Edge.mk (SSet.yonedaEquiv γ_M)
      (by
        have h1 := ConcreteCategory.congr_hom
          (M_Z.total.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide)) (SSet.yonedaEquiv α_Z)
        change M_Z.total.δ 1 (M_Z.total.δ 2 (SSet.yonedaEquiv α_Z)) =
          M_Z.total.δ 1 (M_Z.total.δ 1 (SSet.yonedaEquiv α_Z)) at h1
        rw [hαZ_1, hαZ_2] at h1
        exact h1.symm.trans e_u_M.src_eq)
      (by
        have h1 := ConcreteCategory.congr_hom
          (M_Z.total.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide)) (SSet.yonedaEquiv α_Z)
        change M_Z.total.δ 0 (M_Z.total.δ 1 (SSet.yonedaEquiv α_Z)) =
          M_Z.total.δ 0 (M_Z.total.δ 0 (SSet.yonedaEquiv α_Z)) at h1
        rw [hαZ_1, hαZ_0] at h1
        exact h1.trans eH.tgt_eq)
  have hComp : Edge.CompStruct e_u_M eH e_M :=
    ⟨SSet.yonedaEquiv α_Z, hαZ_2, hαZ_0, hαZ_1⟩
  refine ⟨θ_F, h0_γ, h1_γ, h2_γ, a₀, a₁, e_γ, e_M, rfl, ha₁_eq, Equiv.symm_apply_apply _ _, ?_⟩
  have hTri := HomotopyCategory.homMk_comp_homMk hComp
  rw [← hTri, ← hθ_a1, ← Category.assoc, (mapHomotopyCategory M_Z.sourceInclusion).map_comp]
  congr 1; congr 1
  change (mapHomotopyCategory (d₀ ≫ M_Z.sourceInclusion)).map (homMk e_u) =
    (mapHomotopyCategory M_Z.sourceInclusion).map ((mapHomotopyCategory d₀).map (homMk e_γ))
  rw [hHomEq_γu, mapHomotopyCategory_comp_map_local d₀ M_Z.sourceInclusion]

end CoefficientPointEdgeTransport

end

end HigherToposTheory.EtaleSliceFullFaithfulness
