module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep4b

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

/-! ### Section 7d-4: Data-exposing wrappers for Part A & Part B Step 1 -/

section DataExposingWrappers

set_option maxHeartbeats 1500000 in
/-- Data-exposing variant of `exists_partB_lPosetIso` (`PartBStep1e`) that also records the exact
`lPosetInclU` and `lPosetInclD` restriction formulas for `eL.hom`. -/
private theorem exists_partB_lPosetIso_with_restr {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    let S := sliceBase X
    let χCat := sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι
    let p : S ⟶ (largeCatInfinity.{u}).op :=
      (SSet.opFunctorCompOpFunctorIso.app S).inv ≫ SSet.opFunctor.map χCat
    let pAmb : S ⟶ ambientOppositeCatInfinity.{u + 1} := p ≫ catInfinity.oppositeIso.{u + 1}.hom
    let δ₀ : qcPoint.{u}.1 ⟶ qcArrow.{u}.1 := stdSimplex.δ (0 : Fin 2)
    let q_U : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
      edgePosetDiagram (SSet.const U' : qcPoint.{u}.1 ⟶ (partAX_qc hX).1)
    let q_D : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} := edgePosetDiagram δ₀
    let r_UX : simplicialOvercategory q_U ⟶
        simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject (partAX_qc hX))) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2))
        (edgePosetDiagram_δ_one (SSet.const U' : qcPoint.{u}.1 ⟶ (partAX_qc hX).1))
    let r_U0 : simplicialOvercategory q_U ⟶
        simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2))
        (edgePosetDiagram_δ_zero (SSet.const U' : qcPoint.{u}.1 ⟶ (partAX_qc hX).1))
    let r_D0 : simplicialOvercategory q_D ⟶
        simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (edgePosetDiagram_δ_zero δ₀)
    let r_D1 : simplicialOvercategory q_D ⟶
        simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcArrow.{u})) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) (edgePosetDiagram_δ_one δ₀)
    let S_U := pullback r_UX (sliceOverXOp hX)
    let P_0_amb := pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) pAmb
    let P_D := pullback (simplicialOvercategoryProjection q_D) pAmb
    let u_SU : S_U ⟶ P_0_amb :=
      pullback.lift (pullback.fst r_UX (sliceOverXOp hX) ≫ r_U0)
        (pullback.snd r_UX (sliceOverXOp hX))
        (by
          rw [Category.assoc, simplicialOvercategoryRestrict_projection,
            ← simplicialOvercategoryRestrict_projection (stdSimplex.δ (1 : Fin 2))
              (edgePosetDiagram_δ_one (SSet.const U' : qcPoint.{u}.1 ⟶ (partAX_qc hX).1)),
            ← Category.assoc, pullback.condition, Category.assoc]
          exact congrArg (pullback.snd r_UX (sliceOverXOp hX) ≫ ·) (sliceOverXOp_projection hX))
    let r_D0_S : P_D ⟶ P_0_amb :=
      pullback.lift (pullback.fst _ _ ≫ r_D0) (pullback.snd _ _)
        (by rw [Category.assoc, simplicialOvercategoryRestrict_projection, pullback.condition])
    ∃ eL : partAE_L_raw hX U U' δ_U ≅ pullback u_SU r_D0_S,
      eL.hom ≫ pullback.fst u_SU r_D0_S ≫ pullback.snd r_UX (sliceOverXOp hX) =
        pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ∧
      eL.hom ≫ pullback.snd u_SU r_D0_S ≫ pullback.snd (simplicialOvercategoryProjection q_D) pAmb =
        pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ∧
      eL.hom ≫ pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫ r_D1 =
        pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ≫ partAres1_L hX U U' δ_U ∧
      eL.hom ≫ pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) =
        pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ≫
          simplicialOvercategoryRestrict lPosetInclU (partAQL_comp_lPosetInclU hX U U' δ_U) ∧
      eL.hom ≫ pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb =
        pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ≫
          simplicialOvercategoryRestrict lPosetInclD (partAQL_comp_lPosetInclD hX U U' δ_U) := by
  intro S χCat p pAmb δ₀ q_U q_D r_UX r_U0 r_D0 r_D1 S_U P_0_amb P_D u_SU r_D0_S
  have hpAmb_eq : sliceOverXOp hX ≫ simplicialOvercategoryProjection _ = pAmb :=
    sliceOverXOp_projection hX
  let eU_congr : simplicialOvercategory (lPosetInclU.{u + 2} ≫ partAQL hX U U' δ_U) ≅
      simplicialOvercategory q_U :=
    eqToIso (congrArg simplicialOvercategory (partAQL_comp_lPosetInclU hX U U' δ_U))
  let eD_congr : simplicialOvercategory (lPosetInclD.{u + 2} ≫ partAQL hX U U' δ_U) ≅
      simplicialOvercategory q_D :=
    eqToIso (congrArg simplicialOvercategory (partAQL_comp_lPosetInclD hX U U' δ_U))
  have hProjCong : ∀ {K : SSet.{u + 2}} {a b : K ⟶ ambientOppositeCatInfinity.{u + 1}} (h : a = b),
      (eqToIso (congrArg simplicialOvercategory h)).hom ≫ simplicialOvercategoryProjection b =
        simplicialOvercategoryProjection a := by
    rintro _ _ _ rfl; exact Category.id_comp _
  have hResCong : ∀ {K K' : SSet.{u + 2}} (i : K' ⟶ K) {a b : K ⟶ ambientOppositeCatInfinity.{u + 1}}
      {r : K' ⟶ ambientOppositeCatInfinity.{u + 1}} (h : a = b) (ha : i ≫ a = r) (hb : i ≫ b = r),
      (eqToIso (congrArg simplicialOvercategory h)).hom ≫ simplicialOvercategoryRestrict i hb =
        simplicialOvercategoryRestrict i ha := by
    rintro _ _ _ _ _ _ rfl _ _; exact Category.id_comp _
  have hResEqTo : ∀ {K K' : SSet.{u + 2}} (i : K' ⟶ K) {a : K ⟶ ambientOppositeCatInfinity.{u + 1}}
      {r₁ r₂ : K' ⟶ ambientOppositeCatInfinity.{u + 1}} (h : r₁ = r₂) (h1 : i ≫ a = r₁) (h2 : i ≫ a = r₂),
      simplicialOvercategoryRestrict i h1 ≫ eqToHom (congrArg simplicialOvercategory h) =
        simplicialOvercategoryRestrict i h2 := by
    rintro _ _ _ _ _ _ rfl _ _; exact Category.comp_id _
  have hL_to_U_res : simplicialOvercategoryRestrict lPosetInclU rfl ≫ eU_congr.hom ≫ r_UX =
      partAresX_L hX U U' δ_U := by
    have h1 := hResCong (stdSimplex.δ (1 : Fin 2)) (partAQL_comp_lPosetInclU hX U U' δ_U)
      (by rw [partAQL_comp_lPosetInclU]; exact edgePosetDiagram_δ_one _)
      (edgePosetDiagram_δ_one _)
    exact (congrArg (simplicialOvercategoryRestrict lPosetInclU rfl ≫ ·) h1).trans
      (simplicialOvercategoryRestrict_comp_local _ _ _ _ _ _ (by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        apply nerve.ext_of_isThin; funext i; fin_cases i; rfl))
  have hL_to_D_res1 : simplicialOvercategoryRestrict lPosetInclD rfl ≫ eD_congr.hom ≫ r_D1 =
      partAres1_L hX U U' δ_U := by
    have h1 := hResCong (stdSimplex.δ (1 : Fin 2)) (partAQL_comp_lPosetInclD hX U U' δ_U)
      (by rw [partAQL_comp_lPosetInclD]; exact edgePosetDiagram_δ_one _)
      (edgePosetDiagram_δ_one _)
    exact (congrArg (simplicialOvercategoryRestrict lPosetInclD rfl ≫ ·) h1).trans
      (simplicialOvercategoryRestrict_comp_local _ _ _ _ _ _ (by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        apply nerve.ext_of_isThin; funext i; fin_cases i; rfl))
  have hU_pt : stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU ≫ partAQL hX U U' δ_U =
      coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}) := by
    rw [partAQL_comp_lPosetInclU]; exact edgePosetDiagram_δ_zero _
  have hD_pt : stdSimplex.δ (0 : Fin 2) ≫ lPosetInclD ≫ partAQL hX U U' δ_U =
      coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}) := by
    rw [partAQL_comp_lPosetInclD]; exact edgePosetDiagram_δ_zero _
  have hL_U0_eq_D0 : simplicialOvercategoryRestrict lPosetInclU rfl ≫ eU_congr.hom ≫ r_U0 =
      simplicialOvercategoryRestrict lPosetInclD rfl ≫ eD_congr.hom ≫ r_D0 := by
    have hU := hResCong (stdSimplex.δ (0 : Fin 2)) (partAQL_comp_lPosetInclU hX U U' δ_U)
      hU_pt (edgePosetDiagram_δ_zero _)
    have hD := hResCong (stdSimplex.δ (0 : Fin 2)) (partAQL_comp_lPosetInclD hX U U' δ_U)
      hD_pt (edgePosetDiagram_δ_zero _)
    have h1 : simplicialOvercategoryRestrict lPosetInclU rfl ≫
        simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) hU_pt =
        simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU)
          (by rw [Category.assoc]; exact hU_pt) :=
      simplicialOvercategoryRestrict_comp_local _ _ _ _ _ _ rfl
    have h2 : simplicialOvercategoryRestrict lPosetInclD rfl ≫
        simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) hD_pt =
        simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU)
          (by rw [Category.assoc]; exact hU_pt) :=
      simplicialOvercategoryRestrict_comp_local _ _ _ _ _ _ isPushout_nerveLPoset.w.symm
    exact (congrArg (simplicialOvercategoryRestrict lPosetInclU rfl ≫ ·) hU).trans
      (h1.trans (h2.symm.trans (congrArg (simplicialOvercategoryRestrict lPosetInclD rfl ≫ ·) hD.symm)))
  let toSU : partAE_L_raw hX U U' δ_U ⟶ S_U :=
    pullback.lift (pullback.fst _ _ ≫ simplicialOvercategoryRestrict lPosetInclU rfl ≫ eU_congr.hom)
      (pullback.snd _ _)
      (by rw [Category.assoc, Category.assoc, hL_to_U_res, pullback.condition])
  let toPD : partAE_L_raw hX U U' δ_U ⟶ P_D :=
    pullback.lift (pullback.fst _ _ ≫ simplicialOvercategoryRestrict lPosetInclD rfl ≫ eD_congr.hom)
      (pullback.snd _ _)
      (by
        rw [Category.assoc, Category.assoc, hProjCong (partAQL_comp_lPosetInclD hX U U' δ_U),
          simplicialOvercategoryRestrict_projection,
          ← simplicialOvercategoryRestrict_projection _ (partA_hLX hX U U' δ_U),
          ← Category.assoc, pullback.condition, Category.assoc]
        exact congrArg (pullback.snd _ _ ≫ ·) hpAmb_eq)
  have hCondL : toSU ≫ u_SU = toPD ≫ r_D0_S := by
    apply pullback.hom_ext
    · have hL : (toSU ≫ u_SU) ≫ pullback.fst _ pAmb =
          pullback.fst _ _ ≫ simplicialOvercategoryRestrict lPosetInclU rfl ≫ eU_congr.hom ≫ r_U0 := by
        rw [Category.assoc]
        have h1 : u_SU ≫ pullback.fst _ pAmb = pullback.fst r_UX (sliceOverXOp hX) ≫ r_U0 :=
          pullback.lift_fst _ _ _
        have h2 : toSU ≫ pullback.fst r_UX (sliceOverXOp hX) =
            pullback.fst _ _ ≫ simplicialOvercategoryRestrict lPosetInclU rfl ≫ eU_congr.hom :=
          pullback.lift_fst _ _ _
        rw [h1, ← Category.assoc, h2]; simp only [Category.assoc]
      have hR : (toPD ≫ r_D0_S) ≫ pullback.fst _ pAmb =
          pullback.fst _ _ ≫ simplicialOvercategoryRestrict lPosetInclD rfl ≫ eD_congr.hom ≫ r_D0 := by
        rw [Category.assoc]
        have h1 : r_D0_S ≫ pullback.fst _ pAmb = pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫ r_D0 :=
          pullback.lift_fst _ _ _
        have h2 : toPD ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb =
            pullback.fst _ _ ≫ simplicialOvercategoryRestrict lPosetInclD rfl ≫ eD_congr.hom :=
          pullback.lift_fst _ _ _
        rw [h1, ← Category.assoc, h2]; simp only [Category.assoc]
      rw [hL, hR, hL_U0_eq_D0]
    · have hL : (toSU ≫ u_SU) ≫ pullback.snd _ pAmb = pullback.snd _ _ := by
        rw [Category.assoc]
        have h1 : u_SU ≫ pullback.snd _ pAmb = pullback.snd r_UX (sliceOverXOp hX) := pullback.lift_snd _ _ _
        have h2 : toSU ≫ pullback.snd r_UX (sliceOverXOp hX) = pullback.snd _ _ := pullback.lift_snd _ _ _
        rw [h1, h2]
      have hR : (toPD ≫ r_D0_S) ≫ pullback.snd _ pAmb = pullback.snd _ _ := by
        rw [Category.assoc]
        have h1 : r_D0_S ≫ pullback.snd _ pAmb = pullback.snd (simplicialOvercategoryProjection q_D) pAmb :=
          pullback.lift_snd _ _ _
        have h2 : toPD ≫ pullback.snd (simplicialOvercategoryProjection q_D) pAmb = pullback.snd _ _ :=
          pullback.lift_snd _ _ _
        rw [h1, h2]
      rw [hL, hR]
  have hEqPt : coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}) =
      (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ partAQL hX U U' δ_U := by
    rw [Category.assoc]; exact hU_pt.symm
  let rU_mid := simplicialOvercategoryRestrict (p := lPosetInclU ≫ partAQL hX U U' δ_U)
    (r := (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ partAQL hX U U' δ_U)
    (stdSimplex.δ (0 : Fin 2)) (Category.assoc _ _ _).symm
  let rD_mid := simplicialOvercategoryRestrict (p := lPosetInclD ≫ partAQL hX U U' δ_U)
    (r := (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ partAQL hX U U' δ_U)
    (stdSimplex.δ (0 : Fin 2)) (by rw [← Category.assoc, isPushout_nerveLPoset.w])
  let eLPos : simplicialOvercategory (partAQL hX U U' δ_U) ≅ pullback rU_mid rD_mid :=
    overcategoryLPosetIso (partAQL hX U U' δ_U)
  have hU0_inv : eU_congr.inv ≫ rU_mid = r_U0 ≫ eqToHom (congrArg simplicialOvercategory hEqPt) := by
    rw [Iso.inv_comp_eq]
    have h1 := hResCong (stdSimplex.δ (0 : Fin 2)) (partAQL_comp_lPosetInclU hX U U' δ_U)
      hU_pt (edgePosetDiagram_δ_zero _)
    have h2 := hResEqTo (stdSimplex.δ (0 : Fin 2)) hEqPt hU_pt (Category.assoc _ _ _).symm
    exact h2.symm.trans ((congrArg (· ≫ _) h1.symm).trans (Category.assoc _ _ _))
  have hD0_inv : eD_congr.inv ≫ rD_mid = r_D0 ≫ eqToHom (congrArg simplicialOvercategory hEqPt) := by
    rw [Iso.inv_comp_eq]
    have h1 := hResCong (stdSimplex.δ (0 : Fin 2)) (partAQL_comp_lPosetInclD hX U U' δ_U)
      hD_pt (edgePosetDiagram_δ_zero _)
    have h2 := hResEqTo (stdSimplex.δ (0 : Fin 2)) hEqPt hD_pt
      (by rw [← Category.assoc, isPushout_nerveLPoset.w])
    exact h2.symm.trans ((congrArg (· ≫ _) h1.symm).trans (Category.assoc _ _ _))
  have hFstLPos : eLPos.hom ≫ pullback.fst rU_mid rD_mid =
      simplicialOvercategoryRestrict lPosetInclU rfl :=
    IsPullback.isoPullback_hom_fst _
  have hSndLPos : eLPos.hom ≫ pullback.snd rU_mid rD_mid =
      simplicialOvercategoryRestrict lPosetInclD rfl :=
    IsPullback.isoPullback_hom_snd _
  have hInvU : eLPos.inv ≫ simplicialOvercategoryRestrict lPosetInclU rfl = pullback.fst rU_mid rD_mid := by
    rw [Iso.inv_comp_eq]; exact hFstLPos.symm
  have hInvD : eLPos.inv ≫ simplicialOvercategoryRestrict lPosetInclD rfl = pullback.snd rU_mid rD_mid := by
    rw [Iso.inv_comp_eq]; exact hSndLPos.symm
  let toLPull : pullback u_SU r_D0_S ⟶ pullback rU_mid rD_mid :=
    pullback.lift
      (pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫ eU_congr.inv)
      (pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫ eD_congr.inv)
      (by
        have h0 : pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫ r_U0 =
            pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫ r_D0 := by
          have hc := congrArg (· ≫ pullback.fst _ pAmb) (pullback.condition (f := u_SU) (g := r_D0_S))
          dsimp only [u_SU, r_D0_S] at hc
          simpa only [Category.assoc, pullback.lift_fst] using hc
        calc (pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫ eU_congr.inv) ≫ rU_mid
          _ = pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫
                (eU_congr.inv ≫ rU_mid) := by simp only [Category.assoc]
          _ = pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫
                (r_U0 ≫ eqToHom (congrArg simplicialOvercategory hEqPt)) :=
              congrArg (pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫ ·) hU0_inv
          _ = (pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫ r_U0) ≫
                eqToHom (congrArg simplicialOvercategory hEqPt) := by simp only [Category.assoc]
          _ = (pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫ r_D0) ≫
                eqToHom (congrArg simplicialOvercategory hEqPt) := congrArg (· ≫ _) h0
          _ = pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫
                (r_D0 ≫ eqToHom (congrArg simplicialOvercategory hEqPt)) := by simp only [Category.assoc]
          _ = pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫
                (eD_congr.inv ≫ rD_mid) :=
              congrArg (pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫ ·) hD0_inv.symm
          _ = (pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫
                eD_congr.inv) ≫ rD_mid := by simp only [Category.assoc])
  let toL : pullback u_SU r_D0_S ⟶ simplicialOvercategory (partAQL hX U U' δ_U) :=
    toLPull ≫ eLPos.inv
  have hToL_cond : toL ≫ partAresX_L hX U U' δ_U =
      (pullback.fst u_SU r_D0_S ≫ pullback.snd r_UX (sliceOverXOp hX)) ≫ sliceOverXOp hX := by
    have hLiftFst : toLPull ≫ pullback.fst rU_mid rD_mid =
        pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫ eU_congr.inv :=
      pullback.lift_fst _ _ _
    calc (toLPull ≫ eLPos.inv) ≫ partAresX_L hX U U' δ_U
      _ = toLPull ≫ eLPos.inv ≫ partAresX_L hX U U' δ_U := Category.assoc _ _ _
      _ = toLPull ≫ eLPos.inv ≫ simplicialOvercategoryRestrict lPosetInclU rfl ≫ eU_congr.hom ≫ r_UX :=
          congrArg (fun k ↦ toLPull ≫ eLPos.inv ≫ k) hL_to_U_res.symm
      _ = toLPull ≫ (eLPos.inv ≫ simplicialOvercategoryRestrict lPosetInclU rfl) ≫
            eU_congr.hom ≫ r_UX := by simp only [Category.assoc]
      _ = (toLPull ≫ pullback.fst rU_mid rD_mid) ≫ eU_congr.hom ≫ r_UX := by
          rw [hInvU]; simp only [Category.assoc]
      _ = pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫
            (eU_congr.inv ≫ eU_congr.hom) ≫ r_UX := by
          rw [hLiftFst]; simp only [Category.assoc]
      _ = pullback.fst u_SU r_D0_S ≫ (pullback.fst r_UX (sliceOverXOp hX) ≫ r_UX) := by
          rw [Iso.inv_hom_id, Category.id_comp]
      _ = (pullback.fst u_SU r_D0_S ≫ pullback.snd r_UX (sliceOverXOp hX)) ≫ sliceOverXOp hX :=
          (congrArg (pullback.fst u_SU r_D0_S ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm
  let fromPull : pullback u_SU r_D0_S ⟶ partAE_L_raw hX U U' δ_U :=
    pullback.lift toL (pullback.fst u_SU r_D0_S ≫ pullback.snd r_UX (sliceOverXOp hX)) hToL_cond
  have hFromFst : fromPull ≫ pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) = toL :=
    pullback.lift_fst _ _ _
  have hFromSnd : fromPull ≫ pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX) =
      pullback.fst u_SU r_D0_S ≫ pullback.snd r_UX (sliceOverXOp hX) :=
    pullback.lift_snd _ _ _
  have hToSUFst : toSU ≫ pullback.fst r_UX (sliceOverXOp hX) =
      pullback.fst _ _ ≫ simplicialOvercategoryRestrict lPosetInclU rfl ≫ eU_congr.hom :=
    pullback.lift_fst _ _ _
  have hToSUSnd : toSU ≫ pullback.snd r_UX (sliceOverXOp hX) = pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  have hToPDFst : toPD ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb =
      pullback.fst _ _ ≫ simplicialOvercategoryRestrict lPosetInclD rfl ≫ eD_congr.hom :=
    pullback.lift_fst _ _ _
  have hToPDSnd : toPD ≫ pullback.snd (simplicialOvercategoryProjection q_D) pAmb = pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  have hLPullFst : toLPull ≫ pullback.fst rU_mid rD_mid =
      pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫ eU_congr.inv :=
    pullback.lift_fst _ _ _
  have hLPullSnd : toLPull ≫ pullback.snd rU_mid rD_mid =
      pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫ eD_congr.inv :=
    pullback.lift_snd _ _ _
  let toPull : partAE_L_raw hX U U' δ_U ⟶ pullback u_SU r_D0_S :=
    pullback.lift toSU toPD hCondL
  have hToPullFst : toPull ≫ pullback.fst u_SU r_D0_S = toSU := pullback.lift_fst _ _ _
  have hToPullSnd : toPull ≫ pullback.snd u_SU r_D0_S = toPD := pullback.lift_snd _ _ _
  have heL_hom_inv : toPull ≫ fromPull = 𝟙 _ := by
    apply pullback.hom_ext
    · have h1 : (toPull ≫ fromPull) ≫ pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) =
          toPull ≫ toLPull ≫ eLPos.inv :=
        (Category.assoc _ _ _).trans (congrArg (toPull ≫ ·) hFromFst)
      have h2 : toPull ≫ toLPull ≫ eLPos.inv = pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) := by
        apply (cancel_mono eLPos.hom).1
        have hL : (toPull ≫ toLPull ≫ eLPos.inv) ≫ eLPos.hom = toPull ≫ toLPull := by
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [hL]
        apply pullback.hom_ext
        · calc (toPull ≫ toLPull) ≫ pullback.fst rU_mid rD_mid
            _ = toPull ≫ toLPull ≫ pullback.fst rU_mid rD_mid := Category.assoc _ _ _
            _ = (toPull ≫ pullback.fst u_SU r_D0_S) ≫ pullback.fst r_UX (sliceOverXOp hX) ≫ eU_congr.inv :=
                (congrArg (toPull ≫ ·) hLPullFst).trans (Category.assoc _ _ _).symm
            _ = (toSU ≫ pullback.fst r_UX (sliceOverXOp hX)) ≫ eU_congr.inv :=
                (congrArg (· ≫ _) hToPullFst).trans (Category.assoc _ _ _).symm
            _ = pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ≫
                  simplicialOvercategoryRestrict lPosetInclU rfl ≫ (eU_congr.hom ≫ eU_congr.inv) := by
                rw [hToSUFst]; simp only [Category.assoc]
            _ = pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ≫
                  (eLPos.hom ≫ pullback.fst rU_mid rD_mid) := by
                rw [Iso.hom_inv_id, Category.comp_id, hFstLPos]
            _ = (pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ≫ eLPos.hom) ≫
                  pullback.fst rU_mid rD_mid := (Category.assoc _ _ _).symm
        · calc (toPull ≫ toLPull) ≫ pullback.snd rU_mid rD_mid
            _ = toPull ≫ toLPull ≫ pullback.snd rU_mid rD_mid := Category.assoc _ _ _
            _ = (toPull ≫ pullback.snd u_SU r_D0_S) ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫
                  eD_congr.inv :=
                (congrArg (toPull ≫ ·) hLPullSnd).trans (Category.assoc _ _ _).symm
            _ = (toPD ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb) ≫ eD_congr.inv :=
                (congrArg (· ≫ _) hToPullSnd).trans (Category.assoc _ _ _).symm
            _ = pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ≫
                  simplicialOvercategoryRestrict lPosetInclD rfl ≫ (eD_congr.hom ≫ eD_congr.inv) := by
                rw [hToPDFst]; simp only [Category.assoc]
            _ = pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ≫
                  (eLPos.hom ≫ pullback.snd rU_mid rD_mid) := by
                rw [Iso.hom_inv_id, Category.comp_id, hSndLPos]
            _ = (pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ≫ eLPos.hom) ≫
                  pullback.snd rU_mid rD_mid := (Category.assoc _ _ _).symm
      exact h1.trans (h2.trans (Category.id_comp _).symm)
    · calc (toPull ≫ fromPull) ≫ pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)
        _ = (toPull ≫ pullback.fst u_SU r_D0_S) ≫ pullback.snd r_UX (sliceOverXOp hX) :=
            (Category.assoc _ _ _).trans ((congrArg (toPull ≫ ·) hFromSnd).trans (Category.assoc _ _ _).symm)
        _ = pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX) :=
            (congrArg (· ≫ _) hToPullFst).trans hToSUSnd
        _ = 𝟙 _ ≫ pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX) := (Category.id_comp _).symm
  have heL_inv_hom : fromPull ≫ toPull = 𝟙 _ := by
    apply pullback.hom_ext
    · have h1 : (fromPull ≫ toPull) ≫ pullback.fst u_SU r_D0_S = fromPull ≫ toSU :=
        (Category.assoc _ _ _).trans (congrArg (fromPull ≫ ·) hToPullFst)
      have h2 : fromPull ≫ toSU = pullback.fst u_SU r_D0_S := by
        apply pullback.hom_ext
        · calc (fromPull ≫ toSU) ≫ pullback.fst r_UX (sliceOverXOp hX)
            _ = (fromPull ≫ pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)) ≫
                  simplicialOvercategoryRestrict lPosetInclU rfl ≫ eU_congr.hom :=
                (Category.assoc _ _ _).trans ((congrArg (fromPull ≫ ·) hToSUFst).trans (Category.assoc _ _ _).symm)
            _ = toLPull ≫ (eLPos.inv ≫ simplicialOvercategoryRestrict lPosetInclU rfl) ≫ eU_congr.hom := by
                rw [hFromFst]; simp only [toL, Category.assoc]
            _ = (toLPull ≫ pullback.fst rU_mid rD_mid) ≫ eU_congr.hom :=
                (congrArg (fun k ↦ toLPull ≫ k ≫ eU_congr.hom) hInvU).trans (Category.assoc _ _ _).symm
            _ = pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) ≫
                  (eU_congr.inv ≫ eU_congr.hom) := by
                rw [hLPullFst]; simp only [Category.assoc]
            _ = pullback.fst u_SU r_D0_S ≫ pullback.fst r_UX (sliceOverXOp hX) := by
                rw [Iso.inv_hom_id, Category.comp_id]
        · exact (Category.assoc _ _ _).trans ((congrArg (fromPull ≫ ·) hToSUSnd).trans hFromSnd)
      exact h1.trans (h2.trans (Category.id_comp _).symm)
    · have h1 : (fromPull ≫ toPull) ≫ pullback.snd u_SU r_D0_S = fromPull ≫ toPD :=
        (Category.assoc _ _ _).trans (congrArg (fromPull ≫ ·) hToPullSnd)
      have h2 : fromPull ≫ toPD = pullback.snd u_SU r_D0_S := by
        apply pullback.hom_ext
        · calc (fromPull ≫ toPD) ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb
            _ = (fromPull ≫ pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)) ≫
                  simplicialOvercategoryRestrict lPosetInclD rfl ≫ eD_congr.hom :=
                (Category.assoc _ _ _).trans ((congrArg (fromPull ≫ ·) hToPDFst).trans (Category.assoc _ _ _).symm)
            _ = toLPull ≫ (eLPos.inv ≫ simplicialOvercategoryRestrict lPosetInclD rfl) ≫ eD_congr.hom := by
                rw [hFromFst]; simp only [toL, Category.assoc]
            _ = (toLPull ≫ pullback.snd rU_mid rD_mid) ≫ eD_congr.hom :=
                (congrArg (fun k ↦ toLPull ≫ k ≫ eD_congr.hom) hInvD).trans (Category.assoc _ _ _).symm
            _ = pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫
                  (eD_congr.inv ≫ eD_congr.hom) := by
                rw [hLPullSnd]; simp only [Category.assoc]
            _ = pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb := by
                rw [Iso.inv_hom_id, Category.comp_id]
        · have hSnd : (fromPull ≫ toPD) ≫ pullback.snd (simplicialOvercategoryProjection q_D) pAmb =
              pullback.fst u_SU r_D0_S ≫ pullback.snd r_UX (sliceOverXOp hX) :=
            (Category.assoc _ _ _).trans ((congrArg (fromPull ≫ ·) hToPDSnd).trans hFromSnd)
          let p0 := simplicialOvercategoryProjection
            (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))
          have hc : (pullback.fst u_SU r_D0_S ≫ u_SU) ≫ pullback.snd p0 pAmb =
              (pullback.snd u_SU r_D0_S ≫ r_D0_S) ≫ pullback.snd p0 pAmb :=
            congrArg (· ≫ pullback.snd p0 pAmb) (pullback.condition (f := u_SU) (g := r_D0_S))
          have hu1 : u_SU ≫ pullback.snd p0 pAmb = pullback.snd r_UX (sliceOverXOp hX) := pullback.lift_snd _ _ _
          have hd1 : r_D0_S ≫ pullback.snd p0 pAmb = pullback.snd (simplicialOvercategoryProjection q_D) pAmb :=
            pullback.lift_snd _ _ _
          have hU_eq : (pullback.fst u_SU r_D0_S ≫ u_SU) ≫ pullback.snd p0 pAmb =
              pullback.fst u_SU r_D0_S ≫ pullback.snd r_UX (sliceOverXOp hX) :=
            (Category.assoc _ _ _).trans (congrArg (pullback.fst u_SU r_D0_S ≫ ·) hu1)
          have hD_eq : (pullback.snd u_SU r_D0_S ≫ r_D0_S) ≫ pullback.snd p0 pAmb =
              pullback.snd u_SU r_D0_S ≫ pullback.snd (simplicialOvercategoryProjection q_D) pAmb :=
            (Category.assoc _ _ _).trans (congrArg (pullback.snd u_SU r_D0_S ≫ ·) hd1)
          exact hSnd.trans (hU_eq.symm.trans (hc.trans hD_eq))
      exact h1.trans (h2.trans (Category.id_comp _).symm)
  let eL : partAE_L_raw hX U U' δ_U ≅ pullback u_SU r_D0_S :=
    { hom := toPull, inv := fromPull,
      hom_inv_id := heL_hom_inv, inv_hom_id := heL_inv_hom }
  refine ⟨eL, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [eL]; rw [← Category.assoc, hToPullFst, hToSUSnd]
  · dsimp only [eL]; rw [← Category.assoc, hToPullSnd, hToPDSnd]
  · dsimp only [eL]
    rw [← Category.assoc, hToPullSnd, ← Category.assoc, hToPDFst, Category.assoc,
      Category.assoc, hL_to_D_res1]
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hToPullFst).trans
      (hToSUFst.trans (congrArg (pullback.fst _ _ ≫ ·)
        (hResEqTo lPosetInclU (partAQL_comp_lPosetInclU hX U U' δ_U) rfl (partAQL_comp_lPosetInclU hX U U' δ_U)))))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hToPullSnd).trans
      (hToPDFst.trans (congrArg (pullback.fst _ _ ≫ ·)
        (hResEqTo lPosetInclD (partAQL_comp_lPosetInclD hX U U' δ_U) rfl (partAQL_comp_lPosetInclD hX U U' δ_U)))))

set_option maxHeartbeats 1600000 in
/-- Data-exposing variant of `partA_reduction` (`PartA4`) that also exposes the lifted
`SqPoset`-cone vertex `x_Q` satisfying all hypotheses of `sqPoset_hd0_comp_hw0_eq_ha2`. -/
private theorem partA_reduction_with_lift {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) (hp_U : IsInverseImageFunctor (partAp hX U))
    (o_U : (partAC hX U).1 _⦋0⦌) (ho_U : IsFinal (partAC hX U).1 o_U)
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U'))
    (hClass : ∀ Z : LTopStrict.{u},
      categoricalEquivalences (lTopSectionEvaluation (X := LTopStrict.of hX)
        (A := LTopStrict.of (partAC_isInfinityTopos hX U)) hp_U δ_U ho_U Z)) :
    let uLTop := (etaleSliceLTopEmbedding hX).app (op ⦋0⦌) (sliceBaseOpVertex U)
    let E_U_LTop := pullback (simplicialUndercategoryProjection (SSet.const uLTop : (Δ[0] : SSet.{u + 2}) ⟶ _))
      (etaleSliceLTopEmbedding hX)
    let e₀LTop : E_U_LTop _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.const (undercategoryIdVertex uLTop))
        (SSet.const (sliceBaseOpVertex U))
        (by rw [SSet.const_comp, SSet.const_comp, simplicialUndercategoryProjection_undercategoryIdVertex]))
    let F_U_op : SSet.{u + 2} := componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)
    ∃ (f₀ : F_U_op _⦋0⦌)
      (x_Q : (simplicialOvercategory (partAQ hX U U' δ_U)) _⦋0⦌),
      (IsFinal F_U_op f₀ → IsInitial E_U_LTop e₀LTop) ∧
      (pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
        ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι.app (op ⦋0⦌) f₀) =
        ULift.up.{u + 2, u + 1} U ∧
      (pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
        ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι.app (op ⦋0⦌) f₀) =
        (simplicialOvercategoryRestrict (nerveMap lPosetToSq.{u + 2}.monotone.functor) rfl).app (op ⦋0⦌) x_Q ∧
      (simplicialOvercategoryProjection (partAQ hX U U' δ_U)).app (op ⦋0⦌) x_Q =
        coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U)) ∧
      overcategoryVertexEdgeMap ((simplicialOvercategoryRestrict
          (SSet.const (nerveEquiv.symm sqBot.{u + 2}))
          (by
            apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
            apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
            rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl) :
          simplicialOvercategory (partAQ hX U U' δ_U) ⟶
            simplicialOvercategory (SSet.const (coherentNerveVertex
              (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U))))).app (op ⦋0⦌) x_Q) =
        SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U))) ∧
      overcategoryVertexEdgeMap ((simplicialOvercategoryRestrict
          (SSet.const (nerveEquiv.symm sqTopRight.{u + 2}))
          (by
            apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
            apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
            rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl) :
          simplicialOvercategory (partAQ hX U U' δ_U) ⟶
            simplicialOvercategory (SSet.const (coherentNerveVertex
              (show ambientOppositeQuasicategories.{u + 1} from op (partAX_qc hX))))).app (op ⦋0⦌) x_Q) =
        edgePosetDiagram (A := partAX_qc hX) (B := partAC hX U) (partAp hX U) ∧
      ∃ w₀ : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U)))
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u}))) _⦋0⦌,
        (pullback.fst (simplicialOvercategoryProjection
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
            (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U))))).app
          (op ⦋0⦌) w₀ =
          (partAres1_L hX U U' δ_U).app (op ⦋0⦌)
            ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
              ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι.app (op ⦋0⦌) f₀)) ∧
        (pullback.fst (simplicialOvercategoryProjection
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
            (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U))))).app
          (op ⦋0⦌) w₀ =
          (simplicialOvercategoryRestrict (SSet.const (nerveEquiv.symm sqBotLeft.{u + 2}))
            (by
              apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
              apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
              rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl) :
            simplicialOvercategory (partAQ hX U U' δ_U) ⟶
              simplicialOvercategory (SSet.const (coherentNerveVertex
                (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})))).app (op ⦋0⦌) x_Q := by
  dsimp only
  let X_qc := partAX_qc hX
  let C_U := partAC hX U
  have := hX.quasicategory_ambient
  have := C_U.2
  have : (sliceBase X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : (sliceBase X).op.Quasicategory := quasicategory_op
  let q_P := edgePosetDiagram (A := X_qc) (B := C_U) (partAp hX U)
  let resX_P := simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2))
    (edgePosetDiagram_δ_zero (A := X_qc) (B := C_U) (partAp hX U))
  let resC_P := simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2))
    (edgePosetDiagram_δ_one (A := X_qc) (B := C_U) (partAp hX U))
  let res_QP : simplicialOvercategory (partAQ hX U U' δ_U) ⟶ simplicialOvercategory q_P :=
    simplicialOvercategoryRestrict sqPosetInclP
      (sqDiagram_restrict_P (X := X_qc) (C_U := C_U) (partAp hX U) U' δ_U)
  have hQP_X : res_QP ≫ resX_P = partAresX_Q hX U U' δ_U :=
    simplicialOvercategoryRestrict_comp_local _ _ _ _ _ _ (by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply nerve.ext_of_isThin; funext i; fin_cases i; rfl)
  have hQP_C : res_QP ≫ resC_P = partAresC_Q hX U U' δ_U :=
    simplicialOvercategoryRestrict_comp_local _ _ _ _ _ _ (by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply nerve.ext_of_isThin; funext i; fin_cases i; rfl)
  let E_P_raw := pullback resX_P (sliceOverXOp hX)
  let r_QP_raw : partAE_Q_raw hX U U' δ_U ⟶ E_P_raw :=
    pullback.lift (pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX) ≫ res_QP)
      (pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX))
      (by rw [Category.assoc, hQP_X, pullback.condition])
  let P_EP : E_P_raw _⦋0⦌ → Prop := fun x ↦
    let V : X _⦋0⦌ := ((pullback.snd resX_P (sliceOverXOp hX)).app (op ⦋0⦌) x).down
    let C_V := partAC hX V
    let yC := resC_P.app (op ⦋0⦌) ((pullback.fst resX_P (sliceOverXOp hX)).app (op ⦋0⦌) x)
    ∃ w : (HigherToposTheory.rightMappingSpace
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V))
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))) _⦋0⦌,
      (pullback.fst (simplicialOvercategoryProjection
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V)))).app
        (op ⦋0⦌) w = yC ∧
      IsInverseImageFunctor (fiberVertexFunctor C_U C_V w)
  have hFstP (z : (partAE_Q_raw hX U U' δ_U) _⦋0⦌) :
      resC_P.app (op ⦋0⦌) ((pullback.fst resX_P (sliceOverXOp hX)).app (op ⦋0⦌) (r_QP_raw.app (op ⦋0⦌) z)) =
      (partAresC_Q hX U U' δ_U).app (op ⦋0⦌)
        ((pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) z) := by
    have hL : r_QP_raw ≫ pullback.fst resX_P (sliceOverXOp hX) =
        pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX) ≫ res_QP :=
      pullback.lift_fst _ _ _
    exact (congrArg (resC_P.app (op ⦋0⦌)) (ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌)) z)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hQP_C (op ⦋0⦌))
        ((pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) z))
  have hSndP (z : (partAE_Q_raw hX U U' δ_U) _⦋0⦌) :
      (pullback.snd resX_P (sliceOverXOp hX)).app (op ⦋0⦌) (r_QP_raw.app (op ⦋0⦌) z) =
      (pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) z := by
    have hL : r_QP_raw ≫ pullback.snd resX_P (sliceOverXOp hX) =
        pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX) :=
      pullback.lift_snd _ _ _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌)) z
  have hPQ_iff_EP (z : (partAE_Q_raw hX U U' δ_U) _⦋0⦌) :
      partAP_EQ hX U U' δ_U z ↔ P_EP (r_QP_raw.app (op ⦋0⦌) z) := by
    dsimp only [partAP_EQ, P_EP]
    have hCong : ∀ (v₁ v₂ : (sliceBase X) _⦋0⦌) (y₁ y₂ : _), v₁ = v₂ → y₁ = y₂ →
        ((∃ w : (HigherToposTheory.rightMappingSpace
          (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₁.down)))
          (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))) _⦋0⦌,
          (pullback.fst (simplicialOvercategoryProjection
            (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
              (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
            (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₁.down))))).app
            (op ⦋0⦌) w = y₁ ∧
          IsInverseImageFunctor (fiberVertexFunctor C_U (partAC hX v₁.down) w)) ↔
        (∃ w : (HigherToposTheory.rightMappingSpace
          (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₂.down)))
          (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))) _⦋0⦌,
          (pullback.fst (simplicialOvercategoryProjection
            (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
              (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
            (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₂.down))))).app
            (op ⦋0⦌) w = y₂ ∧
          IsInverseImageFunctor (fiberVertexFunctor C_U (partAC hX v₂.down) w))) := by
      rintro _ _ _ _ rfl rfl; exact Iff.rfl
    exact hCong _ _ _ _ (hSndP z).symm (hFstP z).symm
  have hResQP_triv : trivialKanFibrations res_QP :=
    Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      sqPosetInclP ((isLeftAnodyne_iff_leftAnodyneExtensions _).1 isLeftAnodyne_sqPosetInclP) _
  have hPbQP : IsPullback (pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)) r_QP_raw
      res_QP (pullback.fst resX_P (sliceOverXOp hX)) := by
    refine ⟨⟨pullback.lift_fst _ _ _ |>.symm⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦
      pullback.lift s.fst (s.snd ≫ pullback.snd resX_P (sliceOverXOp hX)) (by
        rw [← hQP_X, ← Category.assoc, s.condition, Category.assoc, pullback.condition, ← Category.assoc]))
      (fun s ↦ pullback.lift_fst _ _ _)
      (fun s ↦ by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, s.condition]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd])
      (fun s m hm1 hm2 ↦ by
        apply pullback.hom_ext
        · rw [pullback.lift_fst]; exact hm1
        · rw [pullback.lift_snd, ← hm2, Category.assoc, pullback.lift_snd])⟩⟩
  have hR_QP_raw_triv : trivialKanFibrations r_QP_raw := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hResQP_triv ⊢
    exact (monomorphisms SSet.{u + 2}).rlp.of_isPullback hPbQP hResQP_triv
  let E_U_op : SSet.{u + 2} := componentSubcomplex E_P_raw P_EP
  let Etilde_U_op : SSet.{u + 2} := componentSubcomplex (partAE_Q_raw hX U U' δ_U) (partAP_EQ hX U U' δ_U)
  let F_U_op : SSet.{u + 2} := componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)
  let r_QP : Etilde_U_op ⟶ E_U_op := componentSubcomplexMap r_QP_raw (fun z hz ↦ (hPQ_iff_EP z).1 hz)
  have hR_QP_triv : trivialKanFibrations r_QP :=
    trivialKanFibrations_componentSubcomplexMap hR_QP_raw_triv hPQ_iff_EP
  have hRF_Q := partA_hRF_Q hX U U' δ_U
  have hRF_L := partA_hRF_L hX U U' δ_U
  have hEv_cat : categoricalEquivalences (partAev_QL hX U U' ho_U δ_U) := by
    let mOver : Over.mk ((componentSubcomplex (partAE_Q_raw hX U U' δ_U) (partAP_EQ hX U U' δ_U)).ι ≫
          pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)) ⟶
        Over.mk ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι ≫
          pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)) :=
      Over.homMk (partAev_QL hX U U' ho_U δ_U) (partAev_QL_proj hX U U' ho_U δ_U)
    have hPW : RightFibrationPointwiseEquivalence mOver := by
      intro b
      obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.symm.surjective b
      rw [SSet.yonedaEquiv_symm_zero]
      rcases v with ⟨V⟩
      exact partA_vertexFiber_homotopyInverse hX U U' hp_U o_U ho_U δ_U hClass V
    exact ((rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence mOver hRF_Q hRF_L).1 hPW).categoricalEquivalences
  have hIsoE := exists_eULTopOpIso hX U
  dsimp only at hIsoE
  rcases hIsoE with ⟨e, he_snd, he_U, he_const⟩
  let uLTop := (etaleSliceLTopEmbedding hX).app (op ⦋0⦌) (sliceBaseOpVertex U)
  let E_U_LTop := pullback (simplicialUndercategoryProjection (SSet.const uLTop : (Δ[0] : SSet.{u + 2}) ⟶ _))
    (etaleSliceLTopEmbedding hX)
  let e₀LTop : E_U_LTop _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const (undercategoryIdVertex uLTop))
      (SSet.const (sliceBaseOpVertex U))
      (by rw [SSet.const_comp, SSet.const_comp, simplicialUndercategoryProjection_undercategoryIdVertex]))
  let e₀_op : E_U_op _⦋0⦌ := e.hom.app (op ⦋0⦌) (opObjEquiv.symm e₀LTop)
  obtain ⟨e0t, he0t⟩ := exists_lift_vertex_of_trivialKanFibrations hR_QP_triv e₀_op
  let f₀ : F_U_op _⦋0⦌ := (partAev_QL hX U U' ho_U δ_U).app (op ⦋0⦌) e0t
  have : Etilde_U_op.Quasicategory := by
    have : InnerFibration ((componentSubcomplex (partAE_Q_raw hX U U' δ_U) (partAP_EQ hX U U' δ_U)).ι ≫
        pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)) :=
      (SSet.innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hRF_Q)
    exact quasicategory_of_innerFibration
      ((componentSubcomplex (partAE_Q_raw hX U U' δ_U) (partAP_EQ hX U U' δ_U)).ι ≫
        pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX))
  have : F_U_op.Quasicategory := by
    have : InnerFibration ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι ≫
        pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)) :=
      (SSet.innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hRF_L)
    exact quasicategory_of_innerFibration
      ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι ≫
        pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX))
  have : E_U_LTop.Quasicategory := by
    have : (simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hX)) :
        (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))).Quasicategory :=
      quasicategory_simplicialUndercategory _
    have hLF : leftFibrations (pullback.snd (simplicialUndercategoryProjection (SSet.const uLTop :
        (Δ[0] : SSet.{u + 2}) ⟶ _)) (etaleSliceLTopEmbedding hX)) :=
      leftFibrations.of_isPullback
        (IsPullback.of_hasPullback _ _)
        ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _))
    have : InnerFibration (pullback.snd (simplicialUndercategoryProjection (SSet.const uLTop :
        (Δ[0] : SSet.{u + 2}) ⟶ _)) (etaleSliceLTopEmbedding hX)) :=
      (SSet.innerFibration_iff _).2 (leftFibrations_le_innerFibrations _ hLF)
    exact quasicategory_of_innerFibration
      (pullback.snd (simplicialUndercategoryProjection (SSet.const uLTop :
        (Δ[0] : SSet.{u + 2}) ⟶ _)) (etaleSliceLTopEmbedding hX))
  have : E_U_LTop.op.Quasicategory := quasicategory_op
  have : E_U_op.Quasicategory := quasicategory_of_iso e.symm
  have hR_QP_cat : categoricalEquivalences r_QP :=
    categoricalEquivalence_of_rlp_monomorphisms
      (by rwa [← trivialKanFibrations_eq_rlp_monomorphisms])
  let x₀ := (componentSubcomplex (partAE_Q_raw hX U U' δ_U) (partAP_EQ hX U U' δ_U)).ι.app (op ⦋0⦌) e0t
  let x_Q : (simplicialOvercategory (partAQ hX U U' δ_U)) _⦋0⦌ :=
    (pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) x₀
  have hRP_x₀ : r_QP_raw.app (op ⦋0⦌) x₀ = (componentSubcomplex E_P_raw P_EP).ι.app (op ⦋0⦌) e₀_op :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (componentSubcomplexMap_ι r_QP_raw (fun z hz ↦ (hPQ_iff_EP z).1 hz)) (op ⦋0⦌)) e0t).symm.trans
      (congrArg ((componentSubcomplex E_P_raw P_EP).ι.app (op ⦋0⦌)) he0t)
  have hEv_x₀ : (partAev_QL_raw hX U U' δ_U).app (op ⦋0⦌) x₀ =
      (componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι.app (op ⦋0⦌) f₀ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (componentSubcomplexMap_ι (partAev_QL_raw hX U U' δ_U) (partA_hMapQL hX U U' ho_U δ_U)) (op ⦋0⦌)) e0t).symm
  have he0t_U : (pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) x₀ =
      ULift.up.{u + 2, u + 1} U :=
    (hSndP x₀).symm.trans ((congrArg ((pullback.snd resX_P (sliceOverXOp hX)).app (op ⦋0⦌)) hRP_x₀).trans he_U)
  have hf₀_U : (pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
      ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι.app (op ⦋0⦌) f₀) =
      ULift.up.{u + 2, u + 1} U :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (partAev_QL_proj hX U U' ho_U δ_U) (op ⦋0⦌)) e0t).trans he0t_U
  have hx_f0 : (pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
      ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι.app (op ⦋0⦌) f₀) =
      (simplicialOvercategoryRestrict (nerveMap lPosetToSq.{u + 2}.monotone.functor) rfl).app (op ⦋0⦌) x_Q := by
    rw [← hEv_x₀]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (show partAev_QL_raw hX U U' δ_U ≫ pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) =
        pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX) ≫
          simplicialOvercategoryRestrict (nerveMap lPosetToSq.{u + 2}.monotone.functor) rfl from
        pullback.lift_fst _ _ _) (op ⦋0⦌)) x₀
  have hx_topRight_raw : (partAresX_Q hX U U' δ_U).app (op ⦋0⦌) x_Q =
      (sliceOverXOp hX).app (op ⦋0⦌) (ULift.up U) := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := partAresX_Q hX U U' δ_U) (g := sliceOverXOp hX)) (op ⦋0⦌)) x₀
    exact h1.trans (congrArg ((sliceOverXOp hX).app (op ⦋0⦌)) he0t_U)
  have hx_proj : (simplicialOvercategoryProjection (partAQ hX U U' δ_U)).app (op ⦋0⦌) x_Q =
      coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U) := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (simplicialOvercategoryRestrict_projection _ (partA_hQX hX U U' δ_U)) (op ⦋0⦌)) x_Q
    exact h1.symm.trans ((congrArg ((simplicialOvercategoryProjection _).app (op ⦋0⦌)) hx_topRight_raw).trans
      (sliceOverXOp_vertex_edge hX U).1)
  have hx_topRight : overcategoryVertexEdgeMap ((simplicialOvercategoryRestrict
        (SSet.const (nerveEquiv.symm sqTopRight.{u + 2}))
        (by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
          rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl) :
        simplicialOvercategory (partAQ hX U U' δ_U) ⟶
          simplicialOvercategory (SSet.const (coherentNerveVertex
            (show ambientOppositeQuasicategories.{u + 1} from op X_qc)))).app (op ⦋0⦌) x_Q) =
      edgePosetDiagram (A := X_qc) (B := C_U) (partAp hX U) := by
    have hEqRes : (partAresX_Q hX U U' δ_U).app (op ⦋0⦌) x_Q =
        (simplicialOvercategoryRestrict (SSet.const (nerveEquiv.symm sqTopRight.{u + 2})) _).app (op ⦋0⦌) x_Q := rfl
    rw [← hEqRes, hx_topRight_raw]
    exact (sliceOverXOp_vertex_edge hX U).2.1
  let yC₀ := (partAresC_Q hX U U' δ_U).app (op ⦋0⦌) x_Q
  have hyC₀_eq : yC₀ = resC_P.app (op ⦋0⦌) ((pullback.fst resX_P (sliceOverXOp hX)).app (op ⦋0⦌)
      ((componentSubcomplex E_P_raw P_EP).ι.app (op ⦋0⦌) e₀_op)) :=
    (hFstP x₀).symm.trans (congrArg (fun z ↦ resC_P.app (op ⦋0⦌)
      ((pullback.fst resX_P (sliceOverXOp hX)).app (op ⦋0⦌) z)) hRP_x₀)
  have hyC₀_edge : overcategoryVertexEdgeMap yC₀ =
      SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) := by
    rw [hyC₀_eq]; exact he_const
  refine ⟨f₀, x_Q, fun hf₀_fin ↦ ?_, hf₀_U, hx_f0, hx_proj, hyC₀_edge, hx_topRight, ?_⟩
  · have he0t_fin : IsFinal Etilde_U_op e0t :=
      (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hEv_cat e0t).2 hf₀_fin
    have he₀_op_fin : IsFinal E_U_op e₀_op :=
      he0t ▸ (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hR_QP_cat e0t).1 he0t_fin
    have he₀_fin : IsFinal E_U_LTop.op (opObjEquiv.symm e₀LTop) := by
      have h := IsFinal.map_iso he₀_op_fin e.symm
      have hEq := ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) (opObjEquiv.symm e₀LTop)
      exact hEq ▸ h
    exact (isInitial_iff_isFinal_op e₀LTop).2 he₀_fin
  · have hyC₀_proj : (simplicialOvercategoryProjection _).app (op ⦋0⦌) yC₀ =
        coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U) := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (simplicialOvercategoryRestrict_projection _ (partA_hQC hX U U' δ_U)) (op ⦋0⦌)) x_Q
      exact h1.trans hx_proj
    let wC₀ : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.const yC₀) (𝟙 _)
        (by rw [SSet.const_comp, Category.id_comp, hyC₀_proj]))
    have hwC₀_fst : (pullback.fst (simplicialOvercategoryProjection
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)))).app
        (op ⦋0⦌) wC₀ = yC₀ := by
      dsimp only [wC₀]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
    have hQuad := partA_hQDelta_homotopic hX U U' δ_U x₀
    dsimp only at hQuad
    have hQuadCong : ∀ (v₁ v₂ : (sliceBase X) _⦋0⦌), v₁ = v₂ →
        (∀ (wC : (HigherToposTheory.rightMappingSpace
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₁.down)))
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))) _⦋0⦌),
          (pullback.fst (simplicialOvercategoryProjection
            (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
              (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
            (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₁.down))))).app
            (op ⦋0⦌) wC = yC₀ →
          ∃ w1 : (HigherToposTheory.rightMappingSpace
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₁.down)))
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u}))) _⦋0⦌,
            (pullback.fst (simplicialOvercategoryProjection
              (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
                (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
              (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₁.down))))).app
              (op ⦋0⦌) w1 =
              (partAres1_L hX U U' δ_U).app (op ⦋0⦌)
                ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
                  ((partAev_QL_raw hX U U' δ_U).app (op ⦋0⦌) x₀)) ∧
            AreHomotopic (fiberVertexFunctor qcArrow.{u} (partAC hX v₁.down) w1)
              (SSet.yonedaEquiv.symm δ_U.edge ≫ fiberVertexFunctor C_U (partAC hX v₁.down) wC)) →
        (∀ (wC : (HigherToposTheory.rightMappingSpace
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₂.down)))
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))) _⦋0⦌),
          (pullback.fst (simplicialOvercategoryProjection
            (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
              (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
            (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₂.down))))).app
            (op ⦋0⦌) wC = yC₀ →
          ∃ w1 : (HigherToposTheory.rightMappingSpace
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₂.down)))
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u}))) _⦋0⦌,
            (pullback.fst (simplicialOvercategoryProjection
              (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
                (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
              (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₂.down))))).app
              (op ⦋0⦌) w1 =
              (partAres1_L hX U U' δ_U).app (op ⦋0⦌)
                ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
                  ((partAev_QL_raw hX U U' δ_U).app (op ⦋0⦌) x₀)) ∧
            AreHomotopic (fiberVertexFunctor qcArrow.{u} (partAC hX v₂.down) w1)
              (SSet.yonedaEquiv.symm δ_U.edge ≫ fiberVertexFunctor C_U (partAC hX v₂.down) wC)) := by
      rintro _ _ rfl h; exact h
    obtain ⟨w₀, hw₀_fst, -⟩ := hQuadCong _ _ he0t_U hQuad wC₀ hwC₀_fst
    rw [hEv_x₀] at hw₀_fst
    refine ⟨w₀, hw₀_fst, hw₀_fst.trans ?_⟩
    rw [hx_f0]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (simplicialOvercategoryRestrict_comp_local
        (nerveMap lPosetToSq.{u + 2}.monotone.functor) rfl
        (SSet.const (nerveEquiv.symm (lPosetOrderD.{u + 2} ⟨0⟩))) (partA_hL1 hX U U' δ_U)
        (SSet.const (nerveEquiv.symm sqBotLeft.{u + 2})) _
        (by
          apply SSet.yonedaEquiv.injective; rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
          apply nerve.ext_of_isThin; funext i; fin_cases i; rfl))
      (op ⦋0⦌)) x_Q

set_option maxHeartbeats 1000000 in
/-- Data-exposing variant of `exists_mD_over_base` (`PartBStep1b`) that also exposes the ambient
cylinder `H_D` and the strict projection identity `K ≫ d₀.left = H_S ≫ m₀_amb`. -/
private theorem exists_mD_over_base_with_HD {S : SSet.{u + 2}} (p : S ⟶ (largeCatInfinity.{u}).op)
    (Z : MarkedSSetOver S) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (hp : CartesianFibrationClassifiedBy Z p) :
    let δ₀ : qcPoint.{u}.1 ⟶ qcArrow.{u}.1 := stdSimplex.δ (0 : Fin 2)
    let pAmb : S ⟶ ambientOppositeCatInfinity.{u + 1} := p ≫ catInfinity.oppositeIso.{u + 1}.hom
    let q_D : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} := edgePosetDiagram δ₀
    let r_D0 : simplicialOvercategory q_D ⟶
        simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) (edgePosetDiagram_δ_zero δ₀)
    let r_D1 : simplicialOvercategory q_D ⟶
        simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcArrow.{u})) :=
      simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) (edgePosetDiagram_δ_one δ₀)
    let P_D := pullback (simplicialOvercategoryProjection q_D) pAmb
    let P_0_amb := pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) pAmb
    let P_1_amb := pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcArrow.{u}))) pAmb
    let r_D0_S : P_D ⟶ P_0_amb :=
      pullback.lift (pullback.fst _ _ ≫ r_D0) (pullback.snd _ _)
        (by rw [Category.assoc, simplicialOvercategoryRestrict_projection, pullback.condition])
    let r_D1_S : P_D ⟶ P_1_amb :=
      pullback.lift (pullback.fst _ _ ≫ r_D1) (pullback.snd _ _)
        (by rw [Category.assoc, simplicialOvercategoryRestrict_projection, pullback.condition])
    let Q_0 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
    let Q_1 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z)
    let d₀ : Q_1 ⟶ Q_0 :=
      coefficientRestrictionMap ((SSet.uliftFunctor.{u + 2, u + 1}).map δ₀) Z
    let m₀_amb : P_0_amb ⟶ Q_0.left :=
      (classifierOverAmbIso p qcPoint.{u}).hom.left ≫ (classifierCoefficientMap p Z hZ hp qcPoint.{u}).left
    let m₁_amb : P_1_amb ⟶ Q_1.left :=
      (classifierOverAmbIso p qcArrow.{u}).hom.left ≫ (classifierCoefficientMap p Z hZ hp qcArrow.{u}).left
    ∃ (H_D : simplicialOvercategory q_D ⊗ coherentIso.{u + 2} ⟶
        simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})))
      (hHD_proj : H_D ≫ simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})) =
        fst (simplicialOvercategory q_D) coherentIso.{u + 2} ≫ simplicialOvercategoryProjection q_D),
      lift (𝟙 (simplicialOvercategory q_D)) (SSet.const coherentIso.x₀) ≫ H_D = r_D0 ∧
      lift (𝟙 (simplicialOvercategory q_D)) (SSet.const coherentIso.x₁) ≫ H_D = r_D1 ≫ (preAmb δ₀).left ∧
      let H_S : P_D ⊗ coherentIso.{u + 2} ⟶ P_0_amb :=
        pullback.lift
          ((pullback.fst (simplicialOvercategoryProjection q_D) pAmb ▷ coherentIso.{u + 2}) ≫ H_D)
          (fst P_D coherentIso.{u + 2} ≫ pullback.snd (simplicialOvercategoryProjection q_D) pAmb)
          (by rw [Category.assoc, hHD_proj, whiskerRight_fst_assoc, Category.assoc, pullback.condition])
      ∃ (K : P_D ⊗ coherentIso.{u + 2} ⟶ Q_1.left)
        (hK_proj : K ≫ Q_1.hom =
          fst P_D coherentIso.{u + 2} ≫ pullback.snd (simplicialOvercategoryProjection q_D) pAmb),
        K ≫ d₀.left = H_S ≫ m₀_amb ∧
        (coherentEndpoint P_D coherentIso.x₀ ≫ K) ≫ d₀.left = r_D0_S ≫ m₀_amb ∧
        coherentEndpoint P_D coherentIso.x₁ ≫ K = r_D1_S ≫ m₁_amb ∧
        RightFibrationPointwiseEquivalence
          (Over.homMk (coherentEndpoint P_D coherentIso.x₀ ≫ K) (by
            rw [Category.assoc, hK_proj, ← Category.assoc]
            dsimp only [coherentEndpoint]
            rw [lift_fst]; exact Category.id_comp _) :
            Over.mk (pullback.snd (simplicialOvercategoryProjection q_D) pAmb) ⟶ Q_1) := by
  intro δ₀ pAmb q_D r_D0 r_D1 P_D P_0_amb P_1_amb r_D0_S r_D1_S Q_0 Q_1 d₀ m₀_amb m₁_amb
  have hHD := exists_coherentCylinder_qD.{u}
  dsimp only at hHD
  rcases hHD with ⟨H_D, hHD_proj, hHD_0, hHD_1⟩
  let H_S : P_D ⊗ coherentIso.{u + 2} ⟶ P_0_amb :=
    pullback.lift
      ((pullback.fst (simplicialOvercategoryProjection q_D) pAmb ▷ coherentIso.{u + 2}) ≫ H_D)
      (fst P_D coherentIso.{u + 2} ≫ pullback.snd (simplicialOvercategoryProjection q_D) pAmb)
      (by rw [Category.assoc, hHD_proj, whiskerRight_fst_assoc, Category.assoc, pullback.condition])
  have hHS_0 : coherentEndpoint P_D coherentIso.x₀ ≫ H_S = r_D0_S := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      have hNat : coherentEndpoint P_D coherentIso.x₀ ≫
          (pullback.fst (simplicialOvercategoryProjection q_D) pAmb ▷ coherentIso.{u + 2}) =
          pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫
            lift (𝟙 _) (SSet.const coherentIso.x₀) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [coherentEndpoint]
        · simp [coherentEndpoint, SSet.comp_const]
      rw [← Category.assoc, hNat, Category.assoc, hHD_0]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc]
      simp [coherentEndpoint]
  have hHS_1 : coherentEndpoint P_D coherentIso.x₁ ≫ H_S =
      r_D1_S ≫ ((Over.pullback pAmb).map (preAmb δ₀)).left := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      have hPull : ((Over.pullback pAmb).map (preAmb δ₀)).left ≫
          pullback.fst (simplicialOvercategoryProjection
            (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) pAmb =
          pullback.fst (simplicialOvercategoryProjection
            (coherentUnstraighteningNervePoint (coefficientObject qcArrow.{u}))) pAmb ≫
            (preAmb δ₀).left := pullback.lift_fst _ _ _
      rw [Category.assoc, hPull, ← Category.assoc]
      dsimp only [r_D1_S]
      rw [← Category.assoc, pullback.lift_fst, Category.assoc]
      have hNat : coherentEndpoint P_D coherentIso.x₁ ≫
          (pullback.fst (simplicialOvercategoryProjection q_D) pAmb ▷ coherentIso.{u + 2}) =
          pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫
            lift (𝟙 _) (SSet.const coherentIso.x₁) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [coherentEndpoint]
        · simp [coherentEndpoint, SSet.comp_const]
      rw [← Category.assoc, hNat, Category.assoc, hHD_1, ← Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc]
      have hSnd : ((Over.pullback pAmb).map (preAmb δ₀)).left ≫
          pullback.snd (simplicialOvercategoryProjection
            (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) pAmb =
          pullback.snd (simplicialOvercategoryProjection
            (coherentUnstraighteningNervePoint (coefficientObject qcArrow.{u}))) pAmb :=
        pullback.lift_snd _ _ _
      rw [hSnd]
      dsimp only [r_D1_S]
      rw [pullback.lift_snd, ← Category.assoc]
      dsimp only [coherentEndpoint]
      rw [lift_fst, Category.id_comp]
  have hComm : (r_D1_S ≫ m₁_amb) ≫ d₀.left =
      coherentEndpoint P_D coherentIso.x₁ ≫ (H_S ≫ m₀_amb) := by
    rw [← Category.assoc (coherentEndpoint P_D coherentIso.x₁), hHS_1, Category.assoc, Category.assoc,
      Category.assoc]
    apply congrArg (r_D1_S ≫ ·)
    have hPre := congrArg Over.Hom.left (preAmb_pullback p δ₀)
    have hNat := congrArg Over.Hom.left (classifierCoefficientPre_comp_map p Z hZ hp δ₀)
    simp only [Over.comp_left] at hPre hNat
    calc ((classifierOverAmbIso p qcArrow.{u}).hom.left ≫
            (classifierCoefficientMap p Z hZ hp qcArrow.{u}).left) ≫ d₀.left
      _ = (classifierOverAmbIso p qcArrow.{u}).hom.left ≫
            ((classifierCoefficientMap p Z hZ hp qcArrow.{u}).left ≫ d₀.left) := by
            simp only [Category.assoc]
      _ = (classifierOverAmbIso p qcArrow.{u}).hom.left ≫
            ((classifierCoefficientPre p δ₀).left ≫
              (classifierCoefficientMap p Z hZ hp qcPoint.{u}).left) := by
            rw [← hNat]
      _ = ((classifierOverAmbIso p qcArrow.{u}).hom.left ≫ (classifierCoefficientPre p δ₀).left) ≫
            (classifierCoefficientMap p Z hZ hp qcPoint.{u}).left := by
            simp only [Category.assoc]
      _ = (((Over.pullback pAmb).map (preAmb δ₀)).left ≫
            (classifierOverAmbIso p qcPoint.{u}).hom.left) ≫
            (classifierCoefficientMap p Z hZ hp qcPoint.{u}).left := by
            rw [← hPre]
      _ = ((Over.pullback pAmb).map (preAmb δ₀)).left ≫
            (classifierOverAmbIso p qcPoint.{u}).hom.left ≫
            (classifierCoefficientMap p Z hZ hp qcPoint.{u}).left := by
            simp only [Category.assoc]
  have hRA : rightAnodyneExtensions (coherentEndpoint P_D coherentIso.x₁) :=
    rightAnodyneExtensions_coherentEndpoint P_D coherentIso.x₁
  have hMonoDelta : Mono ((SSet.uliftFunctor.{u + 2, u + 1}).map δ₀) := by
    have : Mono δ₀ := inferInstance
    infer_instance
  have hRF_d0 : rightFibrations d₀.left :=
    rightFibrations_coefficientRestrictionMap_of_mono
      ((SSet.uliftFunctor.{u + 2, u + 1}).map δ₀) Z hZ
  have hLiftProp : HasLiftingProperty (coherentEndpoint P_D coherentIso.x₁) d₀.left :=
    hRA d₀.left hRF_d0
  obtain ⟨l⟩ := (hLiftProp.sq_hasLift ⟨hComm⟩).exists_lift
  let K : P_D ⊗ coherentIso.{u + 2} ⟶ Q_1.left := l.l
  have hK_1 : coherentEndpoint P_D coherentIso.x₁ ≫ K = r_D1_S ≫ m₁_amb := l.fac_left
  have hK_d0 : K ≫ d₀.left = H_S ≫ m₀_amb := l.fac_right
  have hm0_proj : m₀_amb ≫ Q_0.hom =
      pullback.snd (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) pAmb := by
    dsimp only [m₀_amb]
    rw [Category.assoc, Over.w (classifierCoefficientMap p Z hZ hp qcPoint.{u})]
    exact Over.w (classifierOverAmbIso p qcPoint.{u}).hom
  have hm1_proj : m₁_amb ≫ Q_1.hom =
      pullback.snd (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject qcArrow.{u}))) pAmb := by
    dsimp only [m₁_amb]
    rw [Category.assoc, Over.w (classifierCoefficientMap p Z hZ hp qcArrow.{u})]
    exact Over.w (classifierOverAmbIso p qcArrow.{u}).hom
  have hK_proj : K ≫ Q_1.hom =
      fst P_D coherentIso.{u + 2} ≫ pullback.snd (simplicialOvercategoryProjection q_D) pAmb := by
    have hw : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
    rw [← hw, ← Category.assoc, hK_d0, Category.assoc, hm0_proj]
    exact pullback.lift_snd _ _ _
  have hK_0_d0 : (coherentEndpoint P_D coherentIso.x₀ ≫ K) ≫ d₀.left = r_D0_S ≫ m₀_amb := by
    rw [Category.assoc, hK_d0, ← Category.assoc, hHS_0]
  refine ⟨H_D, hHD_proj, hHD_0, hHD_1, K, hK_proj, hK_d0, hK_0_d0, hK_1, ?_⟩
  intro b
  let pPD := pullback.snd (simplicialOvercategoryProjection q_D) pAmb
  let pP1 := pullback.snd (simplicialOvercategoryProjection
    (coherentUnstraighteningNervePoint (coefficientObject qcArrow.{u}))) pAmb
  let m_D_over : Over.mk pPD ⟶ Q_1 :=
    Over.homMk (coherentEndpoint P_D coherentIso.x₀ ≫ K) (by
      rw [Category.assoc, hK_proj, ← Category.assoc]
      dsimp only [coherentEndpoint]
      rw [lift_fst]; exact Category.id_comp _)
  let rD1_over : Over.mk pPD ⟶ Over.mk pP1 := Over.homMk r_D1_S (pullback.lift_snd _ _ _)
  let m1_over : Over.mk pP1 ⟶ Q_1 := Over.homMk m₁_amb hm1_proj
  have : ambientOppositeCatInfinity.{u + 1}.Quasicategory := quasicategory_ambientOppositeCatInfinity
  have : (largeCatInfinity.{u}).op.Quasicategory := quasicategory_op
  have hRF_PD : rightFibrations pPD := rightFibrations.pullback_snd _ _
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection q_D))
  have hRF_P1 : rightFibrations pP1 := rightFibrations.pullback_snd _ _
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  have hRF_Q1 : rightFibrations Q_1.hom :=
    MarkedSSet.rightFibrations_coefficientProjection (catInfinity.lift qcArrow.{u}) Z hZ
  have : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_standardPoint
  have : (pullback pPD b).KanComplex := kanComplex_pullback_of_rightFibrations _ hRF_PD b
  have : (pullback pP1 b).KanComplex := kanComplex_pullback_of_rightFibrations _ hRF_P1 b
  have : (pullback Q_1.hom b).KanComplex := kanComplex_pullback_of_rightFibrations _ hRF_Q1 b
  have hrD1_triv : trivialKanFibrations r_D1 :=
    Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      (stdSimplex.δ (1 : Fin 2))
      ((isLeftAnodyne_iff_leftAnodyneExtensions _).1 isLeftAnodyne_stdSimplex_δ_one)
      (edgePosetDiagram_δ_one δ₀)
  have hPb_rD1 : IsPullback (pullback.fst (simplicialOvercategoryProjection q_D) pAmb) r_D1_S
      r_D1 (pullback.fst (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject qcArrow.{u}))) pAmb) := by
    refine ⟨⟨(pullback.lift_fst _ _ _).symm⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ pullback.lift s.fst (s.snd ≫ pP1) (by
        have hProj : r_D1 ≫ simplicialOvercategoryProjection
            (coherentUnstraighteningNervePoint (coefficientObject qcArrow.{u})) =
            simplicialOvercategoryProjection q_D :=
          simplicialOvercategoryRestrict_projection (stdSimplex.δ (1 : Fin 2))
            (edgePosetDiagram_δ_one δ₀)
        rw [← hProj, ← Category.assoc, s.condition, Category.assoc, pullback.condition,
          Category.assoc]))
      (fun s ↦ pullback.lift_fst _ _ _)
      (fun s ↦ by
        apply pullback.hom_ext
        · dsimp only [r_D1_S]; rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, s.condition]
        · dsimp only [r_D1_S]; rw [Category.assoc, pullback.lift_snd, pullback.lift_snd])
      (fun s m hm1 hm2 ↦ by
        apply pullback.hom_ext
        · rw [pullback.lift_fst]; exact hm1
        · rw [pullback.lift_snd, ← hm2, Category.assoc]; dsimp only [r_D1_S]
          exact congrArg (m ≫ ·) (pullback.lift_snd _ _ _).symm)⟩⟩
  have hrD1_S_triv : trivialKanFibrations r_D1_S := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hrD1_triv ⊢
    exact (monomorphisms SSet.{u + 2}).rlp.of_isPullback hPb_rD1 hrD1_triv
  have hrD1_fib_triv : trivialKanFibrations (vertexFiberMap pPD pP1 r_D1_S rD1_over.w b) := by
    have hPbFib : IsPullback (pullback.fst pPD b) (vertexFiberMap pPD pP1 r_D1_S rD1_over.w b)
        r_D1_S (pullback.fst pP1 b) := by
      refine ⟨⟨(pullback.lift_fst _ _ _).symm⟩, ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ pullback.lift s.fst (s.snd ≫ pullback.snd pP1 b) (by
          have hrw : r_D1_S ≫ pP1 = pPD := pullback.lift_snd _ _ _
          rw [← hrw, ← Category.assoc, s.condition, Category.assoc, pullback.condition,
            Category.assoc]))
        (fun s ↦ pullback.lift_fst _ _ _)
        (fun s ↦ by
          apply pullback.hom_ext
          · dsimp only [vertexFiberMap]; rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, s.condition]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _)
        (fun s m hm1 hm2 ↦ by
          apply pullback.hom_ext
          · rw [pullback.lift_fst]; exact hm1
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hrD1_S_triv ⊢
    exact (monomorphisms SSet.{u + 2}).rlp.of_isPullback hPbFib hrD1_S_triv
  have hHI_rD1 : HasSimplicialHomotopyInverse (vertexFiberMap pPD pP1 r_D1_S rD1_over.w b) :=
    LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (by rwa [← trivialKanFibrations_eq_rlp_monomorphisms])
  let A_kan : KanHomotopyCategory.{u + 2} := ⟨pullback pPD b, inferInstance⟩
  let P1_kan : KanHomotopyCategory.{u + 2} := ⟨pullback pP1 b, inferInstance⟩
  let C1_kan : KanHomotopyCategory.{u + 2} :=
    ⟨pullback (classifierCoefficientOver p qcArrow.{u}).hom b,
      kanComplex_pullback_of_rightFibrations _
        (rightFibrations.pullback_snd _ _ ((isRightFibration_iff_rightFibrations _).1
          (isRightFibration_simplicialOvercategoryProjection _))) b⟩
  let B_kan : KanHomotopyCategory.{u + 2} := ⟨pullback Q_1.hom b, inferInstance⟩
  have hHI_m1 : HasSimplicialHomotopyInverse (vertexFiberMap pP1 Q_1.hom m₁_amb hm1_proj b) := by
    have hComp : vertexFiberMap pP1 Q_1.hom m₁_amb hm1_proj b =
        vertexFiberMap pP1 (classifierCoefficientOver p qcArrow.{u}).hom
          (classifierOverAmbIso p qcArrow.{u}).hom.left
          (Over.w (classifierOverAmbIso p qcArrow.{u}).hom) b ≫
        vertexFiberMap (classifierCoefficientOver p qcArrow.{u}).hom Q_1.hom
          (classifierCoefficientMap p Z hZ hp qcArrow.{u}).left
          (Over.w (classifierCoefficientMap p Z hZ hp qcArrow.{u})) b := by
      apply pullback.hom_ext
      · simp [vertexFiberMap, m₁_amb]
      · simp [vertexFiberMap]
    have hIso : IsIso (vertexFiberMap pP1 (classifierCoefficientOver p qcArrow.{u}).hom
        (classifierOverAmbIso p qcArrow.{u}).hom.left
        (Over.w (classifierOverAmbIso p qcArrow.{u}).hom) b) := by
      refine ⟨⟨vertexFiberMap (classifierCoefficientOver p qcArrow.{u}).hom pP1
        (classifierOverAmbIso p qcArrow.{u}).inv.left
        (Over.w (classifierOverAmbIso p qcArrow.{u}).inv) b, ?_, ?_⟩⟩
      · apply pullback.hom_ext
        · simp only [vertexFiberMap, Category.assoc, pullback.lift_fst, Category.id_comp]
          rw [← Category.assoc, pullback.lift_fst, Category.assoc]
          change pullback.fst pP1 b ≫ ((classifierOverAmbIso p qcArrow.{u}).hom ≫
            (classifierOverAmbIso p qcArrow.{u}).inv).left = _
          rw [Iso.hom_inv_id]; exact Category.comp_id _
        · simp [vertexFiberMap]
      · apply pullback.hom_ext
        · simp only [vertexFiberMap, Category.assoc, pullback.lift_fst, Category.id_comp]
          rw [← Category.assoc, pullback.lift_fst, Category.assoc]
          change pullback.fst _ b ≫ ((classifierOverAmbIso p qcArrow.{u}).inv ≫
            (classifierOverAmbIso p qcArrow.{u}).hom).left = _
          rw [Iso.inv_hom_id]; exact Category.comp_id _
        · simp [vertexFiberMap]
    have : C1_kan.obj.KanComplex := C1_kan.isKan
    have hIso1 : IsIso (KanHomotopyCategory.classOf (X := P1_kan) (Y := C1_kan)
        (vertexFiberMap pP1 (classifierCoefficientOver p qcArrow.{u}).hom
          (classifierOverAmbIso p qcArrow.{u}).hom.left
          (Over.w (classifierOverAmbIso p qcArrow.{u}).hom) b)) := by
      rw [KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse]
      exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_of_isIso _ _)
    have hIso2 : IsIso (KanHomotopyCategory.classOf (X := C1_kan) (Y := B_kan)
        (vertexFiberMap (classifierCoefficientOver p qcArrow.{u}).hom Q_1.hom
          (classifierCoefficientMap p Z hZ hp qcArrow.{u}).left
          (Over.w (classifierCoefficientMap p Z hZ hp qcArrow.{u})) b)) := by
      rw [KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse]
      exact rightFibrationPointwiseEquivalence_classifierCoefficientMap p Z hZ hp qcArrow.{u} b
    rw [← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      (X := P1_kan) (Y := B_kan), hComp, KanHomotopyCategory.classOf_comp (Y := C1_kan)]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hIso1 hIso2
  have hHI_1 : HasSimplicialHomotopyInverse
      (vertexFiberMap pPD Q_1.hom (r_D1_S ≫ m₁_amb) (rD1_over ≫ m1_over).w b) := by
    have hComp : vertexFiberMap pPD Q_1.hom (r_D1_S ≫ m₁_amb) (rD1_over ≫ m1_over).w b =
        vertexFiberMap pPD pP1 r_D1_S rD1_over.w b ≫
        vertexFiberMap pP1 Q_1.hom m₁_amb hm1_proj b := by
      apply pullback.hom_ext <;> simp [vertexFiberMap]
    have hIso1 : IsIso (KanHomotopyCategory.classOf (X := A_kan) (Y := P1_kan)
        (vertexFiberMap pPD pP1 r_D1_S rD1_over.w b)) :=
      (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
        (X := A_kan) (Y := P1_kan) _).2 hHI_rD1
    have hIso2 : IsIso (KanHomotopyCategory.classOf (X := P1_kan) (Y := B_kan)
        (vertexFiberMap pP1 Q_1.hom m₁_amb hm1_proj b)) :=
      (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
        (X := P1_kan) (Y := B_kan) _).2 hHI_m1
    rw [← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      (X := A_kan) (Y := B_kan), hComp, KanHomotopyCategory.classOf_comp (Y := P1_kan)]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hIso1 hIso2
  let fwdEdge : (Δ[1] : SSet.{u + 2}) ⟶ coherentIso.{u + 2} :=
    SSet.yonedaEquiv.symm coherentIso.hom.edge
  let Kb : pullback pPD b ⊗ (Δ[1] : SSet.{u + 2}) ⟶ pullback Q_1.hom b :=
    pullback.lift ((pullback.fst pPD b ⊗ₘ fwdEdge) ≫ K)
      (fst (pullback pPD b) (Δ[1] : SSet.{u + 2}) ≫ pullback.snd pPD b)
      (by
        rw [Category.assoc, hK_proj, ← Category.assoc, tensorHom_fst, Category.assoc,
          pullback.condition, Category.assoc])
  have hKb_0 : SSet.ι₀ ≫ Kb =
      vertexFiberMap pPD Q_1.hom m_D_over.left m_D_over.w b := by
    apply pullback.hom_ext
    · dsimp only [Kb, vertexFiberMap]
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      have hEdge0 : stdSimplex.δ (1 : Fin 2) ≫ fwdEdge = SSet.const coherentIso.x₀ := by
        dsimp only [fwdEdge]
        rw [coherentIso.hom.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
      have hNat : SSet.ι₀ ≫ (pullback.fst pPD b ⊗ₘ fwdEdge) =
          pullback.fst pPD b ≫ coherentEndpoint P_D coherentIso.x₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · dsimp only [coherentEndpoint]
          rw [Category.assoc, tensorHom_fst, ← Category.assoc, SSet.ι₀_fst, Category.id_comp,
            Category.assoc, lift_fst, Category.comp_id]
        · dsimp only [coherentEndpoint]
          rw [Category.assoc, tensorHom_snd, Category.assoc, lift_snd, SSet.comp_const,
            ← Category.assoc, SSet.ι₀_snd, SSet.const_comp]
          exact congrArg SSet.const (congrArg (fun f : (Δ[0] : SSet.{u + 2}) ⟶ coherentIso.{u + 2} ↦
            f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hEdge0)
      rw [← Category.assoc, hNat, Category.assoc]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hKb_1 : SSet.ι₁ ≫ Kb =
      vertexFiberMap pPD Q_1.hom (r_D1_S ≫ m₁_amb) (rD1_over ≫ m1_over).w b := by
    apply pullback.hom_ext
    · dsimp only [Kb, vertexFiberMap]
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      have hEdge1 : stdSimplex.δ (0 : Fin 2) ≫ fwdEdge = SSet.const coherentIso.x₁ := by
        dsimp only [fwdEdge]
        rw [coherentIso.hom.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
      have hNat : SSet.ι₁ ≫ (pullback.fst pPD b ⊗ₘ fwdEdge) =
          pullback.fst pPD b ≫ coherentEndpoint P_D coherentIso.x₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · dsimp only [coherentEndpoint]
          rw [Category.assoc, tensorHom_fst, ← Category.assoc, SSet.ι₁_fst, Category.id_comp,
            Category.assoc, lift_fst, Category.comp_id]
        · dsimp only [coherentEndpoint]
          rw [Category.assoc, tensorHom_snd, Category.assoc, lift_snd, SSet.comp_const,
            ← Category.assoc, SSet.ι₁_snd, SSet.const_comp]
          exact congrArg SSet.const (congrArg (fun f : (Δ[0] : SSet.{u + 2}) ⟶ coherentIso.{u + 2} ↦
            f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hEdge1)
      rw [← Category.assoc, hNat, Category.assoc, hK_1]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hClassEq : KanHomotopyCategory.classOf (X := A_kan) (Y := B_kan)
        (vertexFiberMap pPD Q_1.hom m_D_over.left m_D_over.w b) =
      KanHomotopyCategory.classOf (X := A_kan) (Y := B_kan)
        (vertexFiberMap pPD Q_1.hom (r_D1_S ≫ m₁_amb) (rD1_over ≫ m1_over).w b) := by
    rw [KanHomotopyCategory.classOf_eq_iff_homotopy]
    exact ⟨simplicialHomotopyOfCylinder Kb hKb_0 hKb_1⟩
  change HasSimplicialHomotopyInverse (vertexFiberMap pPD Q_1.hom m_D_over.left m_D_over.w b)
  rw [← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
    (X := A_kan) (Y := B_kan), hClassEq,
    KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A_kan) (Y := B_kan)]
  exact hHI_1


end DataExposingWrappers

end

end HigherToposTheory.EtaleSliceFullFaithfulness
