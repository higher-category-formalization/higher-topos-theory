module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep4c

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

section DataExposingWrappers

set_option maxHeartbeats 4000000 in
/-- Data-exposing variant of `partB_step1_transport` (`PartBStep1f`) that exposes `σ_U`, `H_D`, `K`,
`x_D0`, and the exact restriction equalities tying `σ_U(U)`, `x_D0`, `g₀`, and `w₀` to `f₀`. -/
private theorem partB_step1_transport_with_data {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U'))
    (f₀ : (componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)) _⦋0⦌)
    (hf₀_U : (pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
      ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι.app (op ⦋0⦌) f₀) =
      ULift.up.{u + 2, u + 1} U)
    (w₀ : (HigherToposTheory.rightMappingSpace
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U)))
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u}))) _⦋0⦌)
    (hw₀_fst : (pullback.fst (simplicialOvercategoryProjection
      (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
      (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U))))).app
      (op ⦋0⦌) w₀ =
      (partAres1_L hX U U' δ_U).app (op ⦋0⦌)
        ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
          ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι.app (op ⦋0⦌) f₀))) :
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let S := sliceBase X
    let χCat := sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι
    let p : S ⟶ (largeCatInfinity.{u}).op :=
      (SSet.opFunctorCompOpFunctorIso.app S).inv ≫ SSet.opFunctor.map χCat
    let pAmb : S ⟶ ambientOppositeCatInfinity.{u + 1} := p ≫ catInfinity.oppositeIso.{u + 1}.hom
    let hpL : IsCartesianFibration (L.map (targetEval X)) :=
      isCartesianFibration_ulift (isCartesianFibration_targetEval hX)
    let Z : MarkedSSetOver S := MarkedSSetOver.mk (MarkedSSet.natural _ hpL) (L.map (targetEval X))
    let hZ : MarkedSSet.markedAnodyne.rlp Z.hom := MarkedSSet.rlp_markedAnodyne_naturalHom hpL
    let hpZ : CartesianFibrationClassifiedBy Z p :=
      (classifiesAsCartesian_iff_cartesianFibrationClassifiedBy (isCartesianFibration_targetEval hX) p).1
        (classifiesCartesianFibration_sliceClassifier hX)
    let Q_0 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
    let Q_1 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z)
    let d₀ : Q_1 ⟶ Q_0 :=
      coefficientRestrictionMap (L.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
    let d₁ : Q_1 ⟶ Q_0 :=
      coefficientRestrictionMap (L.map (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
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
    let P_1_amb := pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcArrow.{u}))) pAmb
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
    let r_D1_S : P_D ⟶ P_1_amb :=
      pullback.lift (pullback.fst _ _ ≫ r_D1) (pullback.snd _ _)
        (by rw [Category.assoc, simplicialOvercategoryRestrict_projection, pullback.condition])
    let m₀_amb : P_0_amb ⟶ Q_0.left :=
      (classifierOverAmbIso p qcPoint.{u}).hom.left ≫ (classifierCoefficientMap p Z hZ hpZ qcPoint.{u}).left
    let m₁_amb : P_1_amb ⟶ Q_1.left :=
      (classifierOverAmbIso p qcArrow.{u}).hom.left ≫ (classifierCoefficientMap p Z hZ hpZ qcArrow.{u}).left
    ∃ (σ_U : S ⟶ S_U) (_hσ_U_sec : σ_U ≫ pullback.snd r_UX (sliceOverXOp hX) = 𝟙 S),
      let u'_op : S ⟶ P_0_amb := σ_U ≫ u_SU
      let s : S ⟶ Q_0.left := u'_op ≫ m₀_amb
      ∃ (hs : s ≫ Q_0.hom = 𝟙 S),
        let G_raw := pullback s d₀.left
        let P_G : G_raw _⦋0⦌ → Prop := fun y ↦
          let v : S _⦋0⦌ := (pullback.fst s d₀.left).app (op ⦋0⦌) y
          let q₀ : (pullback (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
              (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌ :=
            SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm y ≫ pullback.snd s d₀.left ≫ d₁.left) (𝟙 _)
              (by
                rw [Category.assoc, Category.assoc]
                have hW1 : d₁.left ≫ MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z = Q_1.hom := Over.w d₁
                have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
                rw [hW1, ← hW0, ← Category.assoc (pullback.snd s d₀.left), ← pullback.condition,
                  Category.assoc, hs, Category.comp_id, Category.id_comp, SSet.yonedaEquiv_symm_comp,
                  SSet.yonedaEquiv_symm_zero]))
          IsFinal (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
            (vertexOfQ0Fiber Z hZ v q₀)
        let G : SSet.{u + 2} := componentSubcomplex G_raw P_G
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
            (_hK_proj : K ≫ Q_1.hom =
              fst P_D coherentIso.{u + 2} ≫ pullback.snd (simplicialOvercategoryProjection q_D) pAmb),
            K ≫ d₀.left = H_S ≫ m₀_amb ∧
            coherentEndpoint P_D coherentIso.x₁ ≫ K = r_D1_S ≫ m₁_amb ∧
            rightFibrations ((componentSubcomplex G_raw P_G).ι ≫ pullback.fst s d₀.left) ∧
            ∃ (x_D0 : P_D _⦋0⦌) (g₀ : G _⦋0⦌),
              (pullback.snd (simplicialOvercategoryProjection q_D) pAmb).app (op ⦋0⦌) x_D0 = ULift.up U ∧
              (pullback.fst (simplicialOvercategoryProjection q_D) pAmb).app (op ⦋0⦌) x_D0 =
                (simplicialOvercategoryRestrict lPosetInclD (partAQL_comp_lPosetInclD hX U U' δ_U)).app (op ⦋0⦌)
                  ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
                    ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι.app (op ⦋0⦌) f₀)) ∧
              (pullback.fst r_UX (sliceOverXOp hX)).app (op ⦋0⦌) (σ_U.app (op ⦋0⦌) (ULift.up U)) =
                (simplicialOvercategoryRestrict lPosetInclU (partAQL_comp_lPosetInclU hX U U' δ_U)).app (op ⦋0⦌)
                  ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
                    ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι.app (op ⦋0⦌) f₀)) ∧
              (pullback.fst s d₀.left).app (op ⦋0⦌) ((componentSubcomplex G_raw P_G).ι.app (op ⦋0⦌) g₀) =
                ULift.up U ∧
              (pullback.snd s d₀.left).app (op ⦋0⦌) ((componentSubcomplex G_raw P_G).ι.app (op ⦋0⦌) g₀) =
                (coherentEndpoint P_D coherentIso.x₀ ≫ K).app (op ⦋0⦌) x_D0 ∧
              r_D1_S.app (op ⦋0⦌) x_D0 =
                SSet.yonedaEquiv (pullback.lift
                  (SSet.yonedaEquiv.symm w₀ ≫ pullback.fst _ _) (SSet.const (ULift.up U))
                  (by rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.const_comp, pAmb_app_ulift hX U]; rfl)) ∧
              (IsFinal G g₀ →
                IsFinal (componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)) f₀) := by
  intro L S χCat p pAmb hpL Z hZ hpZ Q_0 Q_1 d₀ d₁ δ₀ q_U q_D r_UX r_U0 r_D0 r_D1 S_U
    P_0_amb P_1_amb P_D u_SU r_D1_S m₀_amb m₁_amb
  have := hX.quasicategory_ambient
  have : S.Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_standardPoint
  have hpAmb_eq : sliceOverXOp hX ≫ simplicialOvercategoryProjection _ = pAmb :=
    sliceOverXOp_projection hX
  let r_D0_S : P_D ⟶ P_0_amb :=
    pullback.lift (pullback.fst _ _ ≫ r_D0) (pullback.snd _ _)
      (by rw [Category.assoc, simplicialOvercategoryRestrict_projection, pullback.condition])
  have hEL := exists_partB_lPosetIso_with_restr hX U U' δ_U
  dsimp only at hEL
  rcases hEL with ⟨eL, heL_U, heL_D, heL_res1, heL_inclU, heL_inclD⟩
  have hrUX_triv : trivialKanFibrations r_UX :=
    Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      (stdSimplex.δ (1 : Fin 2))
      ((isLeftAnodyne_iff_leftAnodyneExtensions _).1 isLeftAnodyne_stdSimplex_δ_one) _
  have hSU_triv : trivialKanFibrations (pullback.snd r_UX (sliceOverXOp hX)) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hrUX_triv ⊢
    exact (monomorphisms SSet.{u + 2}).rlp.of_isPullback
      (IsPullback.of_hasPullback r_UX (sliceOverXOp hX)) hrUX_triv
  let f₀_raw : (partAE_L_raw hX U U' δ_U) _⦋0⦌ :=
    (componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι.app (op ⦋0⦌) f₀
  let s_U0 : S_U _⦋0⦌ := (eL.hom ≫ pullback.fst u_SU r_D0_S).app (op ⦋0⦌) f₀_raw
  have hs_U0_proj : (pullback.snd r_UX (sliceOverXOp hX)).app (op ⦋0⦌) s_U0 = ULift.up U :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app heL_U (op ⦋0⦌)) f₀_raw).trans hf₀_U
  have hMonoPt : Mono (SSet.const (ULift.up U) : (Δ[0] : SSet.{u + 2}) ⟶ S) :=
    ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hSqSec : CommSq (SSet.const s_U0 : (Δ[0] : SSet.{u + 2}) ⟶ S_U)
      (SSet.const (ULift.up U)) (pullback.snd r_UX (sliceOverXOp hX)) (𝟙 S) :=
    ⟨by rw [SSet.const_comp, Category.comp_id, hs_U0_proj]⟩
  have hSU_rlp : (monomorphisms SSet.{u + 2}).rlp (pullback.snd r_UX (sliceOverXOp hX)) := by
    rwa [← trivialKanFibrations_eq_rlp_monomorphisms]
  obtain ⟨lSec⟩ := ((hSU_rlp _ hMonoPt).sq_hasLift hSqSec).exists_lift
  let σ_U : S ⟶ S_U := lSec.l
  have hσ_U_sec : σ_U ≫ pullback.snd r_UX (sliceOverXOp hX) = 𝟙 S := lSec.fac_right
  have hσ_U_atU : σ_U.app (op ⦋0⦌) (ULift.up U) = s_U0 := by
    have h1 := congrArg SSet.yonedaEquiv lSec.fac_left
    rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h1
    exact h1
  have hm0_proj : m₀_amb ≫ Q_0.hom = pullback.snd _ pAmb :=
    Over.w ((classifierOverAmbIso p qcPoint.{u}).hom ≫ classifierCoefficientMap p Z hZ hpZ qcPoint.{u})
  let u'_op : S ⟶ P_0_amb := σ_U ≫ u_SU
  have hu'_sec : u'_op ≫ pullback.snd _ pAmb = 𝟙 S := by
    dsimp only [u'_op, u_SU]; rw [Category.assoc, pullback.lift_snd, hσ_U_sec]
  let s : S ⟶ Q_0.left := u'_op ≫ m₀_amb
  have hs : s ≫ Q_0.hom = 𝟙 S := by
    dsimp only [s]; rw [Category.assoc, hm0_proj, hu'_sec]
  let G_raw := pullback s d₀.left
  let P'_U := pullback u'_op r_D0_S
  have hmD := exists_mD_over_base_with_HD p Z hZ hpZ
  dsimp only at hmD
  rcases hmD with ⟨H_D, hHD_proj, hHD_0, hHD_1, K, hK_proj, hK_d0, hK_0, hK_1, hMD_pw⟩
  let m_D : P_D ⟶ Q_1.left := coherentEndpoint P_D coherentIso.x₀ ≫ K
  have hmD_proj : m_D ≫ Q_1.hom = pullback.snd (simplicialOvercategoryProjection q_D) pAmb := by
    dsimp only [m_D, coherentEndpoint]
    rw [Category.assoc, hK_proj, ← Category.assoc, lift_fst, Category.id_comp]
  let ι_map : P'_U ⟶ pullback u_SU r_D0_S :=
    pullback.map u'_op r_D0_S u_SU r_D0_S σ_U (𝟙 P_D) (𝟙 P_0_amb)
      (by simp [u'_op]) (by simp)
  let ι_σ : P'_U ⟶ partAE_L_raw hX U U' δ_U := ι_map ≫ eL.inv
  have hισ_proj : ι_σ ≫ pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX) =
      pullback.fst u'_op r_D0_S := by
    have heL_inv_U : eL.inv ≫ pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX) =
        pullback.fst u_SU r_D0_S ≫ pullback.snd r_UX (sliceOverXOp hX) := by
      rw [Iso.inv_comp_eq]; exact heL_U.symm
    have hMapFst : ι_map ≫ pullback.fst u_SU r_D0_S = pullback.fst u'_op r_D0_S ≫ σ_U :=
      pullback.lift_fst _ _ _
    calc (ι_map ≫ eL.inv) ≫ pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)
      _ = ι_map ≫ eL.inv ≫ pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX) := Category.assoc _ _ _
      _ = (ι_map ≫ pullback.fst u_SU r_D0_S) ≫ pullback.snd r_UX (sliceOverXOp hX) :=
          (congrArg (ι_map ≫ ·) heL_inv_U).trans (Category.assoc _ _ _).symm
      _ = pullback.fst u'_op r_D0_S ≫ σ_U ≫ pullback.snd r_UX (sliceOverXOp hX) :=
          (congrArg (· ≫ _) hMapFst).trans (Category.assoc _ _ _)
      _ = pullback.fst u'_op r_D0_S :=
          (congrArg (pullback.fst u'_op r_D0_S ≫ ·) hσ_U_sec).trans (Category.comp_id _)
  let Φ_raw : P'_U ⟶ G_raw :=
    pullback.map u'_op r_D0_S s d₀.left (𝟙 S) m_D m₀_amb
      (by simp [s]) hK_0.symm
  have hΦraw_proj : Φ_raw ≫ pullback.fst s d₀.left = pullback.fst u'_op r_D0_S := by
    dsimp only [Φ_raw]; rw [pullback.lift_fst, Category.comp_id]
  have hRF_id : rightFibrations (𝟙 S) := rightFibrations.of_isIso (𝟙 S)
  have : Mono (SSet.const (nerveEquiv.symm (lPosetOrderU.{u + 2} ⟨0⟩)) :
      (Δ[0] : SSet.{u + 2}) ⟶ nerve LPoset.{u + 2}) :=
    ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hRF_L_raw : rightFibrations (pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)) :=
    rightFibrations.of_isPullback
      (IsPullback.of_hasPullback (partAresX_L hX U U' δ_U) (sliceOverXOp hX))
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryRestrict _ (partA_hLX hX U U' δ_U)))
  have hRF_rD0 : rightFibrations r_D0 :=
    (isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2))
        (edgePosetDiagram_δ_zero δ₀))
  have hRF_rD0_S : rightFibrations r_D0_S :=
    rightFibrations_pullbackLift r_D0
      (simplicialOvercategoryRestrict_projection (stdSimplex.δ (0 : Fin 2)) (edgePosetDiagram_δ_zero δ₀))
      pAmb hRF_rD0
  have hRF_P'_U : rightFibrations (pullback.fst u'_op r_D0_S) :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback u'_op r_D0_S).flip hRF_rD0_S
  have : Mono (L.map δ₀) := by
    have : Mono δ₀ := ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    infer_instance
  have hRF_d0 : rightFibrations d₀.left := rightFibrations_coefficientRestrictionMap_of_mono (L.map δ₀) Z hZ
  have hRF_G_raw : rightFibrations (pullback.fst s d₀.left) :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback s d₀.left).flip hRF_d0
  have hRF_PD : rightFibrations (pullback.snd (simplicialOvercategoryProjection q_D) pAmb) :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection q_D))
  have hRF_P0 : rightFibrations (pullback.snd (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) pAmb) :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  have hRF_Q0 : rightFibrations Q_0.hom := MarkedSSet.rightFibrations_coefficientProjection _ Z hZ
  have hRF_Q1 : rightFibrations Q_1.hom := MarkedSSet.rightFibrations_coefficientProjection _ Z hZ
  have hRF_SU : rightFibrations (pullback.snd r_UX (sliceOverXOp hX)) :=
    (isRightFibration_iff_rightFibrations _).1 (fun n i _ ↦ hSU_rlp _ (inferInstance : Mono (horn (n + 1) i).ι))
  have hPW_id (A : SSet.{u + 2}) (pA : A ⟶ S) :
      RightFibrationPointwiseEquivalence (Over.homMk (𝟙 A) (Category.id_comp pA) : Over.mk pA ⟶ Over.mk pA) := by
    intro b
    have hEq : vertexFiberMap pA pA (𝟙 A) (Category.id_comp pA) b = 𝟙 _ := by
      apply pullback.hom_ext <;> simp [vertexFiberMap]
    change HasSimplicialHomotopyInverse (vertexFiberMap pA pA (𝟙 A) (Category.id_comp pA) b)
    rw [hEq]; exact hasSimplicialHomotopyInverse_of_isIso _
  have hPW_σU : RightFibrationPointwiseEquivalence
      (Over.homMk σ_U hσ_U_sec : Over.mk (𝟙 S) ⟶ Over.mk (pullback.snd r_UX (sliceOverXOp hX))) := by
    intro b
    have hTrivV : trivialKanFibrations (pullback.snd (pullback.snd r_UX (sliceOverXOp hX)) b) := by
      rw [trivialKanFibrations_eq_rlp_monomorphisms]
      exact (monomorphisms SSet.{u + 2}).rlp.of_isPullback (IsPullback.of_hasPullback _ _) hSU_rlp
    let rIso : (Δ[0] : SSet.{u + 2}) ≅ pullback (𝟙 S) b := (IsPullback.of_id_snd (f := b)).isoPullback
    have : (pullback (𝟙 S) b).KanComplex := kanComplex_of_iso rIso.inv
    have : (pullback (pullback.snd r_UX (sliceOverXOp hX)) b).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ hRF_SU b
    have hRetr : vertexFiberMap (𝟙 S) (pullback.snd r_UX (sliceOverXOp hX)) σ_U hσ_U_sec b ≫
        pullback.snd _ b ≫ rIso.hom = 𝟙 _ := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc]
        have hRFst : rIso.hom ≫ pullback.fst (𝟙 S) b = b := IsPullback.isoPullback_hom_fst _
        rw [hRFst]
        have hSnd : vertexFiberMap (𝟙 S) (pullback.snd r_UX (sliceOverXOp hX)) σ_U hσ_U_sec b ≫
            pullback.snd _ b = pullback.snd (𝟙 S) b := pullback.lift_snd _ _ _
        rw [← Category.assoc, hSnd]
        exact (pullback.condition (f := 𝟙 S) (g := b)).symm.trans ((Category.comp_id _).trans (Category.id_comp _).symm)
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    let fSec := vertexFiberMap (𝟙 S) (pullback.snd r_UX (sliceOverXOp hX)) σ_U hσ_U_sec b
    let gRetr := pullback.snd (pullback.snd r_UX (sliceOverXOp hX)) b ≫ rIso.hom
    have hTrivG : (monomorphisms SSet.{u + 2}).rlp gRetr := by
      rw [← trivialKanFibrations_eq_rlp_monomorphisms]
      exact trivialKanFibrations.comp_mem _ _ hTrivV (trivialKanFibrations.of_isIso rIso.hom)
    have hInvG : HasSimplicialHomotopyInverse gRetr :=
      LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms gRetr hTrivG
    have hCatG : categoricalEquivalences gRetr :=
      (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan gRetr).2 hInvG
    have hCatF : categoricalEquivalences fSec :=
      categoricalEquivalences.of_postcomp fSec gRetr hCatG
        (by rw [hRetr]; exact categoricalEquivalences.id_mem _)
    change HasSimplicialHomotopyInverse fSec
    exact (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan fSec).1 hCatF
  have hPW_m0 : RightFibrationPointwiseEquivalence
      (Over.homMk m₀_amb hm0_proj : Over.mk (pullback.snd _ pAmb) ⟶ Q_0) := by
    intro b
    have h1 := rightFibrationPointwiseEquivalence_classifierCoefficientMap p Z hZ hpZ qcPoint.{u} b
    let eB : pullback (pullback.snd (simplicialOvercategoryProjection
          (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) pAmb) b ≅
        pullback (classifierCoefficientOver p qcPoint.{u}).hom b :=
      (Over.forget _).mapIso ((Over.pullback b).mapIso (classifierOverAmbIso p qcPoint.{u}))
    have : (pullback (pullback.snd (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) pAmb) b).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ hRF_P0 b
    have : (pullback (classifierCoefficientOver p qcPoint.{u}).hom b).KanComplex :=
      kanComplex_of_iso eB.inv
    have : (pullback Q_0.hom b).KanComplex := kanComplex_pullback_of_rightFibrations _ hRF_Q0 b
    let pP0 := pullback.snd (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) pAmb
    have hComp : vertexFiberMap pP0 Q_0.hom m₀_amb hm0_proj b =
        eB.hom ≫ vertexFiberMap (classifierCoefficientOver p qcPoint.{u}).hom Q_0.hom
          (classifierCoefficientMap p Z hZ hpZ qcPoint.{u}).left
          (Over.w (classifierCoefficientMap p Z hZ hpZ qcPoint.{u})) b := by
      apply pullback.hom_ext
      · have hL : vertexFiberMap pP0 Q_0.hom m₀_amb hm0_proj b ≫ pullback.fst Q_0.hom b =
            pullback.fst pP0 b ≫ m₀_amb := pullback.lift_fst _ _ _
        have hF : vertexFiberMap (classifierCoefficientOver p qcPoint.{u}).hom Q_0.hom
              (classifierCoefficientMap p Z hZ hpZ qcPoint.{u}).left
              (Over.w (classifierCoefficientMap p Z hZ hpZ qcPoint.{u})) b ≫
            pullback.fst Q_0.hom b =
            pullback.fst (classifierCoefficientOver p qcPoint.{u}).hom b ≫
              (classifierCoefficientMap p Z hZ hpZ qcPoint.{u}).left :=
          pullback.lift_fst _ _ _
        have hE : eB.hom ≫ pullback.fst (classifierCoefficientOver p qcPoint.{u}).hom b =
            pullback.fst pP0 b ≫ (classifierOverAmbIso p qcPoint.{u}).hom.left := pullback.lift_fst _ _ _
        dsimp only [m₀_amb]
        rw [hL, Category.assoc, hF, ← Category.assoc eB.hom, hE, Category.assoc]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    change HasSimplicialHomotopyInverse (vertexFiberMap pP0 Q_0.hom m₀_amb hm0_proj b)
    rw [hComp]
    exact hasSimplicialHomotopyInverse_comp (hasSimplicialHomotopyInverse_of_isIso eB.hom) h1
  have hPW_ιmap := rightFibrationPointwiseEquivalence_pullbackCospan
    hRF_id hRF_PD hRF_P0 hRF_SU hRF_PD hRF_P0
    u'_op r_D0_S hu'_sec (pullback.lift_snd _ _ _) hRF_rD0_S
    u_SU r_D0_S (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) hRF_rD0_S
    σ_U (𝟙 P_D) (𝟙 P_0_amb) hσ_U_sec (Category.id_comp _) (Category.id_comp _)
    (Category.comp_id _).symm ((Category.id_comp _).trans (Category.comp_id _).symm)
    hPW_σU (hPW_id _ _) (hPW_id _ _)
  have hισ_pw : RightFibrationPointwiseEquivalence
      (Over.homMk ι_σ hισ_proj : Over.mk (pullback.fst u'_op r_D0_S) ⟶
        Over.mk (pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX))) := by
    intro b
    have hRF_pull : rightFibrations (pullback.fst u_SU r_D0_S ≫ pullback.snd r_UX (sliceOverXOp hX)) :=
      rightFibrations.comp_mem _ _
        (rightFibrations.of_isPullback (IsPullback.of_hasPullback u_SU r_D0_S).flip hRF_rD0_S) hRF_SU
    have : (pullback (pullback.fst u'_op r_D0_S) b).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ hRF_P'_U b
    have : (pullback (pullback.fst u_SU r_D0_S ≫ pullback.snd r_UX (sliceOverXOp hX)) b).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ hRF_pull b
    have : (pullback (pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)) b).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ hRF_L_raw b
    have heL_inv_w : eL.inv ≫ pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX) =
        pullback.fst u_SU r_D0_S ≫ pullback.snd r_UX (sliceOverXOp hX) := by
      rw [Iso.inv_comp_eq]; exact heL_U.symm
    let pP' := pullback.fst u'_op r_D0_S
    let pPull := pullback.fst u_SU r_D0_S ≫ pullback.snd r_UX (sliceOverXOp hX)
    let pL := pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)
    let eOver : Over.mk pPull ≅ Over.mk pL := Over.isoMk eL.symm heL_inv_w
    let eB := (Over.forget _).mapIso ((Over.pullback b).mapIso eOver)
    let eCong := pullback.congrHom (Category.comp_id pP').symm (rfl : b = b)
    have hMapW : ι_map ≫ pPull = pP' ≫ 𝟙 S := by
      dsimp only [ι_map, pPull, pP']; rw [← Category.assoc, pullback.lift_fst, Category.assoc, hσ_U_sec]
    have hComp : vertexFiberMap pP' pL ι_σ hισ_proj b =
        eCong.hom ≫ vertexFiberMap (pP' ≫ 𝟙 S) pPull ι_map hMapW b ≫ eB.hom := by
      apply pullback.hom_ext
      · have h1 : eB.hom ≫ pullback.fst pL b = pullback.fst pPull b ≫ eL.inv := pullback.lift_fst _ _ _
        have h2 : vertexFiberMap (pP' ≫ 𝟙 S) pPull ι_map hMapW b ≫ pullback.fst pPull b =
            pullback.fst (pP' ≫ 𝟙 S) b ≫ ι_map := pullback.lift_fst _ _ _
        have h3 : eCong.hom ≫ pullback.fst (pP' ≫ 𝟙 S) b = pullback.fst pP' b := by
          dsimp only [eCong, pullback.congrHom]; exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
        have hL : vertexFiberMap pP' pL ι_σ hισ_proj b ≫ pullback.fst pL b = pullback.fst pP' b ≫ ι_σ :=
          pullback.lift_fst _ _ _
        exact hL.trans (by
          calc pullback.fst pP' b ≫ ι_σ
            _ = (pullback.fst pP' b ≫ ι_map) ≫ eL.inv := (Category.assoc _ _ _).symm
            _ = ((eCong.hom ≫ pullback.fst (pP' ≫ 𝟙 S) b) ≫ ι_map) ≫ eL.inv :=
                congrArg (fun k ↦ (k ≫ ι_map) ≫ eL.inv) h3.symm
            _ = (eCong.hom ≫ (pullback.fst (pP' ≫ 𝟙 S) b ≫ ι_map)) ≫ eL.inv :=
                congrArg (· ≫ eL.inv) (Category.assoc _ _ _)
            _ = (eCong.hom ≫ (vertexFiberMap (pP' ≫ 𝟙 S) pPull ι_map hMapW b ≫ pullback.fst pPull b)) ≫ eL.inv :=
                congrArg (fun k ↦ (eCong.hom ≫ k) ≫ eL.inv) h2.symm
            _ = eCong.hom ≫ vertexFiberMap (pP' ≫ 𝟙 S) pPull ι_map hMapW b ≫ (pullback.fst pPull b ≫ eL.inv) := by
                simp only [Category.assoc]
            _ = eCong.hom ≫ vertexFiberMap (pP' ≫ 𝟙 S) pPull ι_map hMapW b ≫ (eB.hom ≫ pullback.fst pL b) :=
                congrArg (fun k ↦ eCong.hom ≫ vertexFiberMap (pP' ≫ 𝟙 S) pPull ι_map hMapW b ≫ k) h1.symm
            _ = (eCong.hom ≫ vertexFiberMap (pP' ≫ 𝟙 S) pPull ι_map hMapW b ≫ eB.hom) ≫ pullback.fst pL b := by
                simp only [Category.assoc])
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have : (pullback (pP' ≫ 𝟙 S) b).KanComplex := kanComplex_of_iso eCong.inv
    have hTrans : ∀ {f g : pullback pP' b ⟶ pullback pL b}, f = g →
        HasSimplicialHomotopyInverse g → HasSimplicialHomotopyInverse f := by
      rintro _ _ rfl h; exact h
    change HasSimplicialHomotopyInverse (vertexFiberMap pP' pL ι_σ hισ_proj b)
    exact hTrans hComp (hasSimplicialHomotopyInverse_comp (hasSimplicialHomotopyInverse_of_isIso eCong.hom)
      (hasSimplicialHomotopyInverse_comp (hPW_ιmap b) (hasSimplicialHomotopyInverse_of_isIso eB.hom)))
  have hPW_Φcosp := rightFibrationPointwiseEquivalence_pullbackCospan
    hRF_id hRF_PD hRF_P0 hRF_id hRF_Q1 hRF_Q0
    u'_op r_D0_S hu'_sec (pullback.lift_snd _ _ _) hRF_rD0_S
    s d₀.left hs (Over.w d₀) hRF_d0
    (𝟙 S) m_D m₀_amb (Category.id_comp _) hmD_proj hm0_proj
    (by simp [s]) hK_0 (hPW_id _ _) hMD_pw hPW_m0
  have hΦraw_pw : RightFibrationPointwiseEquivalence
      (Over.homMk Φ_raw hΦraw_proj : Over.mk (pullback.fst u'_op r_D0_S) ⟶
        Over.mk (pullback.fst s d₀.left)) := by
    intro b
    let pP' := pullback.fst u'_op r_D0_S
    let pG := pullback.fst s d₀.left
    let e1 := pullback.congrHom (Category.comp_id pP').symm (rfl : b = b)
    let e2 := pullback.congrHom (Category.comp_id pG).symm (rfl : b = b)
    have hΦW : Φ_raw ≫ (pG ≫ 𝟙 S) = pP' ≫ 𝟙 S := by
      rw [Category.comp_id, Category.comp_id]; exact hΦraw_proj
    have hComp : vertexFiberMap pP' pG Φ_raw hΦraw_proj b =
        e1.hom ≫ vertexFiberMap (pP' ≫ 𝟙 S) (pG ≫ 𝟙 S) Φ_raw hΦW b ≫ e2.inv := by
      apply pullback.hom_ext
      · have h1 : e2.inv ≫ pullback.fst pG b = pullback.fst (pG ≫ 𝟙 S) b := by
          dsimp only [e2, pullback.congrHom]; simp
        have h2 : vertexFiberMap (pP' ≫ 𝟙 S) (pG ≫ 𝟙 S) Φ_raw hΦW b ≫ pullback.fst (pG ≫ 𝟙 S) b =
            pullback.fst (pP' ≫ 𝟙 S) b ≫ Φ_raw := pullback.lift_fst _ _ _
        have h3 : e1.hom ≫ pullback.fst (pP' ≫ 𝟙 S) b = pullback.fst pP' b := by
          dsimp only [e1, pullback.congrHom]; simp
        have hL : vertexFiberMap pP' pG Φ_raw hΦraw_proj b ≫ pullback.fst pG b =
            pullback.fst pP' b ≫ Φ_raw := pullback.lift_fst _ _ _
        exact hL.trans (by
          calc pullback.fst pP' b ≫ Φ_raw
            _ = (e1.hom ≫ pullback.fst (pP' ≫ 𝟙 S) b) ≫ Φ_raw := congrArg (· ≫ Φ_raw) h3.symm
            _ = e1.hom ≫ (pullback.fst (pP' ≫ 𝟙 S) b ≫ Φ_raw) := Category.assoc _ _ _
            _ = e1.hom ≫ (vertexFiberMap (pP' ≫ 𝟙 S) (pG ≫ 𝟙 S) Φ_raw hΦW b ≫ pullback.fst (pG ≫ 𝟙 S) b) :=
                congrArg (e1.hom ≫ ·) h2.symm
            _ = e1.hom ≫ vertexFiberMap (pP' ≫ 𝟙 S) (pG ≫ 𝟙 S) Φ_raw hΦW b ≫ (e2.inv ≫ pullback.fst pG b) :=
                congrArg (fun k ↦ e1.hom ≫ vertexFiberMap (pP' ≫ 𝟙 S) (pG ≫ 𝟙 S) Φ_raw hΦW b ≫ k) h1.symm
            _ = (e1.hom ≫ vertexFiberMap (pP' ≫ 𝟙 S) (pG ≫ 𝟙 S) Φ_raw hΦW b ≫ e2.inv) ≫ pullback.fst pG b := by
                simp only [Category.assoc])
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have : (pullback pP' b).KanComplex := kanComplex_pullback_of_rightFibrations _ hRF_P'_U b
    have : (pullback pG b).KanComplex := kanComplex_pullback_of_rightFibrations _ hRF_G_raw b
    have : (pullback (pP' ≫ 𝟙 S) b).KanComplex := kanComplex_of_iso e1.inv
    have : (pullback (pG ≫ 𝟙 S) b).KanComplex := kanComplex_of_iso e2.inv
    have hTrans : ∀ {f g : pullback pP' b ⟶ pullback pG b}, f = g →
        HasSimplicialHomotopyInverse g → HasSimplicialHomotopyInverse f := by
      rintro _ _ rfl h; exact h
    change HasSimplicialHomotopyInverse (vertexFiberMap pP' pG Φ_raw hΦraw_proj b)
    exact hTrans hComp (hasSimplicialHomotopyInverse_comp (hasSimplicialHomotopyInverse_of_isIso e1.hom)
      (hasSimplicialHomotopyInverse_comp (hPW_Φcosp b) (hasSimplicialHomotopyInverse_of_isIso e2.inv)))
  let P_G : G_raw _⦋0⦌ → Prop := fun y ↦
    let v : S _⦋0⦌ := (pullback.fst s d₀.left).app (op ⦋0⦌) y
    let q₀ : (pullback (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
        (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm y ≫ pullback.snd s d₀.left ≫ d₁.left) (𝟙 _)
        (by
          rw [Category.assoc, Category.assoc]
          have hW1 : d₁.left ≫ MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z = Q_1.hom := Over.w d₁
          have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
          rw [hW1, ← hW0, ← Category.assoc (pullback.snd s d₀.left), ← pullback.condition,
            Category.assoc, hs, Category.comp_id, Category.id_comp, SSet.yonedaEquiv_symm_comp,
            SSet.yonedaEquiv_symm_zero]))
    IsFinal (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
      (vertexOfQ0Fiber Z hZ v q₀)
  have hK_edge : ∀ (x_D : P_D _⦋0⦌),
      let v : S _⦋0⦌ := (pullback.snd (simplicialOvercategoryProjection q_D) pAmb).app (op ⦋0⦌) x_D
      let q_left : (pullback Q_1.hom (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌ :=
        SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm x_D ≫ m_D) (𝟙 _)
          (by rw [Category.assoc, hmD_proj, Category.id_comp, SSet.yonedaEquiv_symm_comp,
            SSet.yonedaEquiv_symm_zero]))
      let q_right : (pullback Q_1.hom (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌ :=
        SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm x_D ≫ r_D1_S ≫ m₁_amb) (𝟙 _)
          (by
            have hw : m₁_amb ≫ Q_1.hom = pullback.snd _ pAmb :=
              Over.w ((classifierOverAmbIso p qcArrow.{u}).hom ≫ classifierCoefficientMap p Z hZ hpZ qcArrow.{u})
            rw [Category.assoc, Category.assoc, hw]
            have hS : r_D1_S ≫ pullback.snd _ pAmb = pullback.snd _ pAmb := pullback.lift_snd _ _ _
            rw [hS, Category.id_comp, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]))
      Nonempty (Edge q_left q_right) := by
    intro x_D v q_left q_right
    let fwd : (Δ[1] : SSet.{u + 2}) ⟶ coherentIso.{u + 2} := SSet.yonedaEquiv.symm coherentIso.hom.edge
    let eQ : (Δ[1] : SSet.{u + 2}) ⟶ pullback Q_1.hom (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) :=
      pullback.lift (lift (SSet.const x_D) fwd ≫ K) (stdSimplex.isTerminalObj₀.from _)
        (by rw [Category.assoc, hK_proj, ← Category.assoc, lift_fst, SSet.const_comp, SSet.comp_const])
    have he0 : stdSimplex.δ (1 : Fin 2) ≫ eQ = SSet.yonedaEquiv.symm q_left := by
      apply pullback.hom_ext
      · dsimp only [eQ, q_left]
        rw [Category.assoc, pullback.lift_fst, Equiv.symm_apply_apply, pullback.lift_fst, ← Category.assoc]
        have hEnd0 : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const x_D) fwd =
            SSet.yonedaEquiv.symm x_D ≫ coherentEndpoint P_D coherentIso.x₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [coherentEndpoint, SSet.comp_const, SSet.yonedaEquiv_symm_zero]
          · dsimp only [coherentEndpoint, fwd]
            rw [Category.assoc, lift_snd, Category.assoc, lift_snd, SSet.comp_const,
              coherentIso.hom.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
        rw [hEnd0, Category.assoc]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have he1 : stdSimplex.δ (0 : Fin 2) ≫ eQ = SSet.yonedaEquiv.symm q_right := by
      apply pullback.hom_ext
      · dsimp only [eQ, q_right]
        rw [Category.assoc, pullback.lift_fst, Equiv.symm_apply_apply, pullback.lift_fst, ← Category.assoc]
        have hEnd1 : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const x_D) fwd =
            SSet.yonedaEquiv.symm x_D ≫ coherentEndpoint P_D coherentIso.x₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [coherentEndpoint, SSet.comp_const, SSet.yonedaEquiv_symm_zero]
          · dsimp only [coherentEndpoint, fwd]
            rw [Category.assoc, lift_snd, Category.assoc, lift_snd, SSet.comp_const,
              coherentIso.hom.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
        rw [hEnd1, Category.assoc, hK_1]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    exact ⟨⟨SSet.yonedaEquiv eQ,
      (delta_yonedaEquiv_local 1 eQ).trans ((congrArg SSet.yonedaEquiv he0).trans (Equiv.apply_symm_apply _ _)),
      (delta_yonedaEquiv_local 0 eQ).trans ((congrArg SSet.yonedaEquiv he1).trans (Equiv.apply_symm_apply _ _))⟩⟩
  have hPred_iff : ∀ x : P'_U _⦋0⦌,
      partAP_EL hX U U' δ_U (ι_σ.app (op ⦋0⦌) x) ↔ P_G (Φ_raw.app (op ⦋0⦌) x) := by
    intro x
    let v : S _⦋0⦌ := (pullback.fst u'_op r_D0_S).app (op ⦋0⦌) x
    let V : X _⦋0⦌ := v.down
    let x_D : P_D _⦋0⦌ := (pullback.snd u'_op r_D0_S).app (op ⦋0⦌) x
    have hv_D : (pullback.snd (simplicialOvercategoryProjection q_D) pAmb).app (op ⦋0⦌) x_D = v := by
      let p0 := simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))
      have hc : (pullback.fst u'_op r_D0_S ≫ u'_op) ≫ pullback.snd p0 pAmb =
          (pullback.snd u'_op r_D0_S ≫ r_D0_S) ≫ pullback.snd p0 pAmb :=
        congrArg (· ≫ pullback.snd p0 pAmb) (pullback.condition (f := u'_op) (g := r_D0_S))
      have hL : (pullback.fst u'_op r_D0_S ≫ u'_op) ≫ pullback.snd p0 pAmb = pullback.fst u'_op r_D0_S :=
        (Category.assoc _ _ _).trans ((congrArg (pullback.fst u'_op r_D0_S ≫ ·) hu'_sec).trans (Category.comp_id _))
      have hR : (pullback.snd u'_op r_D0_S ≫ r_D0_S) ≫ pullback.snd p0 pAmb =
          pullback.snd u'_op r_D0_S ≫ pullback.snd (simplicialOvercategoryProjection q_D) pAmb :=
        (Category.assoc _ _ _).trans (congrArg (pullback.snd u'_op r_D0_S ≫ ·) (pullback.lift_snd _ _ _))
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hR.symm.trans (hc.symm.trans hL)) (op ⦋0⦌)) x
    have hP_projV : pAmb.app (op ⦋0⦌) v =
        coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX V)) :=
      pAmb_app_ulift hX V
    have hEvalV : evaluatedLabel p v = op (partAC hX V) := by
      have hT := coherentTranspose_vertex (ambientClassifierLabel p) v
      have hBase : (coherentRealizationAdjunction.homEquiv S _) (ambientClassifierLabel p) = pAmb :=
        Equiv.apply_symm_apply _ _
      rw [hBase] at hT
      exact (coherentNerveVertexEquiv _).symm.injective (hT.symm.trans hP_projV)
    let y1 := r_D1.app (op ⦋0⦌) ((pullback.fst (simplicialOvercategoryProjection q_D) pAmb).app (op ⦋0⦌) x_D)
    have hy1_proj : (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject qcArrow.{u}))).app (op ⦋0⦌) y1 =
        coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX V)) := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (simplicialOvercategoryRestrict_projection (stdSimplex.δ (1 : Fin 2)) (edgePosetDiagram_δ_one δ₀))
        (op ⦋0⦌)) ((pullback.fst (simplicialOvercategoryProjection q_D) pAmb).app (op ⦋0⦌) x_D)
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := simplicialOvercategoryProjection q_D) (g := pAmb)) (op ⦋0⦌)) x_D
      exact h1.trans (h2.trans ((congrArg (pAmb.app (op ⦋0⦌)) hv_D).trans hP_projV))
    let w1 : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX V)))
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u}))) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.const y1) (𝟙 _)
        (by rw [SSet.const_comp, Category.id_comp, hy1_proj]))
    have hw1_fst : (pullback.fst (simplicialOvercategoryProjection
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX V))))).app
        (op ⦋0⦌) w1 = y1 := by
      dsimp only [w1]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
    have hισ_v : (pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
        (ι_σ.app (op ⦋0⦌) x) = v :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hισ_proj (op ⦋0⦌)) x
    have hισ_y1 : (partAres1_L hX U U' δ_U).app (op ⦋0⦌)
        ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) (ι_σ.app (op ⦋0⦌) x)) = y1 := by
      have heL_inv_res1 : eL.inv ≫ pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ≫
            partAres1_L hX U U' δ_U =
          pullback.snd u_SU r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫ r_D1 := by
        rw [Iso.inv_comp_eq]; exact heL_res1.symm
      have hMapSnd : ι_map ≫ pullback.snd u_SU r_D0_S = pullback.snd u'_op r_D0_S :=
        (pullback.lift_snd _ _ _).trans (Category.comp_id _)
      have hMap : ι_σ ≫ pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) ≫ partAres1_L hX U U' δ_U =
          pullback.snd u'_op r_D0_S ≫ pullback.fst (simplicialOvercategoryProjection q_D) pAmb ≫ r_D1 :=
        (Category.assoc _ _ _).trans ((congrArg (ι_map ≫ ·) heL_inv_res1).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hMapSnd)))
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hMap (op ⦋0⦌)) x
    have hLHS_iff : partAP_EL hX U U' δ_U (ι_σ.app (op ⦋0⦌) x) ↔
        IsFinal (partAC hX V).1
          ((fiberVertexFunctor qcArrow.{u} (partAC hX V) w1).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
      dsimp only [partAP_EL]
      have hCong : ∀ (v₁ v₂ : S _⦋0⦌) (a₁ a₂ : _), v₁ = v₂ → a₁ = a₂ →
          ((∃ w : (HigherToposTheory.rightMappingSpace
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₁.down)))
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u}))) _⦋0⦌,
            (pullback.fst (simplicialOvercategoryProjection
              (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
                (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
              (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₁.down))))).app
              (op ⦋0⦌) w = a₁ ∧
            IsFinal (partAC hX v₁.down).1 ((fiberVertexFunctor qcArrow.{u} (partAC hX v₁.down) w).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0))) ↔
           (∃ w : (HigherToposTheory.rightMappingSpace
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₂.down)))
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u}))) _⦋0⦌,
            (pullback.fst (simplicialOvercategoryProjection
              (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
                (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
              (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₂.down))))).app
              (op ⦋0⦌) w = a₂ ∧
            IsFinal (partAC hX v₂.down).1 ((fiberVertexFunctor qcArrow.{u} (partAC hX v₂.down) w).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0)))) := by
        rintro _ _ _ _ rfl rfl; exact Iff.rfl
      refine (hCong _ _ _ _ hισ_v hισ_y1).trans ⟨?_, ?_⟩
      · rintro ⟨w, hw_fst, hw_fin⟩
        have hEqW : w = w1 := by
          apply SSet.yonedaEquiv.symm.injective; apply pullback.hom_ext
          · exact (SSet.yonedaEquiv_symm_comp w _).trans
              ((congrArg SSet.yonedaEquiv.symm (hw_fst.trans hw1_fst.symm)).trans
                (SSet.yonedaEquiv_symm_comp w1 _).symm)
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        exact hEqW ▸ hw_fin
      · intro hfin; exact ⟨w1, hw1_fst, hfin⟩
    obtain ⟨eK⟩ := hK_edge x_D
    let d₁_fib := vertexFiberMap Q_1.hom Q_0.hom d₁.left (Over.w d₁) (SSet.const v)
    have hV_Φ : (pullback.fst s d₀.left).app (op ⦋0⦌) (Φ_raw.app (op ⦋0⦌) x) = v :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hΦraw_proj (op ⦋0⦌)) x
    have hRHS_iff : P_G (Φ_raw.app (op ⦋0⦌) x) ↔
        IsFinal (partAC hX V).1
          ((fiberVertexFunctor qcArrow.{u} (partAC hX V) w1).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
      have hVertEq : ∀ {ev : SmallQuasicategory.{u + 1}ᵒᵖ} (hev : ev = op (partAC hX V)),
          ∀ (w' : (HigherToposTheory.rightMappingSpace
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from ev))
            (coherentNerveVertex (coefficientObject qcArrow.{u}))) _⦋0⦌),
          (pullback.fst (simplicialOvercategoryProjection
            (SSet.const (coherentNerveVertex (coefficientObject qcArrow.{u})) :
              (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
            (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from ev)))).app
            (op ⦋0⦌) w' = y1 →
          (∀ (dF : catInfinity.lift ev.unop ⟶
              (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj),
            categoricalEquivalences dF →
            (IsFinal (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
              (dF.app (op ⦋0⦌) (ULift.up ((fiberVertexFunctor qcArrow.{u} ev.unop w').app (op ⦋0⦌)
                (stdSimplex.obj₀Equiv.symm 0)))) ↔
            IsFinal (partAC hX V).1
              ((fiberVertexFunctor qcArrow.{u} (partAC hX V) w1).app (op ⦋0⦌)
                (stdSimplex.obj₀Equiv.symm 0)))) := by
        intro ev hev w' hw' dF hdF
        subst hev
        have hEqW : w' = w1 := by
          apply SSet.yonedaEquiv.symm.injective; apply pullback.hom_ext
          · exact (SSet.yonedaEquiv_symm_comp w' _).trans
              ((congrArg SSet.yonedaEquiv.symm (hw'.trans hw1_fst.symm)).trans
                (SSet.yonedaEquiv_symm_comp w1 _).symm)
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        subst hEqW
        have : (partAC hX V).1.Quasicategory := (partAC hX V).2
        have : (catInfinity.lift (partAC hX V)).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
        have : (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj.Quasicategory :=
          MarkedSSet.quasicategory_marked_overPoint _ (MarkedSSet.markedAnodyne.rlp.pullback_snd _ _ hZ)
        rw [← ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hdF]
        exact isFinal_ulift_iff
      let w1_ev : (HigherToposTheory.rightMappingSpace (coherentNerveVertex (evaluatedLabel p v))
          (coherentNerveVertex (coefficientObject qcArrow.{u}))) _⦋0⦌ :=
        SSet.yonedaEquiv (pullback.lift (SSet.const y1) (𝟙 _)
          (by rw [SSet.const_comp, Category.id_comp, hy1_proj, ← hEvalV]))
      have hw1_ev_fst : (pullback.fst (simplicialOvercategoryProjection
          (SSet.const (coherentNerveVertex (coefficientObject qcArrow.{u})) :
            (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
          (SSet.const (coherentNerveVertex (evaluatedLabel p v)))).app (op ⦋0⦌) w1_ev = y1 := by
        dsimp only [w1_ev]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
      have hD1M1 := vertexOfQ0Fiber_d1_m1_eq p Z hZ hpZ v w1_ev
      dsimp only at hD1M1
      have hKey : ∀ {w₁ w₂ : S _⦋0⦌} (h1 : w₁ = v) (h2 : w₂ = v)
          (qA : (pullback Q_0.hom (SSet.const w₁ : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌)
          (qB : (pullback Q_1.hom (SSet.const w₂ : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌)
          (qC : (pullback Q_1.hom (SSet.const w₂ : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌)
          (qD : (pullback Q_0.hom (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌),
          Edge qB qC →
          (pullback.fst Q_0.hom (SSet.const w₁)).app (op ⦋0⦌) qA =
            d₁.left.app (op ⦋0⦌) ((pullback.fst Q_1.hom (SSet.const w₂)).app (op ⦋0⦌) qB) →
          (pullback.fst Q_0.hom (SSet.const v)).app (op ⦋0⦌) qD =
            d₁.left.app (op ⦋0⦌) ((pullback.fst Q_1.hom (SSet.const w₂)).app (op ⦋0⦌) qC) →
          (IsFinal (MarkedSSet.coefficientPointPullback (SSet.const w₁ : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
            (vertexOfQ0Fiber Z hZ w₁ qA) ↔
           IsFinal (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
            (vertexOfQ0Fiber Z hZ v qD)) := by
        rintro _ _ rfl rfl qA qB qC qD eBC hAB hDC
        have hEq1 : qA = d₁_fib.app (op ⦋0⦌) qB := by
          apply SSet.yonedaEquiv.symm.injective; apply pullback.hom_ext
          · have hF : d₁_fib ≫ pullback.fst Q_0.hom (SSet.const v) =
                pullback.fst Q_1.hom (SSet.const v) ≫ d₁.left := pullback.lift_fst _ _ _
            have hR := (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋0⦌)) qB).symm
            exact (SSet.yonedaEquiv_symm_comp qA _).trans
              ((congrArg SSet.yonedaEquiv.symm (hAB.trans hR)).trans
                (SSet.yonedaEquiv_symm_comp (d₁_fib.app (op ⦋0⦌) qB) _).symm)
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        have hEq2 : qD = d₁_fib.app (op ⦋0⦌) qC := by
          apply SSet.yonedaEquiv.symm.injective; apply pullback.hom_ext
          · have hF : d₁_fib ≫ pullback.fst Q_0.hom (SSet.const v) =
                pullback.fst Q_1.hom (SSet.const v) ≫ d₁.left := pullback.lift_fst _ _ _
            have hR := (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋0⦌)) qC).symm
            exact (SSet.yonedaEquiv_symm_comp qD _).trans
              ((congrArg SSet.yonedaEquiv.symm (hDC.trans hR)).trans
                (SSet.yonedaEquiv_symm_comp (d₁_fib.app (op ⦋0⦌) qC) _).symm)
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [hEq1, hEq2]
        obtain ⟨iso⟩ := nonempty_iso_vertexOfQ0Fiber_of_edge Z hZ v (eBC.map d₁_fib)
        have : (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj.Quasicategory :=
          MarkedSSet.quasicategory_marked_overPoint _ (MarkedSSet.markedAnodyne.rlp.pullback_snd _ _ hZ)
        exact ⟨fun hx ↦ isFinal_of_nonempty_iso hx ⟨iso⟩, fun hy ↦ isFinal_of_nonempty_iso hy ⟨iso.symm⟩⟩
      have hLiftFst {A B C : SSet.{u + 2}} {f : A ⟶ C} {g : B ⟶ C}
          (a : (Δ[0] : SSet.{u + 2}) ⟶ A) (b : (Δ[0] : SSet.{u + 2}) ⟶ B) (w : a ≫ f = b ≫ g) :
          (pullback.fst f g).app (op ⦋0⦌) (SSet.yonedaEquiv (pullback.lift a b w)) = SSet.yonedaEquiv a := by
        rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
      have hD1M1_iff : ∀ {q₀ : (pullback Q_0.hom (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌},
          vertexOfQ0Fiber Z hZ v q₀ = (dFib p Z hZ hpZ v).app (op ⦋0⦌)
            (ULift.up ((fiberVertexFunctor qcArrow.{u} (evaluatedLabel p v).unop w1_ev).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0))) →
          (IsFinal (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
            (vertexOfQ0Fiber Z hZ v q₀) ↔
           IsFinal (partAC hX V).1
             ((fiberVertexFunctor qcArrow.{u} (partAC hX V) w1).app (op ⦋0⦌)
               (stdSimplex.obj₀Equiv.symm 0))) := by
        intro q₀ hq₀
        rw [hq₀]
        exact hVertEq hEvalV w1_ev hw1_ev_fst (dFib p Z hZ hpZ v) (categoricalEquivalences_dFib p Z hZ hpZ v)
      dsimp only [P_G]
      refine (hKey hV_Φ hv_D _ _ _ _ eK ?_ ?_).trans (hD1M1_iff hD1M1)
      · refine (hLiftFst _ _ _).trans ?_
        refine (SSet.yonedaEquiv_comp _ _).trans ?_
        rw [Equiv.apply_symm_apply]
        have h1 : (pullback.snd s d₀.left).app (op ⦋0⦌) (Φ_raw.app (op ⦋0⦌) x) = m_D.app (op ⦋0⦌) x_D :=
          ConcreteCategory.congr_hom (NatTrans.congr_app
            (show Φ_raw ≫ pullback.snd s d₀.left = pullback.snd u'_op r_D0_S ≫ m_D from
              pullback.lift_snd _ _ _) (op ⦋0⦌)) x
        refine (congrArg (d₁.left.app (op ⦋0⦌)) h1).trans (congrArg (d₁.left.app (op ⦋0⦌)) ?_)
        exact ((hLiftFst _ _ _).trans ((SSet.yonedaEquiv_comp _ _).trans (by rw [Equiv.apply_symm_apply]))).symm
      · refine (hLiftFst _ _ _).trans ?_
        refine (SSet.yonedaEquiv_comp _ _).trans ?_
        rw [Equiv.apply_symm_apply]
        refine Eq.trans (b := d₁.left.app (op ⦋0⦌) (m₁_amb.app (op ⦋0⦌) (r_D1_S.app (op ⦋0⦌) x_D)))
          (congrArg ((m₁_amb ≫ d₁.left).app (op ⦋0⦌)) ?_) (congrArg (d₁.left.app (op ⦋0⦌)) ?_)
        · apply SSet.yonedaEquiv.symm.injective; apply pullback.hom_ext
          · have hL : SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pullback.lift
                (SSet.yonedaEquiv.symm w1_ev ≫ pullback.fst _ _) (SSet.const v)
                (by
                  rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.const_comp]
                  have hP : pAmb.app (op ⦋0⦌) v = coherentNerveVertex (evaluatedLabel p v) := by
                    rw [hEvalV]; exact pAmb_app_ulift hX V
                  rw [hP]; rfl))) ≫ pullback.fst _ pAmb = SSet.yonedaEquiv.symm y1 := by
              rw [Equiv.symm_apply_apply, pullback.lift_fst, SSet.yonedaEquiv_symm_comp, hw1_ev_fst]
            have hR : SSet.yonedaEquiv.symm (r_D1_S.app (op ⦋0⦌) x_D) ≫ pullback.fst _ pAmb =
                SSet.yonedaEquiv.symm y1 := by
              have hF : r_D1_S ≫ pullback.fst _ pAmb = pullback.fst _ pAmb ≫ r_D1 := pullback.lift_fst _ _ _
              rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, hF, ← Category.assoc,
                SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
            exact hL.trans hR.symm
          · have hL : SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pullback.lift
                (SSet.yonedaEquiv.symm w1_ev ≫ pullback.fst _ _) (SSet.const v)
                (by
                  rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.const_comp]
                  have hP : pAmb.app (op ⦋0⦌) v = coherentNerveVertex (evaluatedLabel p v) := by
                    rw [hEvalV]; exact pAmb_app_ulift hX V
                  rw [hP]; rfl))) ≫ pullback.snd _ pAmb = SSet.const v := by
              rw [Equiv.symm_apply_apply, pullback.lift_snd]
            have hR : SSet.yonedaEquiv.symm (r_D1_S.app (op ⦋0⦌) x_D) ≫ pullback.snd _ pAmb =
                SSet.const v := by
              have hS : r_D1_S ≫ pullback.snd _ pAmb = pullback.snd _ pAmb := pullback.lift_snd _ _ _
              rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, hS, SSet.yonedaEquiv_symm_comp, hv_D,
                SSet.yonedaEquiv_symm_zero]
            exact hL.trans hR.symm
        · exact ((hLiftFst _ _ _).trans ((SSet.yonedaEquiv_comp _ _).trans (by rw [Equiv.apply_symm_apply]; rfl))).symm
    exact hLHS_iff.trans hRHS_iff.symm
  let P'_pred (x : P'_U _⦋0⦌) : Prop := partAP_EL hX U U' δ_U (ι_σ.app (op ⦋0⦌) x)
  have hBackL : ∀ {x y : (partAE_L_raw hX U U' δ_U) _⦋0⦌}, Edge x y →
      partAP_EL hX U U' δ_U y → partAP_EL hX U U' δ_U x := by
    intro x y e hy
    obtain ⟨wy, hwy_fst, hwy_fin⟩ := hy
    have hB := partABackwardEdge hX (partAQL hX U U' δ_U) qcArrow.{u}
      (SSet.const (nerveEquiv.symm (lPosetOrderU.{u + 2} ⟨0⟩)))
      (SSet.const (nerveEquiv.symm (lPosetOrderD.{u + 2} ⟨0⟩)))
      (partA_hLX hX U U' δ_U) (partA_hL1 hX U U' δ_U) e
    dsimp only at hB
    obtain ⟨wx, f, hwx_fst, hf_inv, hHom⟩ := hB wy hwy_fst
    refine ⟨wx, hwx_fst, ?_⟩
    have : (partAC hX ((pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) x).down).1.Quasicategory :=
      (partAC hX _).2
    exact (isFinal_app_iff_of_areHomotopic hHom (stdSimplex.obj₀Equiv.symm 0)).2 (hf_inv.isFinal hwy_fin)
  have hBackP' : ∀ {x y : P'_U _⦋0⦌}, Edge x y → P'_pred y → P'_pred x :=
    fun e hy ↦ hBackL (e.map ι_σ) hy
  have hFibL : ∀ {v : S _⦋0⦌} {x y : (pullback (pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX))
      (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌}, Edge x y →
      (partAP_EL hX U U' δ_U ((pullback.fst _ (SSet.const v)).app (op ⦋0⦌) x) ↔
        partAP_EL hX U U' δ_U ((pullback.fst _ (SSet.const v)).app (op ⦋0⦌) y)) := by
    intro v x y e
    have : (pullback (pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX))
        (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ hRF_L_raw _
    have : IsIso (homMk e) := isIso_homMk_of_edge_eq (Edge.mk' e.edge) e rfl (isIso_homMk_of_kanComplex e.edge)
    obtain ⟨eInv, -⟩ := exists_homMk_eq (inv (homMk e))
    exact ⟨fun hx ↦ hBackL (eInv.map (pullback.fst _ _)) hx, fun hy ↦ hBackL (e.map (pullback.fst _ _)) hy⟩
  have hFibG : ∀ {v : S _⦋0⦌} {x y : (pullback (pullback.fst s d₀.left)
      (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌}, Edge x y →
      (P_G ((pullback.fst _ (SSet.const v)).app (op ⦋0⦌) x) ↔
        P_G ((pullback.fst _ (SSet.const v)).app (op ⦋0⦌) y)) :=
    fun e ↦ partB_hFibG Z hZ s hs e
  obtain ⟨_, hRF_F', hRF_FL, hPW_ισ⟩ :=
    componentSubcomplexMap_of_rightFibrationPointwiseEquivalence hRF_P'_U hRF_L_raw
      ι_σ hισ_proj hισ_pw hBackP' hFibL (fun _ ↦ Iff.rfl)
  obtain ⟨_, _, hRF_G, hPW_Φ⟩ :=
    componentSubcomplexMap_of_rightFibrationPointwiseEquivalence hRF_P'_U hRF_G_raw
      Φ_raw hΦraw_proj hΦraw_pw hBackP' hFibG hPred_iff
  let x_D0 : P_D _⦋0⦌ := (eL.hom ≫ pullback.snd u_SU r_D0_S).app (op ⦋0⦌) f₀_raw
  have hx0_cond : u'_op.app (op ⦋0⦌) (ULift.up U) = r_D0_S.app (op ⦋0⦌) x_D0 := by
    change u_SU.app (op ⦋0⦌) (σ_U.app (op ⦋0⦌) (ULift.up U)) = _
    rw [hσ_U_atU]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (eL.hom ≫ ·) (pullback.condition (f := u_SU) (g := r_D0_S))) (op ⦋0⦌)) f₀_raw
  let x₀' : P'_U _⦋0⦌ := SSet.yonedaEquiv (pullback.lift (SSet.const (ULift.up U)) (SSet.const x_D0)
    (by rw [SSet.const_comp, SSet.const_comp, hx0_cond]))
  have hx₀'_ι : ι_σ.app (op ⦋0⦌) x₀' = f₀_raw := by
    have hL : SSet.yonedaEquiv.symm (ι_σ.app (op ⦋0⦌) x₀') = SSet.yonedaEquiv.symm f₀_raw := by
      rw [← SSet.yonedaEquiv_symm_comp]
      change SSet.yonedaEquiv.symm x₀' ≫ ι_map ≫ eL.inv = SSet.yonedaEquiv.symm f₀_raw
      rw [← Category.assoc]
      have hLift : SSet.yonedaEquiv.symm x₀' ≫ ι_map = SSet.yonedaEquiv.symm f₀_raw ≫ eL.hom := by
        apply pullback.hom_ext
        · dsimp only [x₀', ι_map]
          rw [Equiv.symm_apply_apply, Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            SSet.const_comp, hσ_U_atU, Category.assoc, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
        · dsimp only [x₀', ι_map]
          rw [Equiv.symm_apply_apply, Category.assoc, pullback.lift_snd, Category.comp_id, pullback.lift_snd,
            Category.assoc, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
      rw [hLift, Category.assoc, eL.hom_inv_id, Category.comp_id]
    exact SSet.yonedaEquiv.symm.injective hL
  have hf₀_mem : partAP_EL hX U U' δ_U f₀_raw := by
    have hv0 := (mem_componentSubcomplex_iff.1 f₀.2) 0
    have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by decide
    rw [hid, op_id, (partAE_L_raw hX U U' δ_U).map_id] at hv0; exact hv0
  let f'₀ : (componentSubcomplex P'_U P'_pred) _⦋0⦌ :=
    ⟨x₀', mem_componentSubcomplex_iff.2 fun i ↦ by
      have hi : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 ⦋0⦌ := by
        apply SimplexCategory.Hom.ext; ext j; fin_cases i; fin_cases j; rfl
      rw [hi, op_id, P'_U.map_id]; change partAP_EL hX U U' δ_U (ι_σ.app (op ⦋0⦌) x₀')
      rw [hx₀'_ι]; exact hf₀_mem⟩
  let Φ_G := componentSubcomplexMap Φ_raw (fun x hx ↦ (hPred_iff x).1 hx)
  let ι_σ' := componentSubcomplexMap (PE := P'_pred) (PB := partAP_EL hX U U' δ_U) ι_σ (fun _ hx ↦ hx)
  let g₀ : (componentSubcomplex G_raw P_G) _⦋0⦌ := Φ_G.app (op ⦋0⦌) f'₀
  have hg₀_U : (pullback.fst s d₀.left).app (op ⦋0⦌) ((componentSubcomplex G_raw P_G).ι.app (op ⦋0⦌) g₀) =
      ULift.up U := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (componentSubcomplexMap_ι Φ_raw (fun x hx ↦ (hPred_iff x).1 hx)) (op ⦋0⦌)) f'₀
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hΦraw_proj (op ⦋0⦌)) x₀'
    refine (congrArg ((pullback.fst s d₀.left).app (op ⦋0⦌)) h1.symm).trans (h2.trans ?_)
    dsimp only [x₀']; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have hg₀_snd : (pullback.snd s d₀.left).app (op ⦋0⦌) ((componentSubcomplex G_raw P_G).ι.app (op ⦋0⦌) g₀) =
      m_D.app (op ⦋0⦌) x_D0 := by
    have hG1 : (componentSubcomplex G_raw P_G).ι.app (op ⦋0⦌) g₀ = Φ_raw.app (op ⦋0⦌) x₀' :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (componentSubcomplexMap_ι Φ_raw (fun x hx ↦ (hPred_iff x).1 hx)) (op ⦋0⦌)) f'₀).symm
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (show Φ_raw ≫ pullback.snd s d₀.left = pullback.snd u'_op r_D0_S ≫ m_D from
        pullback.lift_snd _ _ _) (op ⦋0⦌)) x₀'
    have h2 : (pullback.snd u'_op r_D0_S).app (op ⦋0⦌) x₀' = x_D0 := by
      dsimp only [x₀']; rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]
    exact (congrArg ((pullback.snd s d₀.left).app (op ⦋0⦌)) hG1).trans (h1.trans (congrArg (m_D.app (op ⦋0⦌)) h2))
  have hv_D0 : (pullback.snd (simplicialOvercategoryProjection q_D) pAmb).app (op ⦋0⦌) x_D0 = ULift.up U :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app heL_D (op ⦋0⦌)) f₀_raw).trans hf₀_U
  have hx_D0_fst : (pullback.fst (simplicialOvercategoryProjection q_D) pAmb).app (op ⦋0⦌) x_D0 =
      (simplicialOvercategoryRestrict lPosetInclD (partAQL_comp_lPosetInclD hX U U' δ_U)).app (op ⦋0⦌)
        ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) f₀_raw) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app heL_inclD (op ⦋0⦌)) f₀_raw
  have hσ_U_atU_fst : (pullback.fst r_UX (sliceOverXOp hX)).app (op ⦋0⦌) (σ_U.app (op ⦋0⦌) (ULift.up U)) =
      (simplicialOvercategoryRestrict lPosetInclU (partAQL_comp_lPosetInclU hX U U' δ_U)).app (op ⦋0⦌)
        ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) f₀_raw) := by
    rw [hσ_U_atU]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app heL_inclU (op ⦋0⦌)) f₀_raw
  have hrD1_xD0 : r_D1_S.app (op ⦋0⦌) x_D0 =
      SSet.yonedaEquiv (pullback.lift
        (SSet.yonedaEquiv.symm w₀ ≫ pullback.fst _ _) (SSet.const (ULift.up U))
        (by rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.const_comp, pAmb_app_ulift hX U]; rfl)) := by
    apply SSet.yonedaEquiv.symm.injective; apply pullback.hom_ext
    · have hL : SSet.yonedaEquiv.symm (r_D1_S.app (op ⦋0⦌) x_D0) ≫ pullback.fst _ pAmb =
          SSet.yonedaEquiv.symm (r_D1.app (op ⦋0⦌) ((pullback.fst _ pAmb).app (op ⦋0⦌) x_D0)) := by
        have hF : r_D1_S ≫ pullback.fst _ pAmb = pullback.fst _ pAmb ≫ r_D1 := pullback.lift_fst _ _ _
        rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, hF, ← Category.assoc,
          SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      let pW0 := pullback.fst (simplicialOvercategoryProjection
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
            (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U))) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
      have hR : SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pullback.lift
            (SSet.yonedaEquiv.symm w₀ ≫ pW0) (SSet.const (ULift.up U))
            (by rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.const_comp, pAmb_app_ulift hX U]; rfl))) ≫
          pullback.fst _ pAmb = SSet.yonedaEquiv.symm (pW0.app (op ⦋0⦌) w₀) := by
        rw [Equiv.symm_apply_apply, pullback.lift_fst, SSet.yonedaEquiv_symm_comp]
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app heL_res1 (op ⦋0⦌)) f₀_raw
      exact hL.trans ((congrArg SSet.yonedaEquiv.symm (h2.trans hw₀_fst.symm)).trans hR.symm)
    · have hL : SSet.yonedaEquiv.symm (r_D1_S.app (op ⦋0⦌) x_D0) ≫ pullback.snd _ pAmb =
          SSet.const (ULift.up U) := by
        have hS : r_D1_S ≫ pullback.snd _ pAmb = pullback.snd _ pAmb := pullback.lift_snd _ _ _
        rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, hS, SSet.yonedaEquiv_symm_comp, hv_D0,
          SSet.yonedaEquiv_symm_zero]
      have hR : SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pullback.lift
            (SSet.yonedaEquiv.symm w₀ ≫ pullback.fst _ _) (SSet.const (ULift.up U))
            (by rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.const_comp, pAmb_app_ulift hX U]; rfl))) ≫
          pullback.snd _ pAmb = SSet.const (ULift.up U) := by
        rw [Equiv.symm_apply_apply, pullback.lift_snd]
      exact hL.trans hR.symm
  have hCat_ισ : categoricalEquivalences ι_σ' :=
    ((rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence _ hRF_F' hRF_FL).1 hPW_ισ).categoricalEquivalences
  have hCat_Φ : categoricalEquivalences Φ_G :=
    ((rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence _ hRF_F' hRF_G).1 hPW_Φ).categoricalEquivalences
  have : InnerFibration ((componentSubcomplex P'_U P'_pred).ι ≫ pullback.fst u'_op r_D0_S) :=
    (SSet.innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hRF_F')
  have : InnerFibration ((componentSubcomplex G_raw P_G).ι ≫ pullback.fst s d₀.left) :=
    (SSet.innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hRF_G)
  have : InnerFibration ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι ≫
      pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)) :=
    (SSet.innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hRF_FL)
  have : (componentSubcomplex P'_U P'_pred : SSet.{u + 2}).Quasicategory :=
    quasicategory_of_innerFibration ((componentSubcomplex P'_U P'_pred).ι ≫ pullback.fst u'_op r_D0_S)
  have : (componentSubcomplex G_raw P_G : SSet.{u + 2}).Quasicategory :=
    quasicategory_of_innerFibration ((componentSubcomplex G_raw P_G).ι ≫ pullback.fst s d₀.left)
  have : (componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U) : SSet.{u + 2}).Quasicategory :=
    quasicategory_of_innerFibration ((componentSubcomplex _ _).ι ≫ pullback.snd _ _)
  refine ⟨σ_U, hσ_U_sec, hs, H_D, hHD_proj, hHD_0, hHD_1, K, hK_proj, hK_d0, hK_1, hRF_G,
    x_D0, g₀, hv_D0, hx_D0_fst, hσ_U_atU_fst, hg₀_U, hg₀_snd, hrD1_xD0, fun hg₀_fin ↦ ?_⟩
  have hf'₀_fin : IsFinal (componentSubcomplex P'_U P'_pred) f'₀ :=
    (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hCat_Φ f'₀).2 hg₀_fin
  have hf₀_eq : ι_σ'.app (op ⦋0⦌) f'₀ = f₀ := Subtype.ext hx₀'_ι
  exact hf₀_eq ▸ (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hCat_ισ f'₀).1 hf'₀_fin

end DataExposingWrappers

end

end HigherToposTheory.EtaleSliceFullFaithfulness
