module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep1a

open CategoryTheory BraidedCategory CartesianMonoidalCategory EnrichedCategory Limits
  HomotopicalAlgebra MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.EtaleSliceFunctor
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SliceClassification
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Classical Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.EtaleSliceFullFaithfulness

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 5b: Part B Step 1 assembly — Lifting `H_D` to `m_D : P_D ⟶ Q_1` and transporting `F_U_op` -/

section PartBStep1Assembly

/-- The upper edge `lPosetInclU ≫ partAQL` is literally `edgePosetDiagram (const U')`. -/
private theorem partAQL_comp_lPosetInclU {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    lPosetInclU.{u + 2} ≫ partAQL hX U U' δ_U =
      edgePosetDiagram (SSet.const U' : qcPoint.{u}.1 ⟶ (partAX_qc hX).1) := by
  dsimp only [partAQL, partAQ, sqDiagram, lPosetInclU, edgePosetDiagram]
  rw [Category.assoc]
  congr 1
  have hNerve : nerveMap lPosetOrderU.{u + 2}.monotone.functor ≫
      nerveMap lPosetToSq.{u + 2}.monotone.functor ≫
      nerveMap (sqFunctor (X := partAX_qc hX) (C_U := partAC hX U) (partAp hX U) U' δ_U) =
      nerveMap (edgePosetFunctor (SSet.const U' : qcPoint.{u}.1 ⟶ (partAX_qc hX).1)) := by
    have hF : lPosetOrderU.{u + 2}.monotone.functor ⋙
        lPosetToSq.{u + 2}.monotone.functor ⋙
        sqFunctor (X := partAX_qc hX) (C_U := partAC hX U) (partAp hX U) U' δ_U =
        edgePosetFunctor (SSet.const U' : qcPoint.{u}.1 ⟶ (partAX_qc hX).1) := by
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
      · rcases i with ⟨i⟩; fin_cases i <;> rfl
      · rcases i with ⟨i⟩; rcases j with ⟨j⟩
        fin_cases i <;> fin_cases j
        · simp only [CategoryTheory.Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
        · simp only [CategoryTheory.Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
        · exfalso; have hle := leOfHom hij; exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hle
        · simp only [CategoryTheory.Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
    rw [← hF]; rfl
  rw [← Category.assoc, ← Category.assoc, Category.assoc (nerveMap _)]
  exact congrArg (· ≫ ordinaryToSimplicialNerve _) hNerve

/-- The lower edge `lPosetInclD ≫ partAQL` is literally `edgePosetDiagram (stdSimplex.δ 0)`. -/
private theorem partAQL_comp_lPosetInclD {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    lPosetInclD.{u + 2} ≫ partAQL hX U U' δ_U =
      edgePosetDiagram (show qcPoint.{u}.1 ⟶ qcArrow.{u}.1 from stdSimplex.δ (0 : Fin 2)) := by
  dsimp only [partAQL, partAQ, sqDiagram, lPosetInclD, edgePosetDiagram]
  rw [Category.assoc]
  congr 1
  have hNerve : nerveMap lPosetOrderD.{u + 2}.monotone.functor ≫
      nerveMap lPosetToSq.{u + 2}.monotone.functor ≫
      nerveMap (sqFunctor (X := partAX_qc hX) (C_U := partAC hX U) (partAp hX U) U' δ_U) =
      nerveMap (edgePosetFunctor (show qcPoint.{u}.1 ⟶ qcArrow.{u}.1 from stdSimplex.δ (0 : Fin 2))) := by
    have hF : lPosetOrderD.{u + 2}.monotone.functor ⋙
        lPosetToSq.{u + 2}.monotone.functor ⋙
        sqFunctor (X := partAX_qc hX) (C_U := partAC hX U) (partAp hX U) U' δ_U =
        edgePosetFunctor (show qcPoint.{u}.1 ⟶ qcArrow.{u}.1 from stdSimplex.δ (0 : Fin 2)) := by
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
      · rcases i with ⟨i⟩; fin_cases i <;> rfl
      · rcases i with ⟨i⟩; rcases j with ⟨j⟩
        fin_cases i <;> fin_cases j
        · simp only [CategoryTheory.Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
        · simp only [CategoryTheory.Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
        · exfalso; have hle := leOfHom hij; exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hle
        · simp only [CategoryTheory.Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
    rw [← hF]; rfl
  rw [← Category.assoc, ← Category.assoc, Category.assoc (nerveMap _)]
  exact congrArg (· ≫ ordinaryToSimplicialNerve _) hNerve

set_option maxHeartbeats 400000 in
/-- Pulling back the ambient cylinder `H_D` along `pAmb` and lifting against the coefficient
restriction right fibration `d₀ : Q_1 ⟶ Q_0` produces a map `m_D : P_D ⟶ Q_1` over `S` that
strictly commutes with `r_D0_S ≫ m₀` and is homotopic over `S` (via `K`) to `r_D1_S ≫ m₁`,
hence is a pointwise equivalence of right fibrations over `S`. -/
private theorem exists_mD_over_base {S : SSet.{u + 2}} (p : S ⟶ (largeCatInfinity.{u}).op)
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
    ∃ K : P_D ⊗ coherentIso.{u + 2} ⟶ Q_1.left,
      ∃ hK_proj : K ≫ Q_1.hom =
        fst P_D coherentIso.{u + 2} ≫ pullback.snd (simplicialOvercategoryProjection q_D) pAmb,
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
      (by
        rw [Category.assoc, hHD_proj, whiskerRight_fst_assoc, Category.assoc, pullback.condition])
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
  refine ⟨K, hK_proj, hK_0_d0, hK_1, ?_⟩
  -- Pointwise equivalence: `coherentEndpoint P_D x₀ ≫ K` is homotopic over `S` (via `K`)
  -- to `r_D1_S ≫ m₁_amb`, which is a pointwise equivalence on every strict fiber.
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
  -- First show `vertexFiberMap pPD Q_1.hom (r_D1_S ≫ m₁_amb) _ b` has a simplicial homotopy inverse.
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
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms
      (vertexFiberMap pPD pP1 r_D1_S rD1_over.w b)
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
  -- Construct a simplicial homotopy `pullback pPD b ⊗ Δ[1] ⟶ pullback Q_1.hom b` from `K`.
  let fwdEdge : (Δ[1] : SSet.{u + 2}) ⟶ coherentIso.{u + 2} :=
    SSet.yonedaEquiv.symm coherentIso.hom.edge
  let Kb : pullback pPD b ⊗ (Δ[1] : SSet.{u + 2}) ⟶ pullback Q_1.hom b :=
    pullback.lift
      ((pullback.fst pPD b ⊗ₘ fwdEdge) ≫ K)
      (fst (pullback pPD b) (Δ[1] : SSet.{u + 2}) ≫ pullback.snd pPD b)
      (by
        rw [Category.assoc, hK_proj, tensorHom_fst_assoc, Category.assoc, pullback.condition])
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

end PartBStep1Assembly

end

end HigherToposTheory.EtaleSliceFullFaithfulness
