module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep4f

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

section Step3dAssembly

/-- Opaque helper for `isInitial_E_U_LTop_of_twoSimplex`: transports finality from
`g₀ : (componentSubcomplex (pullback s d₀.left) P_G) _⦋0⦌` to any fiber vertex `q₀` with the
same `Q_0`-projection, without ever unfolding `s` or `P_G` at the call site. -/
private theorem isFinal_q0_of_mem_componentSubcomplex {S : SSet.{u + 2}}
    (Z : MarkedSSetOver S) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (s : S ⟶ (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)).left)
    (hs : s ≫ (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)).hom = 𝟙 S)
    (v : S _⦋0⦌)
    (q₀ : (pullback (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
      (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌) :
    let Q_0 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
    let Q_1 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z)
    let d₀ : Q_1 ⟶ Q_0 :=
      coefficientRestrictionMap (SSet.uliftFunctor.{u + 2, u + 1}.map
        (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
    let d₁ : Q_1 ⟶ Q_0 :=
      coefficientRestrictionMap (SSet.uliftFunctor.{u + 2, u + 1}.map
        (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
    let G_raw := pullback s d₀.left
    let P_G : G_raw _⦋0⦌ → Prop := fun y ↦
      let w : S _⦋0⦌ := (pullback.fst s d₀.left).app (op ⦋0⦌) y
      let q_y : (pullback (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
          (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌ :=
        SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm y ≫ pullback.snd s d₀.left ≫ d₁.left) (𝟙 _)
          (by
            rw [Category.assoc, Category.assoc]
            have hW1 : d₁.left ≫ MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z = Q_1.hom := Over.w d₁
            have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
            rw [hW1, ← hW0, ← Category.assoc (pullback.snd s d₀.left), ← pullback.condition,
              Category.assoc, hs, Category.comp_id, Category.id_comp, SSet.yonedaEquiv_symm_comp,
              SSet.yonedaEquiv_symm_zero]))
      IsFinal (MarkedSSet.coefficientPointPullback (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
        (vertexOfQ0Fiber Z hZ w q_y)
    ∀ (g₀ : (componentSubcomplex G_raw P_G) _⦋0⦌),
      (pullback.fst s d₀.left).app (op ⦋0⦌) ((componentSubcomplex G_raw P_G).ι.app (op ⦋0⦌) g₀) = v →
      d₁.left.app (op ⦋0⦌) ((pullback.snd s d₀.left).app (op ⦋0⦌)
        ((componentSubcomplex G_raw P_G).ι.app (op ⦋0⦌) g₀)) =
        (pullback.fst (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
          (SSet.const v)).app (op ⦋0⦌) q₀ →
      IsFinal (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
        (vertexOfQ0Fiber Z hZ v q₀) := by
  intro Q_0 Q_1 d₀ d₁ G_raw P_G g₀ hg₀_fst hg₀_snd
  have hy_mem : P_G ((componentSubcomplex G_raw P_G).ι.app (op ⦋0⦌) g₀) :=
    mem_componentSubcomplex_vertex g₀
  have hCast : ∀ {w : S _⦋0⦌}
      {q : (pullback (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
        (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌},
      IsFinal (MarkedSSet.coefficientPointPullback (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
        (vertexOfQ0Fiber Z hZ w q) →
      (w = v) →
      ((pullback.fst (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
          (SSet.const w)).app (op ⦋0⦌) q =
        (pullback.fst (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
          (SSet.const v)).app (op ⦋0⦌) q₀) →
      IsFinal (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
        (vertexOfQ0Fiber Z hZ v q₀) := by
    rintro w q hF rfl hq
    have hqEq : q = q₀ := by
      apply SSet.yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · exact (SSet.yonedaEquiv_symm_comp q _).trans
          ((congrArg SSet.yonedaEquiv.symm hq).trans (SSet.yonedaEquiv_symm_comp q₀ _).symm)
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    subst hqEq; exact hF
  refine hCast hy_mem hg₀_fst ?_
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact hg₀_snd

/-- Opaque helper for `isInitial_E_U_LTop_of_twoSimplex`: evaluates the `Q_0`-projection of
`q₀_xD0_A` without unfolding `P_D`, `Q_0`, `Q_1`, or `e_K_A`. -/
private theorem q0_xD0_fst_eq {S P_D Q0 Q1 : SSet.{u + 2}}
    (q0 : Q0 ⟶ S) (q1 : Q1 ⟶ S) (d₁ : Q1 ⟶ Q0) (hd₁ : d₁ ≫ q0 = q1)
    (b : (Δ[0] : SSet.{u + 2}) ⟶ S)
    (e_K : (Δ[1] : SSet.{u + 2}) ⟶ pullback q1 b)
    (K : P_D ⊗ coherentIso.{u + 2} ⟶ Q1) (x_D0 : P_D _⦋0⦌)
    (heK_fst : e_K ≫ pullback.fst q1 b =
      lift (SSet.const x_D0) (SSet.yonedaEquiv.symm coherentIso.hom.edge) ≫ K)
    (hS0 : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const x_D0) (SSet.yonedaEquiv.symm coherentIso.hom.edge) =
      SSet.const x_D0 ≫ coherentEndpoint P_D coherentIso.x₀) :
    (pullback.fst q0 b).app (op ⦋0⦌)
      (SSet.yonedaEquiv ((stdSimplex.δ (1 : Fin 2) ≫ e_K) ≫ vertexFiberMap q1 q0 d₁ hd₁ b)) =
      d₁.app (op ⦋0⦌) ((coherentEndpoint P_D coherentIso.x₀ ≫ K).app (op ⦋0⦌) x_D0) := by
  have hVF : vertexFiberMap q1 q0 d₁ hd₁ b ≫ pullback.fst q0 b = pullback.fst q1 b ≫ d₁ :=
    pullback.lift_fst _ _ _
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hVF, ← Category.assoc,
    Category.assoc (stdSimplex.δ (1 : Fin 2)), heK_fst,
    ← Category.assoc (stdSimplex.δ (1 : Fin 2)), hS0,
    Category.assoc (SSet.const x_D0), SSet.const_comp,
    SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

/-- Opaque helper for `isInitial_E_U_LTop_of_twoSimplex`: identifies `s₀` with
`u' ≫ (coefficientPointEval p Z hZ hp).hom` without unfolding `coefficientOverHomEquiv` or `p`. -/
private theorem s0_eq_u_comp_coefficientPointEval {S : SSet.{u + 2}}
    (p : S ⟶ (largeCatInfinity.{u}).op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hp : CartesianFibrationClassifiedBy Z p)
    (u' : S ⟶ pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})))
      (p ≫ catInfinity.oppositeIso.{u + 1}.hom))
    (hu' : u' ≫ pullback.snd _ _ = 𝟙 S)
    (s : S ⟶ (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)).left)
    (hs : s ≫ (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)).hom = 𝟙 S)
    (hs_eq : s = u' ≫ ((classifierOverAmbIso p qcPoint.{u}).hom ≫
      classifierCoefficientMap p Z hZ hp qcPoint.{u}).left)
    (s₀ : S ⟶ Z.left.obj)
    (hs₀_eq : s₀ = lift (𝟙 S) (SSet.const (ULift.up (stdSimplex.obj₀Equiv.symm 0))) ≫
      ((MarkedSSet.coefficientOverHomEquiv (catInfinity.lift qcPoint.{u}) (Over.mk (𝟙 S)) Z).symm
        (Over.homMk s hs)).left.hom) :
    s₀ = u' ≫ (coefficientPointEval p Z hZ hp).hom := by
  subst hs_eq
  exact hs₀_eq.trans (section_comp_coefficientPointEval p Z hZ hp u' hu').symm

/-- Opaque helper for `isInitial_E_U_LTop_of_twoSimplex`: represents the composite
`homMk e_evG_0 ≫ d₀(homMk e_γ) ≫ θ_F(y₁)` by an edge `e_total` without unfolding `d₀_fib`, `d₁_fib`,
`F`, or `g_Z`. -/
private theorem exists_e_total_of_thetaF
    {C₀ C₁ Z₀ Z₁ : SSet.{u + 2}} [C₀.Quasicategory] [C₁.Quasicategory] [Z₀.Quasicategory] [Z₁.Quasicategory]
    (F : C₁ ⟶ C₀) (d₀ : C₀ ⟶ Z₀) (d₁ : C₁ ⟶ Z₁) (g_Z : Z₁ ⟶ Z₀)
    (θ_F : mapHomotopyCategory (F ≫ d₀) ≅ mapHomotopyCategory (d₁ ≫ g_Z))
    {a : Z₀ _⦋0⦌} {y₀ : C₀ _⦋0⦌} {y₁ : C₁ _⦋0⦌}
    (e_evG_0 : Edge a (d₀.app (op ⦋0⦌) y₀))
    (e_γ : Edge y₀ (F.app (op ⦋0⦌) y₁)) :
    ∃ e_total : Edge a (g_Z.app (op ⦋0⦌) (d₁.app (op ⦋0⦌) y₁)),
      homMk e_total =
        homMk e_evG_0 ≫ (mapHomotopyCategory d₀).map (homMk e_γ) ≫ θ_F.hom.app (HomotopyCategory.mk y₁) :=
  exists_edge_of_homotopyCategory_hom
    (homMk e_evG_0 ≫ (mapHomotopyCategory d₀).map (homMk e_γ) ≫ θ_F.hom.app (HomotopyCategory.mk y₁))

set_option maxHeartbeats 2000000 in
/-- **Step 3d-C (`isInitial_E_U_LTop_of_twoSimplex`):**
Combining `ev_G_g0_square_from_K` (Step A), `sigma_U_threeSimplex_square` (Step B),
`hTwoSimplex : CoefficientPointEvalEdgeEqTwoSimplexProp.{u}`, and
`exists_twistedSectionClassifying_with_adj` (with `isIso_homEquiv_symm_of_two_adjunctions_and_natIso`
+ `isIso_arrowEndpoint_zero_iff_homEquiv_symm_ulift`), proves that for every `U : X _⦋0⦌`,
the canonical vertex `e₀LTop` is initial in `E_U_LTop = (LTop_{X/})_{F(U)/} ×_{LTop_{X/}} Xᵒᵖ`. -/
private theorem isInitial_E_U_LTop_of_twoSimplex
    (hTwoSimplex : CoefficientPointEvalEdgeEqTwoSimplexProp.{u})
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (b_X_inv : X ⟶ X) (hb_X_inv : categoricalEquivalences b_X_inv)
    (t₀ : X _⦋0⦌) (ht₀ : IsFinal X t₀) (U : X _⦋0⦌)
    (hp_U : IsInverseImageFunctor (partAp hX U))
    (d_U_inv : simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶ (partAC hX U).1)
    (hd_U_inv : categoricalEquivalences d_U_inv)
    (π_U : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (adj₁ : mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) ⊣
      mapHomotopyCategory π_U.inverseImage)
    (K_nat : mapHomotopyCategory (b_X_inv ≫ partAp hX U) ≅
      mapHomotopyCategory (π_U.inverseImage ≫ d_U_inv))
    (ho_U : IsFinal (partAC hX U).1 (d_U_inv.app (op ⦋0⦌) (overcategoryVertex (Edge.id U))))
    (δ_U : Edge (d_U_inv.app (op ⦋0⦌) (overcategoryVertex (Edge.id U)))
      ((partAp hX U).app (op ⦋0⦌) (b_X_inv.app (op ⦋0⦌) U)))
    (hClass : ∀ Z : LTopStrict.{u},
      categoricalEquivalences (lTopSectionEvaluation (X := LTopStrict.of hX)
        (A := LTopStrict.of (partAC_isInfinityTopos hX U)) hp_U δ_U ho_U Z))
    (hUnit_eq : homMk δ_U ≫ K_nat.hom.app (HomotopyCategory.mk U) =
      (mapHomotopyCategory d_U_inv).map
        (adj₁.unit.app (HomotopyCategory.mk (overcategoryVertex (Edge.id U))) ≫
          eqToHom (congrArg (fun x ↦ (mapHomotopyCategory π_U.inverseImage).obj (HomotopyCategory.mk x))
            (simplicialOvercategoryProjection_overcategoryVertex (Edge.id U))))) :
    let uLTop := (etaleSliceLTopEmbedding hX).app (op ⦋0⦌) (sliceBaseOpVertex U)
    let E_U_LTop := pullback (simplicialUndercategoryProjection (SSet.const uLTop : (Δ[0] : SSet.{u + 2}) ⟶ _))
      (etaleSliceLTopEmbedding hX)
    let e₀LTop : E_U_LTop _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.const (undercategoryIdVertex uLTop))
        (SSet.const (sliceBaseOpVertex U))
        (by rw [SSet.const_comp, SSet.const_comp, simplicialUndercategoryProjection_undercategoryIdVertex]))
    IsInitial E_U_LTop e₀LTop := by
  intro uLTop E_U_LTop e₀LTop
  let U' := b_X_inv.app (op ⦋0⦌) U
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let S := sliceBase X
  have := hX.quasicategory_ambient
  have : S.Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    inferInstance
  have := (partAC hX U).2
  have := (partAC hX t₀).2
  have : (catInfinity.lift (partAC hX U)).Quasicategory :=
    (quasicategory_ulift_iff (partAC hX U).1).2 inferInstance
  have : (catInfinity.lift (partAC hX t₀)).Quasicategory :=
    (quasicategory_ulift_iff (partAC hX t₀).1).2 inferInstance
  -- Part A reduction with `x_Q` and `w₀`:
  have hPartA := partA_reduction_with_lift hX U U' hp_U
    (d_U_inv.app (op ⦋0⦌) (overcategoryVertex (Edge.id U))) ho_U δ_U hClass
  rcases hPartA with ⟨f₀, x_Q, hA_imp, hf₀_U, hf₀_xQ, hxQ_proj, hxQ_bot, hxQ_topRight, w₀, hw₀_fst, hw₀_xQ⟩
  -- Part B Step 1 transport with `σ_U`, `H_D`, `K`, `x_D0`, `g₀`:
  have hPartB1 := partB_step1_transport_with_data hX U U' δ_U f₀ hf₀_U w₀ hw₀_fst
  rcases hPartB1 with ⟨σ_U, hσ_U_sec, hs, H_D, hHD_proj, hHD_0, hHD_1, K, hK_proj, hK_d0, hK_1, hRF_G,
      x_D0, g₀, hxD0_snd, hxD0_fst, hσU_xU, hg₀_fst, hg₀_snd, hxD0_rD1, hB1_imp⟩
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
  let d₀_Q : Q_1 ⟶ Q_0 :=
    coefficientRestrictionMap (L.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
  let q_U : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    edgePosetDiagram (SSet.const U' : qcPoint.{u}.1 ⟶ (partAX_qc hX).1)
  let r_UX : simplicialOvercategory q_U ⟶
      simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject (partAX_qc hX))) :=
    simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2))
      (edgePosetDiagram_δ_one (SSet.const U' : qcPoint.{u}.1 ⟶ (partAX_qc hX).1))
  let r_U0 : simplicialOvercategory q_U ⟶
      simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})) :=
    simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2))
      (edgePosetDiagram_δ_zero (SSet.const U' : qcPoint.{u}.1 ⟶ (partAX_qc hX).1))
  let S_U := pullback r_UX (sliceOverXOp hX)
  let P_0_amb := pullback (simplicialOvercategoryProjection
    (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) pAmb
  let u_SU : S_U ⟶ P_0_amb :=
    pullback.lift (pullback.fst r_UX (sliceOverXOp hX) ≫ r_U0)
      (pullback.snd r_UX (sliceOverXOp hX))
      (by
        rw [Category.assoc, simplicialOvercategoryRestrict_projection,
          ← simplicialOvercategoryRestrict_projection (stdSimplex.δ (1 : Fin 2))
            (edgePosetDiagram_δ_one (SSet.const U' : qcPoint.{u}.1 ⟶ (partAX_qc hX).1)),
          ← Category.assoc, pullback.condition, Category.assoc]
        exact congrArg (pullback.snd r_UX (sliceOverXOp hX) ≫ ·) (sliceOverXOp_projection hX))
  let m₀_amb : P_0_amb ⟶ Q_0.left :=
    (classifierOverAmbIso p qcPoint.{u}).hom.left ≫ (classifierCoefficientMap p Z hZ hpZ qcPoint.{u}).left
  let u'_op : S ⟶ P_0_amb := σ_U ≫ u_SU
  let s : S ⟶ Q_0.left := u'_op ≫ m₀_amb
  have hu'_sec : u'_op ≫ pullback.snd _ pAmb = 𝟙 S := by
    dsimp only [u'_op, u_SU]; rw [Category.assoc, pullback.lift_snd, hσ_U_sec]
  -- Part B Step 2a: extract `s₀, ev_G, K_t, Θ, Ψ, H_Ψ` with strict `s₀` formula and `hHΨ_2_iso`!
  have hPartB2a := exists_partB_Theta_Psi_with_s0 hX t₀ ht₀ s hs
  rcases hPartB2a with ⟨s₀, ev_G, K_t, Θ, Ψ, H_Ψ, hs₀_proj, hs₀_cart, hs₀_vert, hevG_proj, hevG_ι₁, hevG_fib,
      hKt0, hKt1, hΘ_proj, hΘ_2, hΘ_0, hΨ_proj, hHΨ_2, hHΨ_0, hHΨ_1, hs₀_eq, hHΨ_2_iso⟩
  -- Part B Step 2: reduces `IsFinal G g₀` to `IsIso (homMk (Edge.mk' (fixedTargetArrowSimplex (Ψ g₀))))`!
  have hPartB2 := partB_step2_isFinal_of_isIso_Psi hX t₀ ht₀ s hs hRF_G s₀ ev_G K_t Θ Ψ H_Ψ
      hs₀_proj hs₀_cart hs₀_vert hevG_proj hevG_ι₁ hevG_fib hKt0 hKt1 hΘ_proj hΘ_2 hΘ_0
      hΨ_proj hHΨ_2 hHΨ_0 hHΨ_1
  rcases hPartB2 with ⟨_, hStep2_final⟩
  refine hA_imp (hB1_imp (hStep2_final g₀ ?_))
  -- Now prove `IsIso (homMk (Edge.mk' (fixedTargetArrowSimplex (Ψ.app (op ⦋0⦌) g₀))))`!
  -- Edge `e_S : ULift.up U ⟶ ULift.up t₀` in `S`:
  let e_S : (Δ[1] : SSet.{u + 2}) ⟶ S := lift (SSet.const (ULift.up U)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ K_t
  have he0 : edgeVertex e_S 0 = ULift.up U := by
    dsimp only [edgeVertex, e_S]
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) ≫
        lift (SSet.const (ULift.up U)) (𝟙 (Δ[1] : SSet.{u + 2})) =
        (SSet.const (ULift.up U) : (Δ[0] : SSet.{u + 2}) ⟶ S) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
    have hEq := congrArg (fun m ↦ SSet.yonedaEquiv (m ≫ K_t)) h0
    rw [Category.assoc, Category.assoc, hKt0, Category.comp_id, SSet.yonedaEquiv_const] at hEq
    exact hEq
  have he1 : edgeVertex e_S 1 = ULift.up t₀ := by
    dsimp only [edgeVertex, e_S]
    have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) ≫
        lift (SSet.const (ULift.up U)) (𝟙 (Δ[1] : SSet.{u + 2})) =
        (SSet.const (ULift.up U) : (Δ[0] : SSet.{u + 2}) ⟶ S) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
    have hEq := congrArg (fun m ↦ SSet.yonedaEquiv (m ≫ K_t)) h1
    rw [Category.assoc, Category.assoc, hKt1, SSet.comp_const, SSet.yonedaEquiv_const] at hEq
    exact hEq
  -- Step 3d-A: square in `Z_U` from `K`!
  let b_U_A : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const (ULift.up U)
  let Z_U_A := (MarkedSSet.coefficientPointPullback b_U_A Z).left.obj
  have : Z_U_A.Quasicategory :=
    MarkedSSet.quasicategory_marked_overPoint _ (MarkedSSet.markedAnodyne.rlp.pullback_snd _ _ hZ)
  let d_U_A : catInfinity.lift (partAC hX U) ⟶ Z_U_A :=
    eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦ catInfinity.lift a.unop)
      (evaluatedLabel_sliceClassifier_ulift hX U).symm) ≫ dFib p Z hZ hpZ (ULift.up U)
  let q_D_A : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    edgePosetDiagram (A := qcPoint.{u}) (B := qcArrow.{u}) (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)
  let P_D_A := pullback (simplicialOvercategoryProjection q_D_A) pAmb
  let e_K_A : (Δ[1] : SSet.{u + 2}) ⟶ pullback Q_1.hom b_U_A :=
    pullback.lift
      (lift (SSet.const x_D0) (SSet.yonedaEquiv.symm coherentIso.hom.edge) ≫ K)
      (stdSimplex.isTerminalObj₀.from _)
      (by rw [Category.assoc, hK_proj, ← Category.assoc, lift_fst, SSet.const_comp, hxD0_snd, SSet.comp_const])
  let d₁ : Q_1 ⟶ Q_0 :=
    coefficientRestrictionMap (L.map (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
  let q₀_xD0_A : (pullback Q_0.hom b_U_A) _⦋0⦌ :=
    SSet.yonedaEquiv ((stdSimplex.δ (1 : Fin 2) ≫ e_K_A) ≫
      vertexFiberMap Q_1.hom Q_0.hom d₁.left (Over.w d₁) b_U_A)
  have hS0_A : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const x_D0) (SSet.yonedaEquiv.symm coherentIso.hom.edge) =
      SSet.const x_D0 ≫ coherentEndpoint P_D_A coherentIso.x₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [coherentEndpoint, SSet.comp_const]; rfl
    · rw [Category.assoc, lift_snd, Category.assoc, coherentEndpoint, lift_snd, SSet.comp_const]
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      exact coherentIso.hom.src_eq
  have heK_fst : e_K_A ≫ pullback.fst Q_1.hom b_U_A =
      lift (SSet.const x_D0) (SSet.yonedaEquiv.symm coherentIso.hom.edge) ≫ K :=
    pullback.lift_fst _ _ _
  have hFin_q0_A : IsFinal Z_U_A (vertexOfQ0Fiber Z hZ (ULift.up U) q₀_xD0_A) :=
    isFinal_q0_of_mem_componentSubcomplex Z hZ _ hs (ULift.up U) q₀_xD0_A g₀ hg₀_fst
      ((congrArg (d₁.left.app (op ⦋0⦌)) hg₀_snd).trans
        (q0_xD0_fst_eq Q_0.hom Q_1.hom d₁.left (Over.w d₁) b_U_A e_K_A K x_D0 heK_fst hS0_A).symm)
  have hStepA_ex :=
    ev_G_g0_square_from_K hX U U' ho_U δ_U d_U_A rfl f₀ x_Q w₀ hf₀_xQ hxQ_proj hxQ_bot hxQ_topRight hw₀_xQ
      σ_U H_D hHD_proj hHD_0 hHD_1 K hK_proj hK_d0 hK_1 x_D0 hxD0_snd hxD0_fst hσU_xU
      hxD0_rD1 e_K_A heK_fst q₀_xD0_A (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm hFin_q0_A
  rcases hStepA_ex with ⟨θ_P, h0_U_A, h2_U_A, u_CA, e_UA, a_g0_Z, e_evG_Z, iso_k0_Z, he_UA_edge, hevG_Z_sq, hStepA⟩
  let ι_G_of : ∀ {A : SSet.{u + 2}} {P : A _⦋0⦌ → Prop}, (componentSubcomplex A P) _⦋0⦌ →
      ((componentSubcomplex A P).toSSet ⟶ A) := fun {_} {P} _ ↦ (componentSubcomplex _ P).ι
  let ι_G := ι_G_of g₀
  have hevG_Z_fst : SSet.yonedaEquiv.symm e_evG_Z.edge ≫ (pullback.fst Z.hom (MarkedSSet.sharp.map b_U_A)).hom =
      lift (SSet.const g₀) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ ev_G :=
    evG_Z_fst_from_square Z hZ s hs _ ι_G g₀ (ULift.up U) hg₀_fst e_K_A
      (by
        have hK0_lhs : (stdSimplex.δ (1 : Fin 2) ≫ e_K_A) ≫ pullback.fst Q_1.hom b_U_A =
            SSet.const ((coherentEndpoint P_D_A coherentIso.x₀ ≫ K).app (op ⦋0⦌) x_D0) := by
          rw [Category.assoc, heK_fst, ← Category.assoc, hS0_A, Category.assoc, SSet.const_comp]
        exact hK0_lhs.trans (congrArg SSet.const hg₀_snd.symm))
      ev_G (hevG_fib (ULift.up U)) (SSet.yonedaEquiv.symm e_evG_Z.edge) hevG_Z_sq
  -- Step 3d-B: 3-simplex square from `σ_U` along `e_S`!
  have hStepB_ex := sigma_U_threeSimplex_square hX U U' t₀ e_S he0 he1 σ_U hσ_U_sec
  rcases hStepB_ex with ⟨θ_σ, h0_U_B, h2_U_B, h0_γ_B, h1_γ_B, h2_γ_B, u_B, a_t0, e_UB, e_γ_B, e_t0,
      he_UB_edge, he_γB_edge, ha_t0_eq, he_t0_iso, hStepB⟩
  -- Bicartesian interval correspondence `M_Z` over `e_S`:
  let pT := Z.hom.hom
  let M_Z := IntervalCorrespondence.ofEdge pT e_S
  have hMZ_cart : IsCartesianFibration M_Z.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback pT e_S) hpL
  have hTar : (uliftArrowIso X).hom ≫ arrowEndpoint S 1 = pT := uliftArrowToS_comp_arrowEndpoint X 1
  have hPbIso : IsPullback (uliftArrowIso X).hom pT (arrowEndpoint S 1) (𝟙 S) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact hTar.symm⟩
  have hCoc_pT : IsCocartesianFibration pT :=
    isCocartesianFibration_of_isPullback hPbIso (isCocartesianFibration_arrowEndpoint_one S)
  have hMZ_coc : IsCocartesianFibration M_Z.projection :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback pT e_S) hCoc_pT
  have : InnerFibration pT := hpL.innerFibration
  have : InnerFibration M_Z.projection := hMZ_cart.innerFibration
  have : InnerFibration (pullback.snd pT (edgeEndpointPoint e_S 0)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback pT _) hpL).innerFibration
  have : InnerFibration (pullback.snd pT (edgeEndpointPoint e_S 1)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback pT _) hpL).innerFibration
  have : M_Z.total.Quasicategory := quasicategory_of_innerFibration M_Z.projection
  have : (pullback pT (edgeEndpointPoint e_S 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd pT (edgeEndpointPoint e_S 0))
  have : (pullback pT (edgeEndpointPoint e_S 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd pT (edgeEndpointPoint e_S 1))
  have : IsIso M_Z.source :=
    inferInstanceAs (IsIso (SimplicialCorrespondence.edgeEndpointFiberIso pT e_S 0).inv)
  have : IsIso M_Z.target :=
    inferInstanceAs (IsIso (SimplicialCorrespondence.edgeEndpointFiberIso pT e_S 1).inv)
  have hKZ_ex := M_Z.exists_isAssociatedLeft hMZ_coc
  rcases hKZ_ex with ⟨f_Z, K_Z, hK_Z⟩
  have hJZ_ex := M_Z.exists_isAssociatedRight_of_isIso_source hMZ_cart
  rcases hJZ_ex with ⟨g_Z, J_Z, hJ_Z⟩
  let adj₂ := IntervalCorrespondence.homotopyAdjunction K_Z hK_Z J_Z hJ_Z
  -- Apply `hTwoSimplex` (`CoefficientPointEvalEdgeEqTwoSimplexProp`) to `γ = e_S ≫ u'_op` and `J_Z`!
  let γ : (Δ[1] : SSet.{u + 2}) ⟶ P_0_amb := e_S ≫ u'_op
  have hγ : γ ≫ pullback.snd _ pAmb = e_S := by
    dsimp only [γ]; rw [Category.assoc, hu'_sec, Category.comp_id]
  have hTwo_ex := hTwoSimplex p Z hZ hpZ e_S J_Z hJ_Z γ hγ
  rcases hTwo_ex with ⟨θ_F, h0_γ_2s, h1_γ_2s, h2_γ_2s, y₀_2s, y₁_2s, e_γ_2s, e_M_2s,
      he_γ2s_edge, hy₁_eq, heM_2s_eq, hγM_eq⟩
  -- Common names for `eAmb, C₀, C₁, F, d₀, d₁`:
  let eAmb := e_S ≫ pAmb
  let C₀ := ambientOppositeEdgeSource eAmb
  let C₁ := ambientOppositeEdgeTarget eAmb
  let F := ambientOppositeEdgeFunctor eAmb
  have hC₀ : C₀ = partAC hX U := by
    dsimp only [C₀, ambientOppositeEdgeSource, eAmb]
    have hEq : edgeEndpointPoint (e_S ≫ pAmb) 0 = SSet.const (ULift.up U) ≫ pAmb := by
      dsimp only [edgeEndpointPoint]; rw [SSet.const_comp, ← he0]; rfl
    rw [hEq, SSet.const_comp, pAmb_app_ulift hX U, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  have hC₁ : C₁ = partAC hX t₀ := by
    dsimp only [C₁, ambientOppositeEdgeTarget, eAmb]
    have hEq : edgeEndpointPoint (e_S ≫ pAmb) 1 = SSet.const (ULift.up t₀) ≫ pAmb := by
      dsimp only [edgeEndpointPoint]; rw [SSet.const_comp, ← he1]; rfl
    rw [hEq, SSet.const_comp, pAmb_app_ulift hX t₀, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  have : C₀.1.Quasicategory := C₀.2
  have : C₁.1.Quasicategory := C₁.2
  have : (catInfinity.lift C₀).Quasicategory := (quasicategory_ulift_iff C₀.1).2 inferInstance
  have : (catInfinity.lift C₁).Quasicategory := (quasicategory_ulift_iff C₁.1).2 inferInstance
  let d₀_fib : catInfinity.lift C₀ ⟶ pullback pT (edgeEndpointPoint e_S 0) :=
    eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦ catInfinity.lift a.unop)
      (evaluatedLabel_edgeVertex p e_S 0).symm) ≫ dFibEdge p Z hZ hpZ e_S 0
  let d₁_fib : catInfinity.lift C₁ ⟶ pullback pT (edgeEndpointPoint e_S 1) :=
    eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦ catInfinity.lift a.unop)
      (evaluatedLabel_edgeVertex p e_S 1).symm) ≫ dFibEdge p Z hZ hpZ e_S 1
  let γ_M : (Δ[1] : SSet.{u + 2}) ⟶ M_Z.total :=
    pullback.lift (γ ≫ (coefficientPointEval p Z hZ hpZ).hom) (𝟙 _)
      ((Category.assoc γ (coefficientPointEval p Z hZ hpZ).hom pT).trans
        ((congrArg (γ ≫ ·) (coefficientPointEval_over p Z hZ hpZ)).trans
          (hγ.trans (Category.id_comp e_S).symm)))
  have hs₀_eval : s₀ = u'_op ≫ (coefficientPointEval p Z hZ hpZ).hom :=
    s0_eq_u_comp_coefficientPointEval p Z hZ hpZ u'_op hu'_sec s hs rfl s₀ hs₀_eq
  have hγM_fst : γ_M ≫ pullback.fst pT e_S = e_S ≫ s₀ :=
    (pullback.lift_fst _ _ _).trans ((Category.assoc e_S u'_op _).trans (congrArg (e_S ≫ ·) hs₀_eval.symm))
  -- Push `e_evG_Z` from `Z_U_A` into `pullback pT (edgeEndpointPoint e_S 0)`!
  let eZ_U : Z_U_A ≅ pullback pT b_U_A :=
    PreservesPullback.iso MarkedSSet.forget Z.hom (MarkedSSet.sharp.map b_U_A)
  have hbU_eq : b_U_A = edgeEndpointPoint e_S 0 := congrArg SSet.const he0.symm
  let ePb0 : pullback pT b_U_A ≅ pullback pT (edgeEndpointPoint e_S 0) :=
    eqToIso (by rw [hbU_eq])
  let isoZ0 : Z_U_A ≅ pullback pT (edgeEndpointPoint e_S 0) := eZ_U ≪≫ ePb0
  have hisoZ0_fst : isoZ0.hom ≫ pullback.fst pT (edgeEndpointPoint e_S 0) =
      (pullback.fst Z.hom (MarkedSSet.sharp.map b_U_A)).hom := by
    have key : ∀ {b' : (Δ[0] : SSet.{u + 2}) ⟶ S} (hb : b_U_A = b'),
        (eZ_U ≪≫ eqToIso (by rw [hb] : pullback pT b_U_A = pullback pT b')).hom ≫ pullback.fst pT b' =
          (pullback.fst Z.hom (MarkedSSet.sharp.map b_U_A)).hom := by
      rintro _ rfl; simp only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id]
      exact PreservesPullback.iso_hom_fst MarkedSSet.forget Z.hom (MarkedSSet.sharp.map b_U_A)
    exact key hbU_eq
  let e_evG_fib := e_evG_Z.map isoZ0.hom
  -- Compare `d_U_A ≫ isoZ0.hom` with `eqToHom ... ≫ d₀_fib`:
  have hdU_eq_d0 : d_U_A ≫ isoZ0.hom = eqToHom (congrArg catInfinity.lift hC₀.symm) ≫ d₀_fib := by
    have key : ∀ {v : S _⦋0⦌} (hv : v = ULift.up U)
        {C' : SmallQuasicategory.{u + 1}} (hC' : C' = partAC hX U)
        (hEv : evaluatedLabel p v = op C'),
        eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦ catInfinity.lift a.unop)
            (evaluatedLabel_sliceClassifier_ulift hX U).symm) ≫
          dFib p Z hZ hpZ (ULift.up U) ≫
          (PreservesPullback.iso MarkedSSet.forget Z.hom (MarkedSSet.sharp.map (SSet.const (ULift.up U))) ≪≫
            eqToIso (by rw [hv] : pullback pT (SSet.const (ULift.up U)) = pullback pT (SSet.const v))).hom =
        eqToHom (congrArg catInfinity.lift hC'.symm) ≫
          eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦ catInfinity.lift a.unop) hEv.symm) ≫
          dFib p Z hZ hpZ v ≫
          (PreservesPullback.iso MarkedSSet.forget Z.hom (MarkedSSet.sharp.map (SSet.const v))).hom := by
      rintro _ rfl _ rfl hEv
      simp only [eqToIso_refl, Iso.trans_hom, Iso.refl_hom, Category.comp_id, eqToHom_refl,
        Category.id_comp]
    exact key he0 hC₀ (evaluatedLabel_edgeVertex p e_S 0)
  -- Compare `e_UA`, `e_UB`, `e_γ_B`, `e_γ_2s` across `hC₀`!
  have he_U_same : (eqToHom (congrArg catInfinity.lift hC₀.symm)).app (op ⦋1⦌) e_UA.edge = e_UB.edge := by
    rw [he_UA_edge, he_UB_edge]
    have key : ∀ (τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
        {D : SmallQuasicategory.{u + 1}} (hD : D = partAC hX U)
        (h0a : (SSet.yonedaEquiv τ).obj (thickObj 2 0) = qcPoint.{u})
        (h2a : (SSet.yonedaEquiv τ).obj (thickObj 2 2) = partAC hX U)
        (h0b : (SSet.yonedaEquiv τ).obj (thickObj 2 0) = qcPoint.{u})
        (h2b : (SSet.yonedaEquiv τ).obj (thickObj 2 2) = D),
        (eqToHom (congrArg catInfinity.lift hD.symm)).app (op ⦋1⦌)
          ((evalPointHom (partAC hX U)).app (op ⦋1⦌) (twoSimplexHomEdge1 τ h0a h2a)) =
        (evalPointHom D).app (op ⦋1⦌) (twoSimplexHomEdge1 τ h0b h2b) := by
      rintro τ _ rfl _ _ _ _; simp
    exact key _ hC₀ h0_U_A h2_U_A h0_U_B h2_U_B
  have he_γ_same : e_γ_B.edge = e_γ_2s.edge := by
    rw [he_γB_edge, he_γ2s_edge]
  -- Strict vertex identities: `u_B = y₀_2s` AND `a_t0 = y₁_2s`!
  have hu_AB : (eqToHom (congrArg catInfinity.lift hC₀.symm)).app (op ⦋0⦌) u_CA = u_B :=
    (e_UA.map (eqToHom (congrArg catInfinity.lift hC₀.symm))).src_eq.symm.trans
      ((congrArg ((catInfinity.lift C₀).δ (1 : Fin 2)) he_U_same).trans e_UB.src_eq)
  have hu_B2s : u_B = y₀_2s :=
    e_γ_B.src_eq.symm.trans ((congrArg ((catInfinity.lift C₀).δ (1 : Fin 2)) he_γ_same).trans e_γ_2s.src_eq)
  have hat0_eq_y1 : a_t0 = y₁_2s := ha_t0_eq.trans hy₁_eq.symm
  let e_total_src : (pullback pT (edgeEndpointPoint e_S 0)) _⦋0⦌ := isoZ0.hom.app (op ⦋0⦌) a_g0_Z
  have hEvG_tgt : isoZ0.hom.app (op ⦋0⦌) (d_U_A.app (op ⦋0⦌) u_CA) =
      d₀_fib.app (op ⦋0⦌) y₀_2s := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hdU_eq_d0 (op ⦋0⦌)) u_CA
    exact h1.trans (congrArg (d₀_fib.app (op ⦋0⦌)) (hu_AB.trans hu_B2s))
  let e_evG_0 : Edge e_total_src (d₀_fib.app (op ⦋0⦌) y₀_2s) :=
    ⟨e_evG_fib.edge, e_evG_fib.src_eq, e_evG_fib.tgt_eq.trans hEvG_tgt⟩
  have he_evG_0_hom : homMk e_evG_0 =
      (mapHomotopyCategory isoZ0.hom).map (homMk e_evG_Z) ≫
      eqToHom (congrArg HomotopyCategory.mk hEvG_tgt) := by
    have key : ∀ {x y₁ y₂ : (pullback pT (edgeEndpointPoint e_S 0)) _⦋0⦌} (hy : y₁ = y₂)
        (f₁ : Edge x y₁) (f₂ : Edge x y₂), f₁.edge = f₂.edge →
        homMk f₂ = homMk f₁ ≫ eqToHom (congrArg HomotopyCategory.mk hy) := by
      rintro _ _ _ rfl f₁ f₂ h; simp only [eqToHom_refl, Category.comp_id]; exact congrArg homMk (Edge.ext h.symm)
    exact key hEvG_tgt e_evG_fib e_evG_0 rfl
  have he_total_ex := exists_e_total_of_thetaF (L.map F) d₀_fib d₁_fib g_Z θ_F e_evG_0 e_γ_2s
  rcases he_total_ex with ⟨e_total, he_total⟩
  have hM_eq : (mapHomotopyCategory M_Z.sourceInclusion).map (homMk e_evG_0) ≫ homMk e_M_2s =
      (mapHomotopyCategory M_Z.sourceInclusion).map (homMk e_total) ≫
      homMk (J_Z.edge (d₁_fib.app (op ⦋0⦌) y₁_2s)) :=
    (congrArg ((mapHomotopyCategory M_Z.sourceInclusion).map (homMk e_evG_0) ≫ ·) hγM_eq).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ homMk (J_Z.edge (d₁_fib.app (op ⦋0⦌) y₁_2s)))
          (((mapHomotopyCategory M_Z.sourceInclusion).map_comp _ _).symm.trans
            (congrArg (mapHomotopyCategory M_Z.sourceInclusion).map he_total.symm))))
  have d₀_cat : categoricalEquivalences d₀_fib := by
    dsimp only [d₀_fib, dFibEdge]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_dFib p Z hZ hpZ (edgeVertex e_S 0))
        (categoricalEquivalences.of_isIso _))
  have d₁_cat : categoricalEquivalences d₁_fib := by
    dsimp only [d₁_fib, dFibEdge]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_dFib p Z hZ hpZ (edgeVertex e_S 1))
        (categoricalEquivalences.of_isIso _))
  have hp_t0'_cat : categoricalEquivalences (partAp hX t₀ ≫ eqToHom (congrArg Subtype.val hC₁.symm)) :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_partAp_of_isFinal hX ht₀)
      (categoricalEquivalences.of_isIso _)
  have hAdjIso : IsIso ((adj₂.homEquiv (HomotopyCategory.mk e_total_src)
        (HomotopyCategory.mk (d₁_fib.app (op ⦋0⦌) y₁_2s))).symm (homMk e_total)) :=
    step3d_adjunction_iso_from_squares U b_X_inv hb_X_inv (partAC hX U) C₀ C₁ hC₀
      (partAp hX U) (partAp hX t₀ ≫ eqToHom (congrArg Subtype.val hC₁.symm)) hp_t0'_cat F
      Z_U_A (pullback pT (edgeEndpointPoint e_S 0)) (pullback pT (edgeEndpointPoint e_S 1))
      isoZ0 d_U_A d₀_fib d₀_cat d₁_fib d₁_cat hdU_eq_d0 g_Z f_Z adj₂
      d_U_inv hd_U_inv π_U adj₁ K_nat δ_U hUnit_eq θ_P θ_σ θ_F
      u_CA u_B y₀_2s a_t0 y₁_2s a_g0_Z e_UA e_UB e_γ_B e_γ_2s e_t0 he_t0_iso
      e_evG_Z iso_k0_Z e_evG_0 e_total he_U_same he_γ_same hu_AB hu_B2s hat0_eq_y1
      hEvG_tgt he_evG_0_hom hStepA hStepB he_total
  exact isIso_psi_from_theta_H_Psi hX U t₀ ht₀ e_S he0 he1 K_t rfl s₀ γ_M hγM_fst
    (pullback.lift_snd _ _ _) (ι_G ≫ pullback.fst s d₀_Q.left) g₀ hg₀_fst ev_G Θ _ Ψ H_Ψ
    hΘ_proj hΘ_2 hΘ_0 hHΨ_0 hHΨ_1 (hHΨ_2_iso g₀) K_Z hK_Z J_Z hJ_Z
    isoZ0 (pullback.fst Z.hom (MarkedSSet.sharp.map b_U_A)).hom hisoZ0_fst e_evG_Z hevG_Z_fst
    e_evG_0 rfl e_M_2s heM_2s_eq e_total hM_eq hAdjIso

end Step3dAssembly

/-! ### Section 7d-7: Full Faithfulness of `etaleSliceLTopEmbedding` and `etaleSliceFunctor` -/

section FinalAssembly

/-- Right-cancellation of full faithfulness: if `g` and `f ≫ g` are fully faithful, so is `f`. -/
private theorem isFullyFaithful_of_comp_right {C D E : SSet.{v}} {f : C ⟶ D} {g : D ⟶ E}
    (hg : SimplicialMap.IsFullyFaithful g) (hfg : SimplicialMap.IsFullyFaithful (f ≫ g)) :
    SimplicialMap.IsFullyFaithful f := by
  rw [SimplicialMap.isFullyFaithful_iff_geometric] at hg hfg ⊢
  rw [coherentRealization.map_comp f g] at hfg
  intro x y
  have hcomp :
      (simplicialGeometricHomotopyFunctor (coherentRealization.map f)).map x y ≫
        (simplicialGeometricHomotopyFunctor (coherentRealization.map g)).map
          ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).obj x)
          ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).obj y) =
      (simplicialGeometricHomotopyFunctor
        (coherentRealization.map f ≫ coherentRealization.map g)).map x y :=
    (Functor.map_comp toSimplicialGeometricHomotopyCategory _ _).symm
  have : IsIso ((simplicialGeometricHomotopyFunctor (coherentRealization.map g)).map
      ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).obj x)
      ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).obj y)) :=
    hg _ _
  have : IsIso ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).map x y ≫
      (simplicialGeometricHomotopyFunctor (coherentRealization.map g)).map
        ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).obj x)
        ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).obj y)) :=
    hcomp ▸ hfg x y
  exact IsIso.of_isIso_comp_right
    ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).map x y)
    ((simplicialGeometricHomotopyFunctor (coherentRealization.map g)).map
      ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).obj x)
      ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).obj y))

private theorem isFullyFaithful_comp_local {A B C : SSet.{v}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  intro x y
  change IsIso ((simplicialGeometricHomotopyFunctor (coherentRealization.map (f ≫ g))).map x y)
  rw [coherentRealization.map_comp]
  have hcomp : (simplicialGeometricHomotopyFunctor (coherentRealization.map f)).map x y ≫
      (simplicialGeometricHomotopyFunctor (coherentRealization.map g)).map
        ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).obj x)
        ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).obj y) =
      (simplicialGeometricHomotopyFunctor
        (coherentRealization.map f ≫ coherentRealization.map g)).map x y :=
    (Functor.map_comp toSimplicialGeometricHomotopyCategory _ _).symm
  rw [← hcomp]
  have : IsIso ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).map x y) := hf x y
  have : IsIso ((simplicialGeometricHomotopyFunctor (coherentRealization.map g)).map
      ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).obj x)
      ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).obj y)) := hg _ _
  infer_instance

private theorem isFullyFaithful_of_isIso_local {A B : SSet.{v}} (f : A ⟶ B) [IsIso f] :
    SimplicialMap.IsFullyFaithful f := by
  intro x y
  let e : coherentRealization.obj A ≅ coherentRealization.obj B :=
    coherentRealization.mapIso (asIso f)
  have hObjA (z : (coherentRealization.obj A).1) : e.inv.obj (e.hom.obj z) = z :=
    congrArg (fun F : coherentRealization.obj A ⟶ coherentRealization.obj A ↦ F.obj z) e.hom_inv_id
  have h1 : ∀ {F : coherentRealization.obj A ⟶ coherentRealization.obj A} (hF : F = 𝟙 _),
      F.map x y ≫ eqToHom (by rw [hF]; rfl) = 𝟙 (x ⟶[SSet.{v}] y) := by
    rintro _ rfl; simp only [eqToHom_refl, Category.comp_id]; rfl
  have h2 : ∀ {G : coherentRealization.obj B ⟶ coherentRealization.obj B} (hG : G = 𝟙 _),
      G.map (e.hom.obj x) (e.hom.obj y) ≫ eqToHom (by rw [hG]; rfl) =
        𝟙 (e.hom.obj x ⟶[SSet.{v}] e.hom.obj y) := by
    rintro _ rfl; simp only [eqToHom_refl, Category.comp_id]; rfl
  have : IsIso (e.hom.map x y) := by
    refine ⟨⟨e.inv.map (e.hom.obj x) (e.hom.obj y) ≫ eqToHom (by rw [hObjA x, hObjA y]), ?_, ?_⟩⟩
    · rw [← Category.assoc]
      exact h1 e.hom_inv_id
    · have hCast : ∀ {x' y' : (coherentRealization.obj A).1} (hx : x' = x) (hy : y' = y),
          eqToHom (by rw [hx, hy]) ≫ e.hom.map x y =
          e.hom.map x' y' ≫ eqToHom (by rw [hx, hy]) := by
        rintro _ _ rfl rfl; simp
      rw [Category.assoc, hCast (hObjA x) (hObjA y), ← Category.assoc]
      exact h2 e.inv_hom_id
  change IsIso (simplicialGeometricWeakEquivalences.Q.map (e.hom.map x y))
  infer_instance

/-- `simplicialUndercategoryChange` maps `undercategoryIdVertex u` to `undercategoryIdVertex (F u)`. -/
private theorem simplicialUndercategoryChange_undercategoryIdVertex {C D : SSet.{v}}
    (F : C ⟶ D) (u : C _⦋0⦌) :
    (simplicialUndercategoryChange (SSet.const u) (𝟙 (Δ[0] : SSet.{v})) F
      (by rw [Category.id_comp, SSet.const_comp])).app (op ⦋0⦌) (undercategoryIdVertex u) =
      undercategoryIdVertex (F.app (op ⦋0⦌) u) := by
  apply SSet.yonedaEquiv.symm.injective
  apply (simplicialUndercategoryHomEquiv _ (Δ[0] : SSet.{v})).injective
  apply Subtype.ext
  rw [← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryHomEquiv_change]
  have hId (S : SSet.{v}) (x : S _⦋0⦌) :
      (simplicialUndercategoryHomEquiv (SSet.const x) (Δ[0] : SSet.{v})
        (SSet.yonedaEquiv.symm (undercategoryIdVertex x))).val = SSet.const x := by
    have h1 := simplicialUndercategoryHomEquiv_stdSimplex_right (SSet.const x) ⦋0⦌
      (SSet.yonedaEquiv.symm (undercategoryIdVertex x))
    rw [Equiv.apply_symm_apply] at h1
    refine h1.trans ((simplicialUndercategoryIsoShared_hom_app_right (SSet.const x) (op ⦋0⦌)
      (undercategoryIdVertex x)).symm.trans ?_)
    dsimp only [undercategoryIdVertex]
    rw [show (simplicialUndercategoryIsoShared (SSet.const x)).hom.app (op ⦋0⦌)
        ((simplicialUndercategoryIsoShared (SSet.const x)).inv.app (op ⦋0⦌) (pointUndercategoryIdentity x)) =
        pointUndercategoryIdentity x from
      ConcreteCategory.congr_hom (NatTrans.congr_app (simplicialUndercategoryIsoShared (SSet.const x)).inv_hom_id (op ⦋0⦌)) _]
    rfl
  rw [hId C u, hId D (F.app (op ⦋0⦌) u), SSet.const_comp, SSet.comp_const]

/-- **Full faithfulness of `etaleSliceLTopEmbedding hX : Xᵒᵖ ⟶ (LTop)_{X/}`**, conditional only
on `CoefficientPointEvalEdgeEqTwoSimplexProp.{u}`. -/
theorem isFullyFaithful_etaleSliceLTopEmbedding_of_twoSimplex
    (hTwoSimplex : CoefficientPointEvalEdgeEqTwoSimplexProp.{u})
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialMap.IsFullyFaithful (etaleSliceLTopEmbedding hX) := by
  have := hX.quasicategory_ambient
  have : (sliceBase X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : (sliceBase X).op.Quasicategory := quasicategory_op
  have : (simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hX)) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))).Quasicategory :=
    quasicategory_simplicialUndercategory _
  obtain ⟨t₀, ht₀⟩ := hX.connectivityAmbient.exists_isFinal
  obtain ⟨_, b_X_inv, _, hb_X_inv, _, _, hTwisted⟩ := exists_twistedSectionClassifying_with_adj hX
  refine isFullyFaithful_of_isInitial_undercategoryPullback (etaleSliceLTopEmbedding hX) fun u ↦ ?_
  let U : X _⦋0⦌ := (opObjEquiv u).down
  have hu : u = sliceBaseOpVertex U := by
    dsimp only [sliceBaseOpVertex, U]; exact (Equiv.symm_apply_apply opObjEquiv u).symm
  obtain ⟨hp_U, d_U_inv, hd_U_inv, π_U, adj₁, K_nat, ho_U, δ_U, hClass, hUnit_eq⟩ := hTwisted U
  have hInitU := isInitial_E_U_LTop_of_twoSimplex hTwoSimplex hX b_X_inv hb_X_inv t₀ ht₀ U
    hp_U d_U_inv hd_U_inv π_U adj₁ K_nat ho_U δ_U hClass hUnit_eq
  have hVertEq :
      (pullback.lift
        (simplicialUndercategoryChange (SSet.const (sliceBaseOpVertex U)) (𝟙 (Δ[0] : SSet.{u + 2}))
          (etaleSliceLTopEmbedding hX) (by rw [Category.id_comp, SSet.const_comp]))
        (simplicialUndercategoryProjection _)
        (simplicialUndercategoryChange_projection _ _ _ _)).app (op ⦋0⦌)
        (undercategoryIdVertex (sliceBaseOpVertex U)) =
      SSet.yonedaEquiv (pullback.lift
        (SSet.const (undercategoryIdVertex ((etaleSliceLTopEmbedding hX).app (op ⦋0⦌) (sliceBaseOpVertex U))))
        (SSet.const (sliceBaseOpVertex U))
        (by rw [SSet.const_comp, SSet.const_comp, simplicialUndercategoryProjection_undercategoryIdVertex])) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, SSet.const_comp]
      exact congrArg SSet.const (simplicialUndercategoryChange_undercategoryIdVertex
        (etaleSliceLTopEmbedding hX) (sliceBaseOpVertex U))
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, SSet.const_comp,
        simplicialUndercategoryProjection_undercategoryIdVertex]
  rw [hu]
  dsimp only
  rw [hVertEq]
  exact hInitU

/-- **Full faithfulness of `etaleSliceFunctor hX : Xᵒᵖ ⟶ (lTopEt)_{X/}` (HTT Remark 6.3.5.10)**,
conditional only on `CoefficientPointEvalEdgeEqTwoSimplexProp.{u}`. -/
theorem isFullyFaithful_etaleSliceFunctor_of_twoSimplex
    (hTwoSimplex : CoefficientPointEvalEdgeEqTwoSimplexProp.{u})
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialMap.IsFullyFaithful (etaleSliceFunctor hX) := by
  have : (simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hX)) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have hEmb := isFullyFaithful_etaleSliceLTopEmbedding_of_twoSimplex hTwoSimplex hX
  have hIncl : SimplicialMap.IsFullyFaithful (etaleUndercategoryInclusion hX) := by
    rw [← etaleUndercategoryIsoFullSub_hom_ι hX]
    exact isFullyFaithful_comp_local (isFullyFaithful_of_isIso_local (etaleUndercategoryIsoFullSub hX).hom)
      (isFullyFaithful_fullSubcategory_ι (IsEtaleUnderVertex hX))
  exact isFullyFaithful_of_comp_right hIncl hEmb

end FinalAssembly

end

end HigherToposTheory.EtaleSliceFullFaithfulness
