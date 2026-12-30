module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep4d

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

/-! ### Section 7d-5: Slice classifying data with homotopy adjunction & unit compatibility -/

section SliceDataWithAdjunction

set_option maxHeartbeats 1600000 in
/-- Variant of `exists_twistedSectionClassifying_etaleSliceFunctor` (`Base`)
that also exposes the homotopy adjunction `adj₁ : Ho(X_{/U}) ⇄ Ho(X)`, the equivalence
`d_U_inv : X_{/U} ⟶ C_U`, the natural isomorphism `K_nat : Ho(b_X_inv ≫ p_U) ≅ Ho(π_U* ≫ d_U_inv)`,
and the unit compatibility equation for `δ_U`. -/
private theorem exists_twistedSectionClassifying_with_adj {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ (b_X b_X_inv : X ⟶ X),
      categoricalEquivalences b_X ∧ categoricalEquivalences b_X_inv ∧
      AreHomotopic (b_X_inv ≫ b_X) (𝟙 X) ∧ AreHomotopic (b_X ≫ b_X_inv) (𝟙 X) ∧
      ∀ U : X _⦋0⦌,
        let U' := b_X_inv.app (op ⦋0⦌) U
        let C_U := partAC hX U
        let p_U := partAp hX U
        ∃ (hp_U : IsInverseImageFunctor p_U)
          (d_U_inv : simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶ C_U.1),
          categoricalEquivalences d_U_inv ∧
          ∃ (π_U : GeometricMorphism.{u, u + 1}
            (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
          (adj₁ : mapHomotopyCategory (simplicialOvercategoryProjection
              (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) ⊣
            mapHomotopyCategory π_U.inverseImage)
          (K_nat : mapHomotopyCategory (b_X_inv ≫ p_U) ≅
            mapHomotopyCategory (π_U.inverseImage ≫ d_U_inv))
          (ho_U : IsFinal C_U.1 (d_U_inv.app (op ⦋0⦌) (overcategoryVertex (Edge.id U))))
          (δ_U : Edge (d_U_inv.app (op ⦋0⦌) (overcategoryVertex (Edge.id U)))
            (p_U.app (op ⦋0⦌) U')),
          (∀ Z : LTopStrict.{u},
            categoricalEquivalences (lTopSectionEvaluation (X := LTopStrict.of hX)
              (A := LTopStrict.of (partAC_isInfinityTopos hX U)) hp_U δ_U ho_U Z)) ∧
          homMk δ_U ≫ K_nat.hom.app (HomotopyCategory.mk U) =
            (mapHomotopyCategory d_U_inv).map
              (adj₁.unit.app (HomotopyCategory.mk (overcategoryVertex (Edge.id U))) ≫
                eqToHom (congrArg (fun x ↦ (mapHomotopyCategory π_U.inverseImage).obj (HomotopyCategory.mk x))
                  (simplicialOvercategoryProjection_overcategoryVertex (Edge.id U)))) := by
  have := hX.quasicategory_ambient
  obtain ⟨b_X, hb_X, hSlice⟩ := exists_globalSliceIdentification_etaleSliceFunctor hX
  obtain ⟨b_X_inv, hb_X_inv, hb1, hb2⟩ := exists_homotopyInverse' hb_X
  have hb_inv_L : IsInverseImageFunctor b_X_inv :=
    isInverseImageFunctor_of_categoricalEquivalences_local hX hb_X_inv
  refine ⟨b_X, b_X_inv, hb_X, hb_X_inv, hb2, hb1, fun U ↦ ?_⟩
  dsimp only
  let U' := b_X_inv.app (op ⦋0⦌) U
  let C_U := partAC hX U
  have hC_U : IsInfinityTopos.{u, u + 1} C_U.1 := partAC_isInfinityTopos hX U
  have := C_U.2
  let p_U := partAp hX U
  let vU := (etaleSliceFunctor hX).app (op ⦋0⦌) (sliceBaseOpVertex U)
  let eL_U := (undercategoryVertexEdge (etaleVertex hX) vU).map EtaleSliceFunctor.lTopEt.{u}.ι
  have hDomU : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) eL_U.edge.1)).1 = X := by
    have h1 : (largeCatInfinity.{u}).δ (1 : Fin 2) eL_U.edge.1 = (lTopVertex (LTopStrict.of hX)).1 :=
      congrArg Subtype.val eL_U.src_eq
    exact congrArg Subtype.val ((congrArg catInfinity.vertexEquiv h1).trans
      (vertexEquiv_lTopVertex (LTopStrict.of hX)))
  have hCodU : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) eL_U.edge.1)).1 = C_U.1 := by
    have hpU : (simplicialUndercategoryProjection _).app (op ⦋0⦌) vU =
        (sliceClassifier hX).app (op ⦋0⦌) (sliceBaseOpVertex U) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (etaleSliceFunctor_comp_projection hX) (op ⦋0⦌)) _
    have h1 : (largeCatInfinity.{u}).δ (0 : Fin 2) eL_U.edge.1 =
        ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app (op ⦋0⦌) (sliceBaseOpVertex U)) :=
      congrArg (fun z ↦ z.1.1) ((undercategoryVertexEdge (etaleVertex hX) vU).tgt_eq.trans hpU)
    exact congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) h1
  have hp_U : IsInverseImageFunctor p_U := by
    have hEt : IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeInverseImage eL_U) :=
      (EtaleSliceFunctor.edge_mem_lTopEt_iff eL_U).1 (undercategoryVertexEdge (etaleVertex hX) vU).edge.2
    obtain ⟨φ, hφ_eq, -⟩ := hEt
    have hInvRaw : IsInverseImageFunctor (lTopEdgeInverseImage eL_U) :=
      hφ_eq.symm ▸ IsInverseImageFunctor.of_geometricMorphism φ
    have key : ∀ {A B : SSet.{u + 1}} (hA : A = X) (hB : B = C_U.1) (f : A ⟶ B),
        IsInverseImageFunctor f → IsInverseImageFunctor (eqToHom hA.symm ≫ f ≫ eqToHom hB) := by
      rintro A B rfl rfl f hf; simpa using hf
    exact key hDomU hCodU (lTopEdgeInverseImage eL_U) hInvRaw
  obtain ⟨d_U, π_U, hd_U, hπ_U, hComm⟩ := hSlice U
  have hSl : IsInfinityTopos.{u, u + 1} (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    π_U.sourceTopos
  have := hSl.quasicategory_ambient
  obtain ⟨d_U_inv, hd_U_inv, hd1, hd2⟩ := exists_homotopyInverse' hd_U
  have hd_inv_L : IsInverseImageFunctor d_U_inv :=
    isInverseImageFunctor_of_categoricalEquivalences_local hSl hd_U_inv
  have hEq : AreHomotopic (b_X_inv ≫ p_U) (π_U.inverseImage ≫ d_U_inv) := by
    have h1 : AreHomotopic (b_X_inv ≫ p_U) ((b_X_inv ≫ p_U) ≫ (d_U ≫ d_U_inv)) := by
      have h := hd1.symm.comp_left (b_X_inv ≫ p_U)
      rwa [Category.comp_id] at h
    have h2 : AreHomotopic ((b_X_inv ≫ p_U) ≫ (d_U ≫ d_U_inv))
        ((b_X_inv ≫ b_X) ≫ (π_U.inverseImage ≫ d_U_inv)) := by
      have hA := (hComm.comp_left b_X_inv).comp_right d_U_inv
      simpa only [p_U, partAp, Category.assoc] using hA
    have h3 : AreHomotopic ((b_X_inv ≫ b_X) ≫ (π_U.inverseImage ≫ d_U_inv))
        (π_U.inverseImage ≫ d_U_inv) := by
      have h := hb2.comp_right (π_U.inverseImage ≫ d_U_inv)
      rwa [Category.id_comp] at h
    exact h1.trans (h2.trans h3)
  obtain ⟨Hcoh, hH0, hH1⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hEq)
  obtain ⟨K, hK0, hK1, hKIso⟩ := exists_edge_of_coherentCylinder_app Hcoh hH0 hH1
  -- Extract homotopy adjunction + unit `η_U` from `hπ_U` via `CartesianIntervalCorrespondence.correspondence`!
  obtain ⟨K_U, hK_U⟩ := (isQuasicategoryLeftAdjoint_iff_isAssociatedLeft_correspondence _ _).1 hπ_U
  let M_U := CartesianIntervalCorrespondence.correspondence π_U.inverseImage
  have hMU_cart : IsCartesianFibration M_U.projection :=
    CartesianIntervalCorrespondence.isCartesianFibration_correspondence π_U.inverseImage
  have : InnerFibration M_U.projection := hMU_cart.innerFibration
  have : M_U.total.Quasicategory := quasicategory_of_innerFibration M_U.projection
  let J_U := CartesianIntervalCorrespondence.associatedRightCylinder π_U.inverseImage
  have hJ_U := CartesianIntervalCorrespondence.associatedRightCylinder_edge_isCartesian π_U.inverseImage
  let adj₁ := IntervalCorrespondence.homotopyAdjunction K_U hK_U J_U hJ_U
  obtain ⟨η_U, hη_U, hη_adj⟩ :=
    IntervalCorrespondence.exists_isUnit_homotopyAdjunction K_U hK_U J_U hJ_U hMU_cart
  let α_U := sliceUnitSection η_U
  let o_U : C_U.1 _⦋0⦌ := d_U_inv.app (op ⦋0⦌) (overcategoryVertex (Edge.id U))
  have ho_U : IsFinal C_U.1 o_U := hd_inv_L.isFinal (isFinal_overcategoryVertex_id U)
  let K_hom : SSet.Homotopy (b_X_inv ≫ p_U) (π_U.inverseImage ≫ d_U_inv) :=
    simplicialHomotopyOfCylinder K hK0 hK1
  have hK_hom_iso : ∀ a : X _⦋0⦌,
      IsIso (homMk (Edge.ofSimplicialObjectHomotopy K_hom.toSimplicialObjectHomotopy a)) := by
    intro a
    refine isIso_homMk_of_edge_eq _ _ ?_ (hKIso a)
    exact SSet.yonedaEquiv.symm.injective
      ((Equiv.symm_apply_apply SSet.yonedaEquiv _).trans (homEdge_yoneda K_hom a).symm)
  let K_nat : mapHomotopyCategory (b_X_inv ≫ p_U) ≅
      mapHomotopyCategory (π_U.inverseImage ≫ d_U_inv) :=
    natIso_of_homotopy K_hom hK_hom_iso
  let hU : Edge (p_U.app (op ⦋0⦌) U') (d_U_inv.app (op ⦋0⦌) (π_U.inverseImage.app (op ⦋0⦌) U)) :=
    Edge.mk (SSet.yonedaEquiv (lift (SSet.const U) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K))
      (by
        rw [delta_yonedaEquiv_local, ← Category.assoc]
        have hpt : stdSimplex.δ (1 : Fin 2) ≫
            lift (SSet.const U) (𝟙 (Δ[1] : SSet.{u + 1})) = SSet.const U ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.ι₀, SSet.comp_const]
          · simp [SSet.ι₀]; apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
            apply stdSimplex.obj₀Equiv.injective; rfl
        rw [hpt, Category.assoc, hK0, SSet.const_comp, SSet.yonedaEquiv_const]; rfl)
      (by
        rw [delta_yonedaEquiv_local, ← Category.assoc]
        have hpt : stdSimplex.δ (0 : Fin 2) ≫
            lift (SSet.const U) (𝟙 (Δ[1] : SSet.{u + 1})) = SSet.const U ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.ι₁, SSet.comp_const]
          · simp [SSet.ι₁]; apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
            apply stdSimplex.obj₀Equiv.injective; rfl
        rw [hpt, Category.assoc, hK1, SSet.const_comp, SSet.yonedaEquiv_const]; rfl)
  have hhU_eq_Knat : homMk hU = K_nat.hom.app (HomotopyCategory.mk U) := by
    change homMk hU = homMk (Edge.ofSimplicialObjectHomotopy K_hom.toSimplicialObjectHomotopy U)
    congr 1; apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    have hEdge : hU.edge = SSet.yonedaEquiv (lift (SSet.const U) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K) := rfl
    rw [hEdge, Equiv.symm_apply_apply]
    exact (homEdge_yoneda K_hom U).symm
  have hhU_iso : IsIso (homMk hU) := hKIso U
  obtain ⟨δ_U, hδ_U⟩ := exists_edge_of_homotopyCategory_hom
    (homMk (α_U.map d_U_inv) ≫ inv (homMk hU))
  have hRel : homMk δ_U ≫ homMk hU = homMk (Edge.id o_U) ≫ homMk (α_U.map d_U_inv) := by
    rw [hδ_U, Category.assoc, IsIso.inv_hom_id, Category.comp_id, HomotopyCategory.homMk_id,
      Category.id_comp]
  obtain ⟨σ_U, hσ_U⟩ := exists_square_of_comp_eq δ_U (Edge.id o_U) hU (α_U.map d_U_inv) hRel
  refine ⟨hp_U, d_U_inv, hd_U_inv, π_U, adj₁, K_nat, ho_U, δ_U, fun Z ↦ ?_, ?_⟩
  · have hZ := Z.property
    have := hZ.quasicategory_ambient
    have := quasicategory_inverseImageFunctors X Z.val.1
    have := quasicategory_inverseImageFunctors C_U.1 Z.val.1
    have := quasicategory_inverseImageFunctors
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) Z.val.1
    have : (sectionPairs U' Z.val.1).Quasicategory := quasicategory_sectionPairs hZ U'
    have : (sectionPairs U Z.val.1).Quasicategory := quasicategory_sectionPairs hZ U
    have hEvU' : inverseImageRestriction hb_inv_L Z.val.1 ≫ inverseImageEvaluation U Z.val.1 =
        inverseImageEvaluation U' Z.val.1 := by
      have hPre : (pre b_X_inv).app Z.val.1 ≫ evalAtVertex U Z.val.1 = evalAtVertex U' Z.val.1 := by
        have h : uncurry ((pre b_X_inv).app Z.val.1) =
            (b_X_inv ▷ ((ihom X).obj Z.val.1)) ≫ (ihom.ev X).app Z.val.1 := by
          rw [← Category.id_comp ((pre b_X_inv).app Z.val.1), uncurry_pre_app, uncurry_id_eq_ev]
        rw [comp_evalAtVertex, h, ← Category.id_comp (evalAtVertex U' Z.val.1),
          comp_evalAtVertex, uncurry_id_eq_ev, ← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.const_comp, U']
        · simp
      dsimp only [inverseImageEvaluation]
      rw [← Category.assoc, inverseImageRestriction_ι, Category.assoc, hPre]
    let ePairs : sectionPairs U' Z.val.1 ⟶ sectionPairs U Z.val.1 :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ inverseImageRestriction hb_inv_L Z.val.1)
        (by rw [Category.assoc, hEvU', pullback.condition])
    have hePairs_cat : categoricalEquivalences ePairs := by
      have hPb : IsPullback ePairs (pullback.snd _ _) (pullback.snd _ _)
          (inverseImageRestriction hb_inv_L Z.val.1) := by
        refine ⟨⟨pullback.lift_snd _ _ _⟩, ⟨PullbackCone.IsLimit.mk _
          (fun s ↦ pullback.lift (s.fst ≫ pullback.fst _ _) s.snd (by
            rw [Category.assoc, pullback.condition, ← Category.assoc, s.condition, Category.assoc,
              hEvU']))
          (fun s ↦ by apply pullback.hom_ext <;> simp [ePairs, s.condition])
          (fun s ↦ pullback.lift_snd _ _ _)
          (fun s m hm1 hm2 ↦ by
            apply pullback.hom_ext
            · rw [pullback.lift_fst, ← hm1, Category.assoc, pullback.lift_fst]
            · rw [pullback.lift_snd, hm2])⟩⟩
      have hLF := isLeftFibration_sectionPairs_snd hZ U
      have hRestr : categoricalEquivalences (inverseImageRestriction hb_inv_L Z.val.1) :=
        categoricalEquivalences_inverseImageRestriction hX hX hb_X_inv hb_inv_L
      rw [← hPb.isoPullback_hom_fst]
      exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (isCategoricalEquivalence_pullback_fst_of_leftFibration hLF
          (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hRestr)).categoricalEquivalences
    have hSecSlice : categoricalEquivalences (sectionComparison (.of_geometricMorphism π_U)
        α_U (isFinal_overcategoryVertex_id U) Z.val.1) :=
      categoricalEquivalences_sectionComparison_slice hX π_U η_U hη_U α_U rfl
        (isFinal_overcategoryVertex_id U) hZ
    have hRestrD : categoricalEquivalences (inverseImageRestriction hd_inv_L Z.val.1) :=
      categoricalEquivalences_inverseImageRestriction hSl hC_U hd_U_inv hd_inv_L
    have hHomPairs : AreHomotopic
        (sectionComparison hp_U δ_U ho_U Z.val.1 ≫ ePairs)
        (inverseImageRestriction hd_inv_L Z.val.1 ≫
          sectionComparison (.of_geometricMorphism π_U) α_U (isFinal_overcategoryVertex_id U) Z.val.1) := by
      let T := (inverseImageFunctors C_U.1 Z.val.1 : SSet.{u + 1})
      let evT : C_U.1 ⟶ (ihom T).obj Z.val.1 := swapFamily (inverseImageFunctors C_U.1 Z.val.1).ι
      have hSwPre {V : SSet.{u + 1}} (f : V ⟶ C_U.1) :
          (inverseImageFunctors C_U.1 Z.val.1).ι ≫ (pre f).app Z.val.1 = swapFamily (f ≫ evT) := by
        have h1 : swapFamily (f ≫ evT) = swapFamily evT ≫ (pre f).app Z.val.1 :=
          (swapFamily_pre f evT).symm
        rw [h1, show swapFamily evT = (inverseImageFunctors C_U.1 Z.val.1).ι from
          swapFamily_swapFamily _]
      refine areHomotopic_sectionPairs hZ (swapCylinder (K ≫ evT)) (swapCylinder (σ_U ≫ evT))
        ?_ ?_ ?_ ?_ ?_ fun t a ↦ ?_
      · dsimp only [ePairs]
        rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, Category.assoc,
          inverseImageRestriction_ι, ← Category.assoc (sectionComparison hp_U δ_U ho_U Z.val.1),
          sectionComparison_snd, inverseImageRestriction_ι_assoc, ← NatTrans.comp_app, ← pre_map,
          hSwPre]
        exact (ι₀_swapCylinder (K ≫ evT)).trans (congrArg swapFamily (by rw [← Category.assoc, hK0]))
      · rw [Category.assoc, Category.assoc, sectionComparison_snd_assoc,
          inverseImageRestriction_ι, ← Category.assoc (inverseImageRestriction hd_inv_L Z.val.1),
          inverseImageRestriction_ι, Category.assoc, ← NatTrans.comp_app, ← pre_map, hSwPre]
        exact (ι₁_swapCylinder (K ≫ evT)).trans (congrArg swapFamily (by rw [← Category.assoc, hK1]))
      · dsimp only [ePairs]
        rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc,
          ← Category.assoc (sectionComparison hp_U δ_U ho_U Z.val.1), sectionComparison_fst,
          inverseImagePointedEvaluation_ι, hSwPre]
        exact (ι₀_swapCylinder (σ_U ≫ evT)).trans (congrArg swapFamily
          (by rw [← Category.assoc]; exact congrArg (· ≫ evT) hσ_U.left.symm))
      · rw [Category.assoc, Category.assoc, sectionComparison_fst_assoc,
          inverseImagePointedEvaluation_ι, ← Category.assoc (inverseImageRestriction hd_inv_L Z.val.1),
          inverseImageRestriction_ι, Category.assoc, ← NatTrans.comp_app, ← pre_map, hSwPre]
        exact (ι₁_swapCylinder (σ_U ≫ evT)).trans (congrArg swapFamily
          (by rw [← Category.assoc, SSet.yonedaEquiv_symm_comp]; exact congrArg (· ≫ evT) hσ_U.right.symm))
      · refine (swapCylinder_comp_evaluation (σ_U ≫ evT) (stdSimplex.obj₀Equiv.symm 1)).trans
          (Eq.trans ?_ (swapCylinder_comp_evaluation (K ≫ evT) U).symm)
        apply congrArg uncurry
        calc lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ σ_U ≫ evT
            = (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ σ_U) ≫ evT :=
              (Category.assoc _ _ _).symm
          _ = (lift (SSet.const U) (𝟙 Δ[1]) ≫ K) ≫ evT :=
              congrArg (· ≫ evT) (hσ_U.bottom.symm.trans (Equiv.symm_apply_apply SSet.yonedaEquiv _))
          _ = lift (SSet.const U) (𝟙 Δ[1]) ≫ K ≫ evT := Category.assoc _ _ _
      · let ea : Edge ((b_X_inv ≫ p_U).app (op ⦋0⦌) a)
            ((π_U.inverseImage ≫ d_U_inv).app (op ⦋0⦌) a) :=
          Edge.mk (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K))
          (by
            rw [delta_yonedaEquiv_local, ← Category.assoc]
            have hpt : stdSimplex.δ (1 : Fin 2) ≫
                lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) = SSet.const a ≫ SSet.ι₀ := by
              apply CartesianMonoidalCategory.hom_ext
              · simp [SSet.ι₀, SSet.comp_const]
              · simp [SSet.ι₀]; apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
                apply stdSimplex.obj₀Equiv.injective; rfl
            rw [hpt, Category.assoc, hK0, SSet.const_comp, SSet.yonedaEquiv_const])
          (by
            rw [delta_yonedaEquiv_local, ← Category.assoc]
            have hpt : stdSimplex.δ (0 : Fin 2) ≫
                lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) = SSet.const a ≫ SSet.ι₁ := by
              apply CartesianMonoidalCategory.hom_ext
              · simp [SSet.ι₁, SSet.comp_const]
              · simp [SSet.ι₁]; apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
                apply stdSimplex.obj₀Equiv.injective; rfl
            rw [hpt, Category.assoc, hK1, SSet.const_comp, SSet.yonedaEquiv_const])
        have : IsIso (homMk ea) := hKIso a
        let ψ : C_U.1 ⟶ Z.val.1 := evT ≫ evalAtVertex t Z.val.1
        refine ⟨_, _, ea.map ψ, inferInstanceAs (IsIso ((mapHomotopyCategory ψ).map (homMk ea))), ?_⟩
        refine Eq.trans ?_ (swapCylinder_evaluation (K ≫ evT) t a).symm
        rw [show SSet.yonedaEquiv.symm (ea.map ψ).edge = SSet.yonedaEquiv.symm ea.edge ≫ ψ from
          (SSet.yonedaEquiv_symm_comp ea.edge ψ).symm]
        have hea : SSet.yonedaEquiv.symm ea.edge = lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K :=
          Equiv.symm_apply_apply SSet.yonedaEquiv _
        rw [hea]
        simp only [ψ, Category.assoc]
    have hSecU : categoricalEquivalences (sectionComparison hp_U δ_U ho_U Z.val.1) := by
      have hRHS : categoricalEquivalences (inverseImageRestriction hd_inv_L Z.val.1 ≫
          sectionComparison (.of_geometricMorphism π_U) α_U (isFinal_overcategoryVertex_id U) Z.val.1) :=
        categoricalEquivalences.comp_mem _ _ hRestrD hSecSlice
      have hLHS : categoricalEquivalences (sectionComparison hp_U δ_U ho_U Z.val.1 ≫ ePairs) :=
        categoricalEquivalences_of_areHomotopic hHomPairs.symm hRHS
      exact categoricalEquivalences.of_postcomp _ ePairs hePairs_cat hLHS
    have := equivalenceCore_kanComplex (sectionPairs U' Z.val.1)
    have := equivalenceCore_kanComplex (inverseImageFunctors C_U.1 Z.val.1 : SSet.{u + 1})
    have hCore : categoricalEquivalences (equivalenceCoreMap (sectionComparison hp_U δ_U ho_U Z.val.1)) :=
      (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
        (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hSecU)
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences_uliftFunctor_map hCore)
  · rw [← hhU_eq_Knat, hδ_U, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have hα_eq : homMk α_U =
        adj₁.unit.app (HomotopyCategory.mk (overcategoryVertex (Edge.id U))) ≫
          eqToHom (congrArg (fun x ↦ (mapHomotopyCategory π_U.inverseImage).obj (HomotopyCategory.mk x))
            (simplicialOvercategoryProjection_overcategoryVertex (Edge.id U))) := by
      rw [hη_adj (overcategoryVertex (Edge.id U))]
      have hOfEq : ∀ {A : SSet.{u + 1}} [A.Quasicategory] {x y y' : A _⦋0⦌}
          (e : Edge x y) (hy : y = y'),
          homMk (e.ofEq rfl hy) = homMk e ≫ eqToHom (congrArg HomotopyCategory.mk hy) := by
        rintro A _ x y _ e rfl; rw [eqToHom_refl, Category.comp_id]; rfl
      exact hOfEq (η_U.component (overcategoryVertex (Edge.id U)))
        (congrArg (π_U.inverseImage.app (op ⦋0⦌))
          (simplicialOvercategoryProjection_overcategoryVertex (Edge.id U)))
    rw [← hα_eq]
    rfl

end SliceDataWithAdjunction

/-! ### Section 7d-6: Step 3d Algebraic Chain (`IsIso (Ψ g₀)`) -/

section Step3dHelpers

/-- Strict naturality isomorphism `mapHomotopyCategory f ⋙ homotopyCategoryULiftUp Y ≅
homotopyCategoryULiftUp X ⋙ mapHomotopyCategory (L.map f)` with identity components. -/
private def homotopyCategoryULiftUpNatIso {X Y : SSet.{u + 1}} (f : X ⟶ Y) :
    mapHomotopyCategory f ⋙ homotopyCategoryULiftUp.{u + 2} Y ≅
      homotopyCategoryULiftUp.{u + 2} X ⋙
        mapHomotopyCategory ((SSet.uliftFunctor.{u + 2, u + 1}).map f) :=
  Truncated.HomotopyCategory.mkNatIso (fun _ ↦ Iso.refl _) fun _ _ e ↦ by
    dsimp only [Functor.comp_map, Iso.refl_hom]
    rw [Category.comp_id, Category.id_comp]
    let e' := Edge.ofTruncated e
    change (homotopyCategoryULiftUp.{u + 2} Y).map (homMk (e'.map f)) =
      (mapHomotopyCategory ((SSet.uliftFunctor.{u + 2, u + 1}).map f)).map
        ((homotopyCategoryULiftUp.{u + 2} X).map (homMk e'))
    rw [homotopyCategoryULiftUp_map, homotopyCategoryULiftUp_map]
    rfl

/-- Every edge obtained by evaluating `twoSimplexHomEdge1 τ` under `evalPointHom C` is an
isomorphism in `HomotopyCategory (catInfinity.lift C)`, because `(qcPoint ⟶[SSet] C)` is a Kan
complex (`uliftFunctor` of `equivalenceCore`). -/
private theorem isIso_homMk_of_twoSimplexHomEdge1
    {C : SmallQuasicategory.{u + 1}}
    (τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (h0 : (SSet.yonedaEquiv τ).obj (thickObj 2 0) = qcPoint.{u})
    (h2 : (SSet.yonedaEquiv τ).obj (thickObj 2 2) = C)
    {a b : (catInfinity.lift C) _⦋0⦌} (e : Edge a b)
    (he : e.edge = (evalPointHom C).app (op ⦋1⦌) (twoSimplexHomEdge1 τ h0 h2)) :
    IsIso (homMk e) := by
  have := C.2
  have : (catInfinity.lift C).Quasicategory := (quasicategory_ulift_iff C.1).2 inferInstance
  have : ((ihom (catInfinity.lift qcPoint.{u})).obj (catInfinity.lift C)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : (equivalenceCore ((ihom (catInfinity.lift qcPoint.{u})).obj (catInfinity.lift C)) :
      SSet.{u + 2}).KanComplex :=
    equivalenceCore_kanComplex _
  have : (qcPoint.{u} ⟶[SSet.{u + 2}] C).KanComplex :=
    kanComplex_of_iso (catInfinity.homIsoEquivalenceCore qcPoint.{u} C).hom
  let eK : Edge _ _ := Edge.mk' (twoSimplexHomEdge1 τ h0 h2)
  have hK_iso : IsIso (homMk eK) := isIso_homMk_of_kanComplex (twoSimplexHomEdge1 τ h0 h2)
  have hPush : IsIso (homMk (eK.map (evalPointHom C))) :=
    (mapHomotopyCategory (evalPointHom C)).map_isIso (homMk eK)
  exact isIso_homMk_of_edge_eq (eK.map (evalPointHom C)) e he.symm hPush

set_option maxHeartbeats 600000 in
/-- `opOneSimplex eAmb` equals `catInfinityEdgeOf (ambientOppositeEdgeFunctor eAmb)`. -/
private theorem opOneSimplex_eq_catInfinityEdgeOf_ambientOppositeEdgeFunctor
    (eAmb : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :
    opOneSimplex eAmb = catInfinityEdgeOf (ambientOppositeEdgeFunctor eAmb) := by
  let A := ambientOppositeEdgeTarget eAmb
  let Z := ambientOppositeEdgeSource eAmb
  let F : A.1 ⟶ Z.1 := ambientOppositeEdgeFunctor eAmb
  let e' : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
      SSet.opFunctor.map (catInfinityEdgeOf F) ≫
      catInfinity.oppositeIso.{u + 1}.hom
  have heEq : eAmb = e' := by
    obtain ⟨hSrc, hTgt, hFun⟩ := ambientOppositeEdgeFunctor_eq_of_catInfinityEdgeOf F
    have hAmb0 : (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1})
        (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 1) ≫ eAmb)) = op Z := by
      change (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1})
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ eAmb)) = op Z
      rw [← edgeEndpointPoint_zero eAmb]
      exact (Opposite.op_unop _).symm
    have hAmb1 : (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1})
        (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫ eAmb)) = op A := by
      change (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1})
        (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ eAmb)) = op A
      rw [← edgeEndpointPoint_one eAmb]
      exact (Opposite.op_unop _).symm
    have hE0 : (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1})
        (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 1) ≫ e')) = op Z := by
      change (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1})
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e')) = op Z
      rw [← edgeEndpointPoint_zero e']
      exact (Opposite.op_unop _).symm.trans (congrArg Opposite.op hSrc)
    have hE1 : (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1})
        (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫ e')) = op A := by
      change (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1})
        (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e')) = op A
      rw [← edgeEndpointPoint_one e']
      exact (Opposite.op_unop _).symm.trans (congrArg Opposite.op hTgt)
    have hSame : coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op Z) (op A)
          ⟨eAmb, hAmb0, hAmb1⟩ =
        coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op Z) (op A)
          ⟨e', hE0, hE1⟩ := by
      apply (catInfinity.homVertexEquiv A Z).injective
      have hL : catInfinity.homVertexEquiv A Z
          (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op Z) (op A)
            ⟨eAmb, hAmb0, hAmb1⟩) = F := by
        dsimp only [F, ambientOppositeEdgeFunctor]
        congr 2
      have hR : eqToHom (congrArg Subtype.val hTgt.symm) ≫ ambientOppositeEdgeFunctor e' ≫
          eqToHom (congrArg Subtype.val hSrc) =
          catInfinity.homVertexEquiv A Z
            (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op Z) (op A)
              ⟨e', hE0, hE1⟩) := by
        have key : ∀ {C' D' A' Z' : SmallQuasicategory.{u + 1}} (hC : C' = A') (hD : D' = Z')
            (e₁ : CoherentNerveEdge (C := ambientOppositeQuasicategories.{u + 1}) (op D') (op C'))
            (e₂ : CoherentNerveEdge (C := ambientOppositeQuasicategories.{u + 1}) (op Z') (op A')),
            e₁.val = e₂.val →
            eqToHom (congrArg Subtype.val hC.symm) ≫
              catInfinity.homVertexEquiv C' D' (coherentNerveEdgeEquiv _ _ e₁) ≫
              eqToHom (congrArg Subtype.val hD) =
            catInfinity.homVertexEquiv A' Z' (coherentNerveEdgeEquiv _ _ e₂) := by
          rintro C' D' _ _ rfl rfl e₁ e₂ h
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          exact congrArg (catInfinity.homVertexEquiv C' D')
            (congrArg (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op D') (op C'))
              (Subtype.ext h))
        exact key hTgt hSrc _ _ rfl
      exact hL.trans (hFun.symm.trans hR)
    exact congrArg Subtype.val ((coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1})
      (op Z) (op A)).injective hSame)
  change opOneSimplex eAmb = catInfinityEdgeOf F
  rw [heEq]
  dsimp only [opOneSimplex, e']
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, SSet.opFunctor.map_comp,
    Category.assoc]
  have hNat := SSet.opFunctorCompOpFunctorIso.hom.naturality (catInfinityEdgeOf F)
  change (SSet.opFunctor ⋙ SSet.opFunctor).map (catInfinityEdgeOf F) ≫
      (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom =
    (SSet.opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u + 2})).hom ≫ catInfinityEdgeOf F at hNat
  change (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
    SSet.opFunctor.map (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
    (SSet.opFunctor ⋙ SSet.opFunctor).map (catInfinityEdgeOf F) ≫ _ = _
  rw [hNat, ← Category.assoc, ← Category.assoc]
  have hId : (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
      SSet.opFunctor.map (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
      (SSet.opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u + 2})).hom = 𝟙 (Δ[1] : SSet.{u + 2}) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  rw [Category.assoc (stdSimplex.opIso.{u + 2} ⦋1⦌).inv, hId, Category.id_comp]

set_option maxHeartbeats 1500000 in
/-- **General 3-simplex evaluation (`threeSimplex_evalPoint_natIso_general`):**
Given `σ : Δ[3] ⟶ largeCatInfinity` with vertices `(qcPoint, C₁, C₂, C₃)` and edges
`f₀₁ : Δ[0] ⟶ C₁`, `f₁₂ : C₁ ⟶ C₂`, `f₁₃ : C₁ ⟶ C₃`, `f₂₃ : C₂ ⟶ C₃`, produces a natural
isomorphism `θ : Ho(L.map f₁₃) ≅ Ho(L.map f₁₂ ≫ L.map f₂₃)` and edges `e₂` (from `δ 2 ≫ σ`),
`e₁` (from `δ 1 ≫ σ`), and an isomorphism `e₃` (from `δ 3 ≫ σ`) in `catInfinity.lift C₂` satisfying
`homMk e₂ ≫ θ.hom.app (mk x1) = homMk e₁ ≫ (mapHomotopyCategory (L.map f₂₃)).map (homMk e₃)`. -/
private theorem threeSimplex_evalPoint_natIso_general
    {C₁ C₂ C₃ : SmallQuasicategory.{u + 1}}
    (σ : (Δ[3] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
    (h0 : (SSet.yonedaEquiv σ).obj (thickObj 3 0) = qcPoint.{u})
    (h1 : (SSet.yonedaEquiv σ).obj (thickObj 3 1) = C₁)
    (h2 : (SSet.yonedaEquiv σ).obj (thickObj 3 2) = C₂)
    (h3 : (SSet.yonedaEquiv σ).obj (thickObj 3 3) = C₃)
    (f01 : qcPoint.{u}.1 ⟶ C₁.1) (f12 : C₁.1 ⟶ C₂.1) (f13 : C₁.1 ⟶ C₃.1) (f23 : C₂.1 ⟶ C₃.1)
    (hf01 : stdSimplex.map (simplexEdge (0 : Fin 4) 1 (by decide)) ≫ σ = catInfinityEdgeOf f01)
    (hf12 : stdSimplex.map (simplexEdge (1 : Fin 4) 2 (by decide)) ≫ σ = catInfinityEdgeOf f12)
    (hf13 : stdSimplex.map (simplexEdge (1 : Fin 4) 3 (by decide)) ≫ σ = catInfinityEdgeOf f13)
    (hf23 : stdSimplex.map (simplexEdge (2 : Fin 4) 3 (by decide)) ≫ σ = catInfinityEdgeOf f23) :
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let x1 : (catInfinity.lift C₁) _⦋0⦌ := ULift.up (f01.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    have hFace (k : Fin 4) :
        SSet.yonedaEquiv (stdSimplex.δ k ≫ σ) =
          cosimplicialThickening.map (SimplexCategory.δ k) ≫ SSet.yonedaEquiv σ :=
      yonedaEquiv_stdSimplex_map_comp_nerve (SimplexCategory.δ k) σ
    ∃ (θ : mapHomotopyCategory (L.map f13) ≅ mapHomotopyCategory (L.map f12 ≫ L.map f23))
      (u : (catInfinity.lift C₃) _⦋0⦌) (a₂ : (catInfinity.lift C₂) _⦋0⦌)
      (e₂ : Edge u ((L.map f13).app (op ⦋0⦌) x1))
      (e₁ : Edge u ((L.map f23).app (op ⦋0⦌) a₂))
      (e₃ : Edge a₂ ((L.map f12).app (op ⦋0⦌) x1)),
      e₂.edge = (evalPointHom C₃).app (op ⦋1⦌)
        (twoSimplexHomEdge1 (stdSimplex.δ (2 : Fin 4) ≫ σ)
          (by rw [hFace 2]; exact h0) (by rw [hFace 2]; exact h3)) ∧
      e₁.edge = (evalPointHom C₃).app (op ⦋1⦌)
        (twoSimplexHomEdge1 (stdSimplex.δ (1 : Fin 4) ≫ σ)
          (by rw [hFace 1]; exact h0) (by rw [hFace 1]; exact h3)) ∧
      e₃.edge = (evalPointHom C₂).app (op ⦋1⦌)
        (twoSimplexHomEdge1 (stdSimplex.δ (3 : Fin 4) ≫ σ)
          (by rw [hFace 3]; exact h0) (by rw [hFace 3]; exact h2)) ∧
      IsIso (homMk e₃) ∧
      homMk e₂ ≫ θ.hom.app (HomotopyCategory.mk x1) =
        homMk e₁ ≫ (mapHomotopyCategory (L.map f23)).map (homMk e₃) := by
  intro L x1 hFace
  have := C₂.2
  have := C₃.2
  have : (catInfinity.lift C₂).Quasicategory := (quasicategory_ulift_iff C₂.1).2 inferInstance
  have : (catInfinity.lift C₃).Quasicategory := (quasicategory_ulift_iff C₃.1).2 inferInstance
  let τ₀ := stdSimplex.δ (0 : Fin 4) ≫ σ
  let τ₃ := stdSimplex.δ (3 : Fin 4) ≫ σ
  obtain ⟨θ₀, hθ₀⟩ := exists_natIso_of_twoSimplexHomEdge τ₀
  obtain ⟨_, hθ₃⟩ := exists_natIso_of_twoSimplexHomEdge τ₃
  have h0_3 : (SSet.yonedaEquiv τ₃).obj (thickObj 2 0) = qcPoint.{u} := by rw [hFace 3]; exact h0
  have h1_3 : (SSet.yonedaEquiv τ₃).obj (thickObj 2 1) = C₁ := by rw [hFace 3]; exact h1
  have h2_3 : (SSet.yonedaEquiv τ₃).obj (thickObj 2 2) = C₂ := by rw [hFace 3]; exact h2
  have h1' : (SSet.yonedaEquiv τ₀).obj (thickObj 2 0) = C₁ := by rw [hFace 0]; exact h1
  have h2' : (SSet.yonedaEquiv τ₀).obj (thickObj 2 1) = C₂ := by rw [hFace 0]; exact h2
  have h3' : (SSet.yonedaEquiv τ₀).obj (thickObj 2 2) = C₃ := by rw [hFace 0]; exact h3
  have hf12_τ : stdSimplex.map (simplexEdge (0 : Fin 3) 1 (by decide)) ≫ τ₀ = catInfinityEdgeOf f12 := by
    dsimp only [τ₀]; rw [stdSimplex_δ_eq_map, ← Category.assoc, ← stdSimplex.map_comp]
    refine Eq.trans ?_ hf12; congr 1
    exact congrArg stdSimplex.map (by ext k; fin_cases k <;> rfl)
  have hf13_τ : stdSimplex.map (simplexEdge (0 : Fin 3) 2 (by decide)) ≫ τ₀ = catInfinityEdgeOf f13 := by
    dsimp only [τ₀]; rw [stdSimplex_δ_eq_map, ← Category.assoc, ← stdSimplex.map_comp]
    refine Eq.trans ?_ hf13; congr 1
    exact congrArg stdSimplex.map (by ext k; fin_cases k <;> rfl)
  have hf23_τ : stdSimplex.map (simplexEdge (1 : Fin 3) 2 (by decide)) ≫ τ₀ = catInfinityEdgeOf f23 := by
    dsimp only [τ₀]; rw [stdSimplex_δ_eq_map, ← Category.assoc, ← stdSimplex.map_comp]
    refine Eq.trans ?_ hf23; congr 1
    exact congrArg stdSimplex.map (by ext k; fin_cases k <;> rfl)
  have hf01_τ3 : stdSimplex.map (simplexEdge (0 : Fin 3) 1 (by decide)) ≫ τ₃ = catInfinityEdgeOf f01 := by
    dsimp only [τ₃]; rw [stdSimplex_δ_eq_map, ← Category.assoc, ← stdSimplex.map_comp]
    refine Eq.trans ?_ hf01; congr 1
    exact congrArg stdSimplex.map (by ext k; fin_cases k <;> rfl)
  have hf12_τ3 : stdSimplex.map (simplexEdge (1 : Fin 3) 2 (by decide)) ≫ τ₃ = catInfinityEdgeOf f12 := by
    dsimp only [τ₃]; rw [stdSimplex_δ_eq_map, ← Category.assoc, ← stdSimplex.map_comp]
    refine Eq.trans ?_ hf12; congr 1
    exact congrArg stdSimplex.map (by ext k; fin_cases k <;> rfl)
  -- Identify target of `twoSimplexHomEdge1 τ₃` evaluated at `0` using `hθ₃`!
  have hTgt3 : (catInfinity.lift C₂).δ (0 : Fin 2)
      ((evalPointHom C₂).app (op ⦋1⦌) (twoSimplexHomEdge1 τ₃ h0_3 h2_3)) =
      (L.map f12).app (op ⦋0⦌) x1 := by
    have hTrans3 : ∀ {A₀ A₁ A₂ : SmallQuasicategory.{u + 1}}
        (hA0 : A₀ = qcPoint.{u}) (hA1 : A₁ = C₁) (hA2 : A₂ = C₂)
        (g01 : A₀.1 ⟶ A₁.1) (g12 : A₁.1 ⟶ A₂.1) (g02 : A₀.1 ⟶ A₂.1)
        (hg01 : eqToHom (congrArg Subtype.val hA0.symm) ≫ g01 ≫ eqToHom (congrArg Subtype.val hA1) = f01)
        (hg12 : eqToHom (congrArg Subtype.val hA1.symm) ≫ g12 ≫ eqToHom (congrArg Subtype.val hA2) = f12)
        (hT : (SSet.yonedaEquiv τ₃).obj (thickObj 2 0) = A₀)
        (hT2 : (SSet.yonedaEquiv τ₃).obj (thickObj 2 2) = A₂)
        (hEv : ∀ a : (catInfinity.lift A₀) _⦋0⦌,
          ∃ e_a : Edge ((L.map g02).app (op ⦋0⦌) a) ((L.map g01 ≫ L.map g12).app (op ⦋0⦌) a),
            e_a.edge = (catInfinity.homInclusion A₀ A₂ ≫ evalAtVertex a (catInfinity.lift A₂)).app (op ⦋1⦌)
              ((eqToHom (by rw [hT, hT2]) :
                ((SSet.yonedaEquiv τ₃).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
                  (SSet.yonedaEquiv τ₃).obj (thickObj 2 2)) ⟶ (A₀ ⟶[SSet.{u + 2}] A₂)).app (op ⦋1⦌)
                (twoSimplexHomEdge τ₃).edge)),
        (catInfinity.lift C₂).δ (0 : Fin 2)
          ((evalPointHom C₂).app (op ⦋1⦌) (twoSimplexHomEdge1 τ₃ h0_3 h2_3)) =
          (L.map f12).app (op ⦋0⦌) x1 := by
      rintro A₀ A₁ A₂ rfl rfl rfl g01 g12 g02 hg01 hg12 hT hT2 hEv
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg01 hg12
      subst hg01; subst hg12
      obtain ⟨e_a, he_a⟩ := hEv (ULift.up (stdSimplex.obj₀Equiv.symm 0))
      have hSame : e_a.edge = (evalPointHom A₂).app (op ⦋1⦌) (twoSimplexHomEdge1 τ₃ h0_3 h2_3) := he_a
      rw [← hSame, e_a.tgt_eq]; rfl
    have hCast2 : ∀ {A₁ B₁ A₂ B₂ : SmallQuasicategory.{u + 1}} (hA : A₁ = A₂) (hB : B₁ = B₂)
        (v : (A₁ ⟶[SSet.{u + 2}] B₁) _⦋0⦌),
        eqToHom (congrArg Subtype.val hA.symm) ≫ catInfinity.homVertexEquiv A₁ B₁ v ≫
          eqToHom (congrArg Subtype.val hB) =
        catInfinity.homVertexEquiv A₂ B₂ ((eqToHom (by rw [hA, hB]) :
          (A₁ ⟶[SSet.{u + 2}] B₁) ⟶ (A₂ ⟶[SSet.{u + 2}] B₂)).app (op ⦋0⦌) v) := by
      rintro _ _ _ _ rfl rfl v; simp
    exact hTrans3 h0_3 h1_3 h2_3 _ _ _
      ((hCast2 h0_3 h1_3 _).trans (simplex_edge_homVertexEquiv_of_catInfinityEdgeOf f01 τ₃ 0 1 (by decide) h0_3 h1_3 hf01_τ3))
      ((hCast2 h1_3 h2_3 _).trans (simplex_edge_homVertexEquiv_of_catInfinityEdgeOf f12 τ₃ 1 2 (by decide) h1_3 h2_3 hf12_τ3))
      rfl rfl (fun a ↦ let ⟨e, he, _⟩ := hθ₃ a; ⟨e, he⟩)
  obtain ⟨ha₂, ha₀, ha₁, ha₃, hha₂, hha₀, hha₁, hha₃, hSq⟩ :=
    catInfinity_threeSimplex_square_evalPoint σ h0
  have hTransfer : ∀ {D₁ D₂ D₃ : SmallQuasicategory.{u + 1}}
      (hT1 : (SSet.yonedaEquiv τ₀).obj (thickObj 2 0) = D₁)
      (hT3 : (SSet.yonedaEquiv τ₀).obj (thickObj 2 2) = D₃)
      (hD1 : D₁ = C₁) (hD2 : D₂ = C₂) (hD3 : D₃ = C₃)
      (g01 : qcPoint.{u}.1 ⟶ D₁.1) (g12 : D₁.1 ⟶ D₂.1) (g13 : D₁.1 ⟶ D₃.1) (g23 : D₂.1 ⟶ D₃.1)
      (hg01 : g01 ≫ eqToHom (congrArg Subtype.val hD1) = f01)
      (hg12 : eqToHom (congrArg Subtype.val hD1.symm) ≫ g12 ≫ eqToHom (congrArg Subtype.val hD2) = f12)
      (hg13 : eqToHom (congrArg Subtype.val hD1.symm) ≫ g13 ≫ eqToHom (congrArg Subtype.val hD3) = f13)
      (hg23 : eqToHom (congrArg Subtype.val hD2.symm) ≫ g23 ≫ eqToHom (congrArg Subtype.val hD3) = f23)
      (θ_raw : mapHomotopyCategory (L.map g13) ≅ mapHomotopyCategory (L.map g12 ≫ L.map g23))
      (hθ_raw : ∀ a : (catInfinity.lift D₁) _⦋0⦌,
        ∃ e_a : Edge ((L.map g13).app (op ⦋0⦌) a) ((L.map g12 ≫ L.map g23).app (op ⦋0⦌) a),
          e_a.edge = (catInfinity.homInclusion D₁ D₃ ≫ evalAtVertex a (catInfinity.lift D₃)).app (op ⦋1⦌)
            ((eqToHom (by rw [hT1, hT3]) :
              ((SSet.yonedaEquiv τ₀).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
                (SSet.yonedaEquiv τ₀).obj (thickObj 2 2)) ⟶ (D₁ ⟶[SSet.{u + 2}] D₃)).app (op ⦋1⦌)
              (twoSimplexHomEdge τ₀).edge) ∧
          θ_raw.hom.app (HomotopyCategory.mk a) = homMk e_a)
      {u0 v0 v1 v2 : (catInfinity.lift D₃) _⦋0⦌}
      (k₂ : Edge u0 v0) (k₀ : Edge v0 v2) (k₁ : Edge u0 v1) (k₃ : Edge v1 v2)
      (hk₀ : k₀.edge = (catInfinity.homInclusion D₁ D₃ ≫
        evalAtVertex (ULift.up (g01.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) (catInfinity.lift D₃)).app (op ⦋1⦌)
        ((eqToHom (by rw [hT1, hT3]) :
          ((SSet.yonedaEquiv τ₀).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
            (SSet.yonedaEquiv τ₀).obj (thickObj 2 2)) ⟶ (D₁ ⟶[SSet.{u + 2}] D₃)).app (op ⦋1⦌)
          (twoSimplexHomEdge τ₀).edge))
      (k₃_raw : (catInfinity.lift D₂) _⦋1⦌)
      (hk₃_tgt : (catInfinity.lift D₂).δ (0 : Fin 2) k₃_raw = (L.map g12).app (op ⦋0⦌)
        (ULift.up (g01.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))
      (hk₃ : k₃.edge = (L.map g23).app (op ⦋1⦌) k₃_raw)
      (hSqK : homMk k₂ ≫ homMk k₀ = homMk k₁ ≫ homMk k₃),
      ∃ (θ : mapHomotopyCategory (L.map f13) ≅ mapHomotopyCategory (L.map f12 ≫ L.map f23))
        (u : (catInfinity.lift C₃) _⦋0⦌) (a₂ : (catInfinity.lift C₂) _⦋0⦌)
        (e₂ : Edge u ((L.map f13).app (op ⦋0⦌) x1))
        (e₁ : Edge u ((L.map f23).app (op ⦋0⦌) a₂))
        (e₃ : Edge a₂ ((L.map f12).app (op ⦋0⦌) x1)),
        e₂.edge = (eqToHom (congrArg catInfinity.lift hD3)).app (op ⦋1⦌) k₂.edge ∧
        e₁.edge = (eqToHom (congrArg catInfinity.lift hD3)).app (op ⦋1⦌) k₁.edge ∧
        e₃.edge = (eqToHom (congrArg catInfinity.lift hD2)).app (op ⦋1⦌) k₃_raw ∧
        homMk e₂ ≫ θ.hom.app (HomotopyCategory.mk x1) =
          homMk e₁ ≫ (mapHomotopyCategory (L.map f23)).map (homMk e₃) := by
    rintro D₁ D₂ D₃ hT1 hT3 rfl rfl rfl g01 g12 g13 g23 hg01 hg12 hg13 hg23 θ_raw hθ_raw
      u0 v0 v1 v2 k₂ k₀ k₁ k₃ hk₀ k₃_raw hk₃_tgt hk₃ hSqK
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg01 hg12 hg13 hg23
    subst hg01; subst hg12; subst hg13; subst hg23
    obtain ⟨e_a, he_a, hθ_a⟩ := hθ_raw x1
    have hSame : e_a.edge = k₀.edge := he_a.trans hk₀.symm
    obtain rfl : v0 = (L.map g13).app (op ⦋0⦌) x1 := by rw [← k₀.src_eq, ← hSame, e_a.src_eq]
    obtain rfl : v2 = (L.map g12 ≫ L.map g23).app (op ⦋0⦌) x1 := by
      rw [← k₀.tgt_eq, ← hSame, e_a.tgt_eq]
    let e₃ : Edge ((catInfinity.lift D₂).δ (1 : Fin 2) k₃_raw) ((L.map g12).app (op ⦋0⦌) x1) :=
      ⟨k₃_raw, rfl, hk₃_tgt⟩
    have hv1_eq : v1 = (L.map g23).app (op ⦋0⦌) ((catInfinity.lift D₂).δ (1 : Fin 2) k₃_raw) := by
      rw [← k₃.src_eq, hk₃]; exact (e₃.map (L.map g23)).src_eq
    subst hv1_eq
    have hk₀_eq : homMk k₀ = homMk e_a := congrArg homMk (Edge.ext hSame.symm)
    have hk₃_eq : homMk k₃ = (mapHomotopyCategory (L.map g23)).map (homMk e₃) := by
      change homMk k₃ = homMk (e₃.map (L.map g23))
      exact congrArg homMk (Edge.ext hk₃)
    refine ⟨θ_raw, u0, (catInfinity.lift D₂).δ (1 : Fin 2) k₃_raw, k₂, k₁, e₃, rfl, rfl, rfl, ?_⟩
    rw [hθ_a, ← hk₀_eq, hSqK, hk₃_eq]
  have hg01 : catInfinity.homVertexEquiv qcPoint.{u} ((SSet.yonedaEquiv σ).obj (thickObj 3 1))
        ((eqToHom (by rw [h0]) : ((SSet.yonedaEquiv σ).obj (thickObj 3 0) ⟶[SSet.{u + 2}]
            (SSet.yonedaEquiv σ).obj (thickObj 3 1)) ⟶
          (qcPoint.{u} ⟶[SSet.{u + 2}] (SSet.yonedaEquiv σ).obj (thickObj 3 1))).app (op ⦋0⦌)
          (((SSet.yonedaEquiv σ).map (thickObj 3 0) (thickObj 3 1)).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 3) 0 1 (by decide))))) ≫
        eqToHom (congrArg Subtype.val h1) = f01 := by
    have hV := simplex_edge_homVertexEquiv_of_catInfinityEdgeOf f01 σ 0 1 (by decide) h0 h1 hf01
    have hCast : ∀ {D : SmallQuasicategory.{u + 1}} (hD : D = C₁)
        (v : (qcPoint.{u} ⟶[SSet.{u + 2}] D) _⦋0⦌),
        catInfinity.homVertexEquiv qcPoint.{u} D v ≫ eqToHom (congrArg Subtype.val hD) =
        catInfinity.homVertexEquiv qcPoint.{u} C₁ ((eqToHom (by rw [hD]) :
          (qcPoint.{u} ⟶[SSet.{u + 2}] D) ⟶ (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)).app (op ⦋0⦌) v) := by
      rintro _ rfl v; simp
    rw [hCast h1]; refine Eq.trans ?_ hV; congr 1
    have hEq2 : (eqToHom (by rw [h0]) :
          ((SSet.yonedaEquiv σ).obj (thickObj 3 0) ⟶[SSet.{u + 2}]
            (SSet.yonedaEquiv σ).obj (thickObj 3 1)) ⟶
          (qcPoint.{u} ⟶[SSet.{u + 2}] (SSet.yonedaEquiv σ).obj (thickObj 3 1))) ≫
        (eqToHom (by rw [h1]) :
          (qcPoint.{u} ⟶[SSet.{u + 2}] (SSet.yonedaEquiv σ).obj (thickObj 3 1)) ⟶
          (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)) =
        eqToHom (by rw [h0, h1]) := eqToHom_trans _ _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hEq2 (op ⦋0⦌)) _
  have hCast2 : ∀ {A₁ B₁ A₂ B₂ : SmallQuasicategory.{u + 1}} (hA : A₁ = A₂) (hB : B₁ = B₂)
      (v : (A₁ ⟶[SSet.{u + 2}] B₁) _⦋0⦌),
      eqToHom (congrArg Subtype.val hA.symm) ≫ catInfinity.homVertexEquiv A₁ B₁ v ≫
        eqToHom (congrArg Subtype.val hB) =
      catInfinity.homVertexEquiv A₂ B₂ ((eqToHom (by rw [hA, hB]) :
        (A₁ ⟶[SSet.{u + 2}] B₁) ⟶ (A₂ ⟶[SSet.{u + 2}] B₂)).app (op ⦋0⦌) v) := by
    rintro _ _ _ _ rfl rfl v; simp
  have hg12_τ : eqToHom (congrArg Subtype.val h1'.symm) ≫
      catInfinity.homVertexEquiv ((SSet.yonedaEquiv τ₀).obj (thickObj 2 0))
        ((SSet.yonedaEquiv τ₀).obj (thickObj 2 1))
        (((SSet.yonedaEquiv τ₀).map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide)))) ≫
      eqToHom (congrArg Subtype.val h2') = f12 :=
    (hCast2 h1' h2' _).trans
      (simplex_edge_homVertexEquiv_of_catInfinityEdgeOf f12 τ₀ 0 1 (by decide) h1' h2' hf12_τ)
  have hg13_τ : eqToHom (congrArg Subtype.val h1'.symm) ≫
      catInfinity.homVertexEquiv ((SSet.yonedaEquiv τ₀).obj (thickObj 2 0))
        ((SSet.yonedaEquiv τ₀).obj (thickObj 2 2))
        (((SSet.yonedaEquiv τ₀).map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide)))) ≫
      eqToHom (congrArg Subtype.val h3') = f13 :=
    (hCast2 h1' h3' _).trans
      (simplex_edge_homVertexEquiv_of_catInfinityEdgeOf f13 τ₀ 0 2 (by decide) h1' h3' hf13_τ)
  have hg23_τ : eqToHom (congrArg Subtype.val h2'.symm) ≫
      catInfinity.homVertexEquiv ((SSet.yonedaEquiv τ₀).obj (thickObj 2 1))
        ((SSet.yonedaEquiv τ₀).obj (thickObj 2 2))
        (((SSet.yonedaEquiv τ₀).map (thickObj 2 1) (thickObj 2 2)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 1 2 (by decide)))) ≫
      eqToHom (congrArg Subtype.val h3') = f23 :=
    (hCast2 h2' h3' _).trans
      (simplex_edge_homVertexEquiv_of_catInfinityEdgeOf f23 τ₀ 1 2 (by decide) h2' h3' hf23_τ)
  have hg23_σ : eqToHom (congrArg Subtype.val h2.symm) ≫
      catInfinity.homVertexEquiv ((SSet.yonedaEquiv σ).obj (thickObj 3 2))
        ((SSet.yonedaEquiv σ).obj (thickObj 3 3))
        (((SSet.yonedaEquiv σ).map (thickObj 3 2) (thickObj 3 3)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 3) 2 3 (by decide)))) ≫
      eqToHom (congrArg Subtype.val h3) = f23 :=
    (hCast2 h2 h3 _).trans
      (simplex_edge_homVertexEquiv_of_catInfinityEdgeOf f23 σ 2 3 (by decide) h2 h3 hf23)
  have h1Eq : (SSet.yonedaEquiv τ₀).obj (thickObj 2 0) = (SSet.yonedaEquiv σ).obj (thickObj 3 1) := by
    rw [hFace 0]; rfl
  have h2Eq : (SSet.yonedaEquiv τ₀).obj (thickObj 2 1) = (SSet.yonedaEquiv σ).obj (thickObj 3 2) := by
    rw [hFace 0]; rfl
  have h3Eq : (SSet.yonedaEquiv τ₀).obj (thickObj 2 2) = (SSet.yonedaEquiv σ).obj (thickObj 3 3) := by
    rw [hFace 0]; rfl
  have hThetaCast : ∀ {A₁ A₂ A₃ B₁ B₂ B₃ : SmallQuasicategory.{u + 1}}
      (e1 : A₁ = B₁) (e2 : A₂ = B₂) (e3 : A₃ = B₃)
      (p12 : A₁.1 ⟶ A₂.1) (p13 : A₁.1 ⟶ A₃.1) (p23 : A₂.1 ⟶ A₃.1)
      (q12 : B₁.1 ⟶ B₂.1) (q13 : B₁.1 ⟶ B₃.1) (q23 : B₂.1 ⟶ B₃.1)
      (h12 : eqToHom (congrArg Subtype.val e1.symm) ≫ p12 ≫ eqToHom (congrArg Subtype.val e2) = q12)
      (h13 : eqToHom (congrArg Subtype.val e1.symm) ≫ p13 ≫ eqToHom (congrArg Subtype.val e3) = q13)
      (h23 : eqToHom (congrArg Subtype.val e2.symm) ≫ p23 ≫ eqToHom (congrArg Subtype.val e3) = q23)
      (hT1 : (SSet.yonedaEquiv τ₀).obj (thickObj 2 0) = A₁)
      (hT3 : (SSet.yonedaEquiv τ₀).obj (thickObj 2 2) = A₃)
      (θA : mapHomotopyCategory (L.map p13) ≅ mapHomotopyCategory (L.map p12 ≫ L.map p23)),
      (∀ a : (catInfinity.lift A₁) _⦋0⦌,
        ∃ e_a : Edge ((L.map p13).app (op ⦋0⦌) a) ((L.map p12 ≫ L.map p23).app (op ⦋0⦌) a),
          e_a.edge = (catInfinity.homInclusion A₁ A₃ ≫ evalAtVertex a (catInfinity.lift A₃)).app (op ⦋1⦌)
            ((eqToHom (by rw [hT1, hT3]) :
              ((SSet.yonedaEquiv τ₀).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
                (SSet.yonedaEquiv τ₀).obj (thickObj 2 2)) ⟶ (A₁ ⟶[SSet.{u + 2}] A₃)).app (op ⦋1⦌)
              (twoSimplexHomEdge τ₀).edge) ∧
          θA.hom.app (HomotopyCategory.mk a) = homMk e_a) →
      ∃ θB : mapHomotopyCategory (L.map q13) ≅ mapHomotopyCategory (L.map q12 ≫ L.map q23),
        ∀ a : (catInfinity.lift B₁) _⦋0⦌,
          ∃ e_a : Edge ((L.map q13).app (op ⦋0⦌) a) ((L.map q12 ≫ L.map q23).app (op ⦋0⦌) a),
            e_a.edge = (catInfinity.homInclusion B₁ B₃ ≫ evalAtVertex a (catInfinity.lift B₃)).app (op ⦋1⦌)
              ((eqToHom (by rw [hT1, e1, hT3, e3]) :
                ((SSet.yonedaEquiv τ₀).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
                  (SSet.yonedaEquiv τ₀).obj (thickObj 2 2)) ⟶ (B₁ ⟶[SSet.{u + 2}] B₃)).app (op ⦋1⦌)
                (twoSimplexHomEdge τ₀).edge) ∧
            θB.hom.app (HomotopyCategory.mk a) = homMk e_a := by
    rintro _ _ _ _ _ _ rfl rfl rfl p12 p13 p23 q12 q13 q23 h12 h13 h23 hT1 hT3 θA hA
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h12 h13 h23
    subst h12; subst h13; subst h23; exact ⟨θA, hA⟩
  let q12 : ((SSet.yonedaEquiv σ).obj (thickObj 3 1)).1 ⟶ ((SSet.yonedaEquiv σ).obj (thickObj 3 2)).1 :=
    eqToHom (congrArg Subtype.val h1) ≫ f12 ≫ eqToHom (congrArg Subtype.val h2.symm)
  let q13 : ((SSet.yonedaEquiv σ).obj (thickObj 3 1)).1 ⟶ ((SSet.yonedaEquiv σ).obj (thickObj 3 3)).1 :=
    eqToHom (congrArg Subtype.val h1) ≫ f13 ≫ eqToHom (congrArg Subtype.val h3.symm)
  let q23 : ((SSet.yonedaEquiv σ).obj (thickObj 3 2)).1 ⟶ ((SSet.yonedaEquiv σ).obj (thickObj 3 3)).1 :=
    catInfinity.homVertexEquiv ((SSet.yonedaEquiv σ).obj (thickObj 3 2))
      ((SSet.yonedaEquiv σ).obj (thickObj 3 3))
      (((SSet.yonedaEquiv σ).map (thickObj 3 2) (thickObj 3 3)).app (op ⦋0⦌)
        (thickVert (thickPath.{u + 2} (n := 3) 2 3 (by decide))))
  have h12_tr : eqToHom (congrArg Subtype.val h1Eq.symm) ≫
      catInfinity.homVertexEquiv ((SSet.yonedaEquiv τ₀).obj (thickObj 2 0))
        ((SSet.yonedaEquiv τ₀).obj (thickObj 2 1))
        (((SSet.yonedaEquiv τ₀).map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide)))) ≫
      eqToHom (congrArg Subtype.val h2Eq) = q12 := by
    have hL : eqToHom (congrArg Subtype.val h1) ≫
        (eqToHom (congrArg Subtype.val h1'.symm) ≫
          catInfinity.homVertexEquiv ((SSet.yonedaEquiv τ₀).obj (thickObj 2 0))
            ((SSet.yonedaEquiv τ₀).obj (thickObj 2 1))
            (((SSet.yonedaEquiv τ₀).map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌)
              (thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide)))) ≫
          eqToHom (congrArg Subtype.val h2')) ≫
        eqToHom (congrArg Subtype.val h2.symm) = q12 := by rw [hg12_τ]
    rw [← hL]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have h13_tr : eqToHom (congrArg Subtype.val h1Eq.symm) ≫
      catInfinity.homVertexEquiv ((SSet.yonedaEquiv τ₀).obj (thickObj 2 0))
        ((SSet.yonedaEquiv τ₀).obj (thickObj 2 2))
        (((SSet.yonedaEquiv τ₀).map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide)))) ≫
      eqToHom (congrArg Subtype.val h3Eq) = q13 := by
    have hL : eqToHom (congrArg Subtype.val h1) ≫
        (eqToHom (congrArg Subtype.val h1'.symm) ≫
          catInfinity.homVertexEquiv ((SSet.yonedaEquiv τ₀).obj (thickObj 2 0))
            ((SSet.yonedaEquiv τ₀).obj (thickObj 2 2))
            (((SSet.yonedaEquiv τ₀).map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
              (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide)))) ≫
          eqToHom (congrArg Subtype.val h3')) ≫
        eqToHom (congrArg Subtype.val h3.symm) = q13 := by rw [hg13_τ]
    rw [← hL]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have h23_tr : eqToHom (congrArg Subtype.val h2Eq.symm) ≫
      catInfinity.homVertexEquiv ((SSet.yonedaEquiv τ₀).obj (thickObj 2 1))
        ((SSet.yonedaEquiv τ₀).obj (thickObj 2 2))
        (((SSet.yonedaEquiv τ₀).map (thickObj 2 1) (thickObj 2 2)).app (op ⦋0⦌)
          (thickVert (thickPath.{u + 2} (n := 2) 1 2 (by decide)))) ≫
      eqToHom (congrArg Subtype.val h3Eq) = q23 := by
    have hL : eqToHom (congrArg Subtype.val h2) ≫
        (eqToHom (congrArg Subtype.val h2'.symm) ≫
          catInfinity.homVertexEquiv ((SSet.yonedaEquiv τ₀).obj (thickObj 2 1))
            ((SSet.yonedaEquiv τ₀).obj (thickObj 2 2))
            (((SSet.yonedaEquiv τ₀).map (thickObj 2 1) (thickObj 2 2)).app (op ⦋0⦌)
              (thickVert (thickPath.{u + 2} (n := 2) 1 2 (by decide)))) ≫
          eqToHom (congrArg Subtype.val h3')) ≫
        eqToHom (congrArg Subtype.val h3.symm) =
        eqToHom (congrArg Subtype.val h2) ≫ f23 ≫ eqToHom (congrArg Subtype.val h3.symm) := by
      rw [hg23_τ]
    have hR : eqToHom (congrArg Subtype.val h2) ≫ f23 ≫ eqToHom (congrArg Subtype.val h3.symm) = q23 := by
      rw [← hg23_σ]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.comp_id, Category.id_comp]
      rfl
    rw [← hR, ← hL]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  obtain ⟨θB, hθB⟩ := hThetaCast h1Eq h2Eq h3Eq _ _ _ q12 q13 q23 h12_tr h13_tr h23_tr rfl rfl θ₀ hθ₀
  have hk3_tgt : (catInfinity.lift ((SSet.yonedaEquiv σ).obj (thickObj 3 2))).δ (0 : Fin 2)
      ((evalPointHom ((SSet.yonedaEquiv σ).obj (thickObj 3 2))).app (op ⦋1⦌)
        (twoSimplexHomEdge1 (stdSimplex.δ (3 : Fin 4) ≫ σ)
          (by rw [hFace 3]; exact h0) (by rw [hFace 3]; rfl))) =
      (L.map q12).app (op ⦋0⦌)
        (ULift.up ((catInfinity.homVertexEquiv qcPoint.{u} ((SSet.yonedaEquiv σ).obj (thickObj 3 1))
          ((eqToHom (by rw [h0]) : ((SSet.yonedaEquiv σ).obj (thickObj 3 0) ⟶[SSet.{u + 2}]
              (SSet.yonedaEquiv σ).obj (thickObj 3 1)) ⟶
            (qcPoint.{u} ⟶[SSet.{u + 2}] (SSet.yonedaEquiv σ).obj (thickObj 3 1))).app (op ⦋0⦌)
            (((SSet.yonedaEquiv σ).map (thickObj 3 0) (thickObj 3 1)).app (op ⦋0⦌)
              (thickVert (thickPath.{u + 2} (n := 3) 0 1 (by decide)))))).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0))) := by
    have key : ∀ {D₁ D₂ : SmallQuasicategory.{u + 1}} (hd1 : D₁ = C₁) (hd2 : D₂ = C₂)
        (g01 : qcPoint.{u}.1 ⟶ D₁.1) (hg : g01 ≫ eqToHom (congrArg Subtype.val hd1) = f01)
        (h2τ : (SSet.yonedaEquiv τ₃).obj (thickObj 2 2) = D₂),
        (catInfinity.lift D₂).δ (0 : Fin 2)
          ((evalPointHom D₂).app (op ⦋1⦌) (twoSimplexHomEdge1 τ₃ h0_3 h2τ)) =
        (L.map (eqToHom (congrArg Subtype.val hd1) ≫ f12 ≫ eqToHom (congrArg Subtype.val hd2.symm))).app (op ⦋0⦌)
          (ULift.up (g01.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
      rintro _ _ rfl rfl g01 hg h2τ
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg ⊢
      subst hg
      exact hTgt3
    exact key h1 h2 _ hg01 _
  obtain ⟨θ, u, a₂, e₂, e₁, e₃, he₂, he₁, he₃, hEq⟩ :=
    hTransfer h1Eq h3Eq h1 h2 h3 _ q12 q13 q23 hg01
      (by dsimp only [q12]; simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id, Category.id_comp])
      (by dsimp only [q13]; simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id, Category.id_comp])
      hg23_σ θB hθB ha₂ ha₀ ha₁ ha₃ hha₀
      ((evalPointHom ((SSet.yonedaEquiv σ).obj (thickObj 3 2))).app (op ⦋1⦌)
        (twoSimplexHomEdge1 (stdSimplex.δ (3 : Fin 4) ≫ σ)
          (by rw [hFace 3]; exact h0) (by rw [hFace 3]; rfl)))
      hk3_tgt hha₃ hSq
  have hPushEval : ∀ {D : SmallQuasicategory.{u + 1}} (hD : D = C₃)
      (τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
      (h0τ : (SSet.yonedaEquiv τ).obj (thickObj 2 0) = qcPoint.{u})
      (h2τ : (SSet.yonedaEquiv τ).obj (thickObj 2 2) = D),
      (eqToHom (congrArg catInfinity.lift hD)).app (op ⦋1⦌)
        ((evalPointHom D).app (op ⦋1⦌) (twoSimplexHomEdge1 τ h0τ h2τ)) =
      (evalPointHom C₃).app (op ⦋1⦌) (twoSimplexHomEdge1 τ h0τ (h2τ.trans hD)) := by
    rintro _ rfl τ h0τ h2τ; simp
  have hPushEval2 : ∀ {D : SmallQuasicategory.{u + 1}} (hD : D = C₂)
      (τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})
      (h0τ : (SSet.yonedaEquiv τ).obj (thickObj 2 0) = qcPoint.{u})
      (h2τ : (SSet.yonedaEquiv τ).obj (thickObj 2 2) = D),
      (eqToHom (congrArg catInfinity.lift hD)).app (op ⦋1⦌)
        ((evalPointHom D).app (op ⦋1⦌) (twoSimplexHomEdge1 τ h0τ h2τ)) =
      (evalPointHom C₂).app (op ⦋1⦌) (twoSimplexHomEdge1 τ h0τ (h2τ.trans hD)) := by
    rintro _ rfl τ h0τ h2τ; simp
  have he₃' : e₃.edge = (evalPointHom C₂).app (op ⦋1⦌)
      (twoSimplexHomEdge1 (stdSimplex.δ (3 : Fin 4) ≫ σ)
        (by rw [hFace 3]; exact h0) (by rw [hFace 3]; exact h2)) :=
    he₃.trans (hPushEval2 h2 _ _ _)
  exact ⟨θ, u, a₂, e₂, e₁, e₃,
    he₂.trans ((congrArg ((eqToHom (congrArg catInfinity.lift h3)).app (op ⦋1⦌)) hha₂).trans (hPushEval h3 _ _ _)),
    he₁.trans ((congrArg ((eqToHom (congrArg catInfinity.lift h3)).app (op ⦋1⦌)) hha₁).trans (hPushEval h3 _ _ _)),
    he₃', isIso_homMk_of_twoSimplexHomEdge1 _ _ _ e₃ he₃', hEq⟩

set_option maxHeartbeats 600000 in
/-- Universe-lifted Bicartesian Arrow Adjunction Isomorphism Detector on
`M_Z = IntervalCorrespondence.ofEdge (L.map (targetEval X)) e_S`. -/
private theorem isIso_arrowEndpoint_zero_iff_homEquiv_symm_ulift
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (t₀ : X _⦋0⦌) (ht₀ : IsFinal X t₀)
    (e_S : (Δ[1] : SSet.{u + 2}) ⟶ sliceBase X)
    (he1 : edgeVertex e_S 1 = ULift.up t₀) :
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let pT := L.map (targetEval X)
    let M_Z := IntervalCorrespondence.ofEdge pT e_S
    haveI : InnerFibration pT :=
      (isCartesianFibration_ulift (isCartesianFibration_targetEval hX)).innerFibration
    haveI : InnerFibration M_Z.projection :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback pT e_S)
        (isCartesianFibration_ulift (isCartesianFibration_targetEval hX))).innerFibration
    haveI : InnerFibration (pullback.snd pT (edgeEndpointPoint e_S 0)) :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback pT _)
        (isCartesianFibration_ulift (isCartesianFibration_targetEval hX))).innerFibration
    haveI : InnerFibration (pullback.snd pT (edgeEndpointPoint e_S 1)) :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback pT _)
        (isCartesianFibration_ulift (isCartesianFibration_targetEval hX))).innerFibration
    haveI : M_Z.total.Quasicategory := quasicategory_of_innerFibration M_Z.projection
    haveI : (pullback pT (edgeEndpointPoint e_S 0)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd pT (edgeEndpointPoint e_S 0))
    haveI : (pullback pT (edgeEndpointPoint e_S 1)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd pT (edgeEndpointPoint e_S 1))
    haveI : IsIso M_Z.source :=
      inferInstanceAs (IsIso (SimplicialCorrespondence.edgeEndpointFiberIso pT e_S 0).inv)
    haveI : IsIso M_Z.target :=
      inferInstanceAs (IsIso (SimplicialCorrespondence.edgeEndpointFiberIso pT e_S 1).inv)
    ∀ {f_Z : pullback pT (edgeEndpointPoint e_S 0) ⟶ pullback pT (edgeEndpointPoint e_S 1)}
      {g_Z : pullback pT (edgeEndpointPoint e_S 1) ⟶ pullback pT (edgeEndpointPoint e_S 0)}
      (K_Z : M_Z.Cylinder M_Z.sourceInclusion (f_Z ≫ M_Z.targetInclusion))
      (hK_Z : ∀ x, IsCocartesianEdge M_Z.projection (IntervalCorrespondence.intervalEdge x ≫ K_Z.hom))
      (J_Z : M_Z.Cylinder (g_Z ≫ M_Z.sourceInclusion) M_Z.targetInclusion)
      (hJ_Z : ∀ y, IsCartesianEdge M_Z.projection (IntervalCorrespondence.intervalEdge y ≫ J_Z.hom))
      {z : (pullback pT (edgeEndpointPoint e_S 0)) _⦋0⦌}
      {y : (pullback pT (edgeEndpointPoint e_S 1)) _⦋0⦌}
      (e : Edge z (g_Z.app (op ⦋0⦌) y))
      (θ_e : Edge (M_Z.sourceInclusion.app (op ⦋0⦌) z) (M_Z.targetInclusion.app (op ⦋0⦌) y)),
      homMk θ_e = (mapHomotopyCategory M_Z.sourceInclusion).map (homMk e) ≫ homMk (J_Z.edge y) →
      (IsIso (homMk (θ_e.map (pullback.fst pT e_S ≫ L.map (arrowEndpoint X 0)))) ↔
        IsIso (((IntervalCorrespondence.homotopyAdjunction K_Z hK_Z J_Z hJ_Z).homEquiv
          (HomotopyCategory.mk z) (HomotopyCategory.mk y)).symm (homMk e))) := by
  intro L pT M_Z f_Z g_Z K_Z hK_Z J_Z hJ_Z z y e θ_e hθ
  have := hX.quasicategory_ambient
  let S := sliceBase X
  have : S.Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have hTar : (uliftArrowIso X).hom ≫ arrowEndpoint S 1 = pT :=
    uliftArrowToS_comp_arrowEndpoint X 1
  have hSrc0 : (uliftArrowIso X).hom ≫ arrowEndpoint S 0 = L.map (arrowEndpoint X 0) :=
    uliftArrowToS_comp_arrowEndpoint X 0
  have hCocS : IsCocartesianFibration (arrowEndpoint S 1) := isCocartesianFibration_arrowEndpoint_one S
  have hPbIso : IsPullback (uliftArrowIso X).hom pT (arrowEndpoint S 1) (𝟙 S) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact hTar.symm⟩
  have hCoc : IsCocartesianFibration pT :=
    isCocartesianFibration_of_isPullback hPbIso hCocS
  have : InnerFibration pT :=
    (isCartesianFibration_ulift (isCartesianFibration_targetEval hX)).innerFibration
  have : IsIso M_Z.source :=
    inferInstanceAs (IsIso (SimplicialCorrespondence.edgeEndpointFiberIso pT e_S 0).inv)
  have : IsIso M_Z.target :=
    inferInstanceAs (IsIso (SimplicialCorrespondence.edgeEndpointFiberIso pT e_S 1).inv)
  have : InnerFibration M_Z.projection :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback pT e_S)
      (isCartesianFibration_ulift (isCartesianFibration_targetEval hX))).innerFibration
  have : InnerFibration (pullback.snd pT (edgeEndpointPoint e_S 0)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback pT _)
      (isCartesianFibration_ulift (isCartesianFibration_targetEval hX))).innerFibration
  have : InnerFibration (pullback.snd pT (edgeEndpointPoint e_S 1)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback pT _)
      (isCartesianFibration_ulift (isCartesianFibration_targetEval hX))).innerFibration
  have : M_Z.total.Quasicategory := quasicategory_of_innerFibration M_Z.projection
  have : (pullback pT (edgeEndpointPoint e_S 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd pT (edgeEndpointPoint e_S 0))
  have : (pullback pT (edgeEndpointPoint e_S 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd pT (edgeEndpointPoint e_S 1))
  have : (L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X)).Quasicategory :=
    quasicategory_of_innerFibration pT
  let adj := IntervalCorrespondence.homotopyAdjunction K_Z hK_Z J_Z hJ_Z
  let φ : (mapHomotopyCategory f_Z).obj (HomotopyCategory.mk z) ⟶ HomotopyCategory.mk y :=
    (adj.homEquiv (HomotopyCategory.mk z) (HomotopyCategory.mk y)).symm (homMk e)
  have hAdjEq : homMk (K_Z.edge z) ≫ (mapHomotopyCategory M_Z.targetInclusion).map φ = homMk θ_e :=
    ((IntervalCorrespondence.homotopyAdjunction_homEquiv_eq_iff K_Z hK_Z J_Z hJ_Z φ (homMk e)).1
      ((adj.homEquiv (HomotopyCategory.mk z) (HomotopyCategory.mk y)).apply_symm_apply (homMk e))).trans
      hθ.symm
  let πTot : M_Z.total ⟶ L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) := pullback.fst pT e_S
  have hTgtπ : M_Z.targetInclusion ≫ πTot = pullback.fst pT (edgeEndpointPoint e_S 1) := by
    dsimp only [M_Z, IntervalCorrespondence.ofEdge, IntervalCorrespondence.targetInclusion, πTot]
    rw [Category.assoc, Iso.inv_comp_eq]
    exact (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst pT e_S 1).symm
  have hPush := congrArg (fun m ↦ (mapHomotopyCategory (πTot ≫ L.map (arrowEndpoint X 0))).map m) hAdjEq
  rw [Functor.map_comp] at hPush
  have hK_coc : IsCocartesianEdge pT ((IntervalCorrespondence.intervalEdge z ≫ K_Z.hom) ≫ πTot) :=
    isCocartesianEdge_of_isPullback_fwd hCoc (IsPullback.of_hasPullback pT e_S) _ (hK_Z z)
  have hK_cocS : IsCocartesianEdge (arrowEndpoint S 1)
      (((IntervalCorrespondence.intervalEdge z ≫ K_Z.hom) ≫ πTot) ≫ (uliftArrowIso X).hom) :=
    isCocartesianEdge_of_isPullback_fwd hCocS hPbIso _ hK_coc
  have hK_iso_raw : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      ((((IntervalCorrespondence.intervalEdge z ≫ K_Z.hom) ≫ πTot) ≫ (uliftArrowIso X).hom) ≫
        arrowEndpoint S 0)))) :=
    (isCocartesianEdge_arrowEndpoint_one_iff _).1 hK_cocS
  have hK_edge_eq : ((K_Z.edge z).map (πTot ≫ L.map (arrowEndpoint X 0))).edge =
      SSet.yonedaEquiv ((((IntervalCorrespondence.intervalEdge z ≫ K_Z.hom) ≫ πTot) ≫
        (uliftArrowIso X).hom) ≫ arrowEndpoint S 0) := by
    rw [Edge.map_edge, ← Equiv.apply_symm_apply SSet.yonedaEquiv (K_Z.edge z).edge,
      ← SSet.yonedaEquiv_comp, K_Z.yonedaEquiv_symm_edge z]
    simp only [Category.assoc, hSrc0]
    rfl
  have hK_iso : IsIso ((mapHomotopyCategory (πTot ≫ L.map (arrowEndpoint X 0))).map (homMk (K_Z.edge z))) :=
    isIso_homMk_of_edge_eq
      (Edge.mk' (SSet.yonedaEquiv ((((IntervalCorrespondence.intervalEdge z ≫ K_Z.hom) ≫ πTot) ≫
        (uliftArrowIso X).hom) ≫ arrowEndpoint S 0)))
      ((K_Z.edge z).map (πTot ≫ L.map (arrowEndpoint X 0))) hK_edge_eq.symm hK_iso_raw
  have hC2 : M_Z.targetInclusion ≫ πTot ≫ L.map (arrowEndpoint X 0) =
      pullback.fst pT (edgeEndpointPoint e_S 1) ≫ L.map (arrowEndpoint X 0) := by
    rw [← Category.assoc, hTgtπ]
  -- `pullback.fst pT (edgeEndpointPoint e_S 1) ≫ L.map (arrowEndpoint X 0)` is a categorical equivalence!
  have hCatSrc : categoricalEquivalences
      (pullback.fst pT (edgeEndpointPoint e_S 1) ≫ L.map (arrowEndpoint X 0)) := by
    let eFix : pullback pT (edgeEndpointPoint e_S 1) ≅
        fixedTargetArrowFiber (edgeEndpointPoint e_S 1) :=
      { hom := pullback.lift (pullback.fst _ _ ≫ (uliftArrowIso X).hom) (pullback.snd _ _)
          (by rw [Category.assoc, hTar, pullback.condition])
        inv := pullback.lift (pullback.fst _ _ ≫ (uliftArrowIso X).inv) (pullback.snd _ _)
          (by rw [Category.assoc, show (uliftArrowIso X).inv ≫ pT = arrowEndpoint S 1 by
                rw [Iso.inv_comp_eq]; exact hTar.symm, pullback.condition])
        hom_inv_id := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
              Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
              Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
    have hFac : pullback.fst pT (edgeEndpointPoint e_S 1) ≫ L.map (arrowEndpoint X 0) =
        eFix.hom ≫ arrowTargetPullbackSource (edgeEndpointPoint e_S 1) := by
      dsimp only [eFix, arrowTargetPullbackSource]
      rw [← Category.assoc, pullback.lift_fst, Category.assoc, hSrc0]
    rw [hFac]
    have ht₀_S : IsFinal S (edgeVertex e_S 1) := by
      rw [he1]; exact (isFinal_ulift_iff (X := X) (x := t₀)).2 ht₀
    have hSrcFix : categoricalEquivalences (arrowTargetPullbackSource (edgeEndpointPoint e_S 1)) := by
      have hComp : overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e_S 1) ≫
          arrowTargetPullbackSource (edgeEndpointPoint e_S 1) =
          simplicialOvercategoryProjection (edgeEndpointPoint e_S 1) :=
        overcategoryToFixedTargetArrowFiber_source (edgeEndpointPoint e_S 1)
      have hTriv : trivialKanFibrations (simplicialOvercategoryProjection (edgeEndpointPoint e_S 1)) :=
        (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection (edgeVertex e_S 1)).1 ht₀_S
      have hProj : categoricalEquivalences (simplicialOvercategoryProjection (edgeEndpointPoint e_S 1)) :=
        categoricalEquivalence_of_rlp_monomorphisms (by rwa [SSet.rlp_monomorphisms])
      exact categoricalEquivalences.of_precomp _ _
        (categoricalEquivalences_overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e_S 1))
        (hComp.symm ▸ hProj)
    have : IsIso eFix.hom := Iso.isIso_hom eFix
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso eFix.hom) hSrcFix
  have hEqvSrc : (mapHomotopyCategory
      (pullback.fst pT (edgeEndpointPoint e_S 1) ≫ L.map (arrowEndpoint X 0))).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hCatSrc
  have hFun : mapHomotopyCategory M_Z.targetInclusion ⋙
      mapHomotopyCategory (πTot ≫ L.map (arrowEndpoint X 0)) =
      mapHomotopyCategory (pullback.fst pT (edgeEndpointPoint e_S 1) ≫ L.map (arrowEndpoint X 0)) := by
    rw [← hC2]
    exact (congrArg Cat.Hom.toFunctor
      (SSet.hoFunctor.map_comp M_Z.targetInclusion (πTot ≫ L.map (arrowEndpoint X 0)))).symm
  have hEqvComp : (mapHomotopyCategory M_Z.targetInclusion ⋙
      mapHomotopyCategory (πTot ≫ L.map (arrowEndpoint X 0))).IsEquivalence :=
    hFun.symm ▸ hEqvSrc
  constructor
  · intro hIsoθ
    change IsIso ((mapHomotopyCategory (πTot ≫ L.map (arrowEndpoint X 0))).map (homMk θ_e)) at hIsoθ
    rw [← hPush] at hIsoθ
    have hIsoMap : IsIso ((mapHomotopyCategory M_Z.targetInclusion ⋙
        mapHomotopyCategory (πTot ≫ L.map (arrowEndpoint X 0))).map φ) :=
      @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hK_iso hIsoθ
    change IsIso φ
    exact isIso_of_reflects_iso φ (mapHomotopyCategory M_Z.targetInclusion ⋙
      mapHomotopyCategory (πTot ≫ L.map (arrowEndpoint X 0)))
  · intro hIsoφ
    have : IsIso φ := hIsoφ
    change IsIso ((mapHomotopyCategory (πTot ≫ L.map (arrowEndpoint X 0))).map (homMk θ_e))
    rw [← hPush]
    have hPhi : IsIso ((mapHomotopyCategory M_Z.targetInclusion ⋙
        mapHomotopyCategory (πTot ≫ L.map (arrowEndpoint X 0))).map φ) :=
      (mapHomotopyCategory M_Z.targetInclusion ⋙
        mapHomotopyCategory (πTot ≫ L.map (arrowEndpoint X 0))).map_isIso φ
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hK_iso hPhi

/-- For a final object `t₀` of `X`, `partAp hX t₀ : X ⟶ (partAC hX t₀).1` is a categorical
equivalence (via `etaleSliceFunctor_at_final_isIso`). -/
private theorem categoricalEquivalences_partAp_of_isFinal {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {t₀ : X _⦋0⦌} (ht₀ : IsFinal X t₀) :
    categoricalEquivalences (partAp hX t₀) := by
  let vT := (etaleSliceFunctor hX).app (op ⦋0⦌) (sliceBaseOpVertex t₀)
  let eL_T := (undercategoryVertexEdge (etaleVertex hX) vT).map EtaleSliceFunctor.lTopEt.{u}.ι
  have : IsIso (homMk (undercategoryVertexEdge (etaleVertex hX) vT)) :=
    etaleSliceFunctor_at_final_isIso hX ht₀
  have : IsIso (homMk eL_T) :=
    (mapHomotopyCategory EtaleSliceFunctor.lTopEt.{u}.ι).map_isIso
      (homMk (undercategoryVertexEdge (etaleVertex hX) vT))
  have hIsoCat : IsIso (homMk (eL_T.map LTop.{u}.ι)) :=
    (mapHomotopyCategory LTop.{u}.ι).map_isIso (homMk eL_T)
  let F := lTopEdgeInverseImage eL_T
  have hEqEdge : (eL_T.map LTop.{u}.ι).edge = SSet.yonedaEquiv (catInfinityEdgeOf F) := by
    change eL_T.edge.1 = SSet.yonedaEquiv ((catInfinity.edgeEquiv _ _).symm
      (catInfinity.edgeEquiv _ _ (coherentEdgeOfSimplex eL_T.edge.1))).val
    rw [Equiv.symm_apply_apply]
    exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
  have hIso2 : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (catInfinityEdgeOf F)))) :=
    isIso_homMk_of_edge_eq _ _ hEqEdge hIsoCat
  have : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) eL_T.edge.1)).1.Quasicategory :=
    (catInfinity.vertexEquiv _).2
  have : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) eL_T.edge.1)).1.Quasicategory :=
    (catInfinity.vertexEquiv _).2
  have hFT_cat : categoricalEquivalences F :=
    (isIso_homMk_catInfinity_iff_categoricalEquivalences F).1 hIso2
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ hFT_cat (categoricalEquivalences.of_isIso _))

set_option maxHeartbeats 2500000 in
/-- **Step 3d-B (`σ_U` 3-simplex square):**
From the 1-simplex `e_S ≫ σ_U : Δ[1] ⟶ S_U` (over `e_S : ULift.up U ⟶ ULift.up t₀`), constructs
the 3-simplex `σ : Δ[3] ⟶ largeCatInfinity` (`0 = qcPoint, 1 = X_qc, 2 = C_{t₀}, 3 = C_U`) and
deduces a natural isomorphism `θ_σ : Ho(L.map p_U) ≅ Ho(L.map p_{t₀} ≫ L.map F)` and an
isomorphism `e_t0 : a_t0 ≅ p_{t₀}(U')` in `Ho(L.obj C_{t₀})` satisfying
`homMk e_U ≫ θ_σ.hom.app (mk (ULift.up U')) = homMk e_γ ≫ F(homMk e_t0)`! -/
private theorem sigma_U_threeSimplex_square {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (U U' t₀ : X _⦋0⦌)
    (e_S : (Δ[1] : SSet.{u + 2}) ⟶ sliceBase X)
    (he0 : edgeVertex e_S 0 = ULift.up U) (he1 : edgeVertex e_S 1 = ULift.up t₀) :
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let S := sliceBase X
    let χCat := sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι
    let p : S ⟶ (largeCatInfinity.{u}).op :=
      (SSet.opFunctorCompOpFunctorIso.app S).inv ≫ SSet.opFunctor.map χCat
    let pAmb : S ⟶ ambientOppositeCatInfinity.{u + 1} := p ≫ catInfinity.oppositeIso.{u + 1}.hom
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
    ∀ (σ_U : S ⟶ S_U) (_hσ_U_sec : σ_U ≫ pullback.snd r_UX (sliceOverXOp hX) = 𝟙 S),
      let eAmb := e_S ≫ pAmb
      let C₀ := ambientOppositeEdgeSource eAmb
      let C₁ := ambientOppositeEdgeTarget eAmb
      let F := ambientOppositeEdgeFunctor eAmb
      have hC₀ : C₀ = partAC hX U := by
        dsimp only [C₀, ambientOppositeEdgeSource, eAmb]
        have hEq : edgeEndpointPoint (e_S ≫ pAmb) 0 = SSet.const (ULift.up U) ≫ pAmb := by
          dsimp only [edgeEndpointPoint]; rw [SSet.const_comp, ← he0]; rfl
        rw [hEq, SSet.const_comp, pAmb_app_ulift hX U, SSet.yonedaEquiv_const,
          Equiv.apply_symm_apply]
      have hC₁ : C₁ = partAC hX t₀ := by
        dsimp only [C₁, ambientOppositeEdgeTarget, eAmb]
        have hEq : edgeEndpointPoint (e_S ≫ pAmb) 1 = SSet.const (ULift.up t₀) ≫ pAmb := by
          dsimp only [edgeEndpointPoint]; rw [SSet.const_comp, ← he1]; rfl
        rw [hEq, SSet.const_comp, pAmb_app_ulift hX t₀, SSet.yonedaEquiv_const,
          Equiv.apply_symm_apply]
      let p_U' : (partAX_qc hX).1 ⟶ C₀.1 := partAp hX U ≫ eqToHom (congrArg Subtype.val hC₀.symm)
      let p_t0' : (partAX_qc hX).1 ⟶ C₁.1 := partAp hX t₀ ≫ eqToHom (congrArg Subtype.val hC₁.symm)
      let x_U : (simplicialOvercategory q_U) _⦋0⦌ :=
        (pullback.fst r_UX (sliceOverXOp hX)).app (op ⦋0⦌) (σ_U.app (op ⦋0⦌) (ULift.up U))
      let τ_U : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
        opTwoSimplex ((simplicialJoinStdIso.{u + 2} 0 1).inv ≫
          (simplicialOvercategoryHomEquiv q_U (Δ[0] : SSet.{u + 2}) (SSet.const x_U)).val)
      let γ : (Δ[1] : SSet.{u + 2}) ⟶ P_0_amb := e_S ≫ σ_U ≫ u_SU
      let τ_γ_amb : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
        (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          (simplicialOvercategoryHomEquiv
            (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))
            (Δ[1] : SSet.{u + 2}) (γ ≫ pullback.fst _ pAmb)).val
      let τ_γ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
        SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
          (SSet.yonedaEquiv τ_γ_amb)))
      ∃ (θ_σ : mapHomotopyCategory (L.map p_U') ≅ mapHomotopyCategory (L.map p_t0' ≫ L.map F))
        (h0_U : (SSet.yonedaEquiv τ_U).obj (thickObj 2 0) = qcPoint.{u})
        (h2_U : (SSet.yonedaEquiv τ_U).obj (thickObj 2 2) = C₀)
        (h0_γ : (SSet.yonedaEquiv τ_γ).obj (thickObj 2 0) = qcPoint.{u})
        (h1_γ : (SSet.yonedaEquiv τ_γ).obj (thickObj 2 1) = C₁)
        (h2_γ : (SSet.yonedaEquiv τ_γ).obj (thickObj 2 2) = C₀)
        (u : (catInfinity.lift C₀) _⦋0⦌) (a_t0 : (catInfinity.lift C₁) _⦋0⦌)
        (e_U : Edge u ((L.map p_U').app (op ⦋0⦌) (ULift.up U')))
        (e_γ : Edge u ((L.map F).app (op ⦋0⦌) a_t0))
        (e_t0 : Edge a_t0 ((L.map p_t0').app (op ⦋0⦌) (ULift.up U'))),
        e_U.edge = (evalPointHom C₀).app (op ⦋1⦌) (twoSimplexHomEdge1 τ_U h0_U h2_U) ∧
        e_γ.edge = (evalPointHom C₀).app (op ⦋1⦌) (twoSimplexHomEdge1 τ_γ h0_γ h2_γ) ∧
        a_t0 = (evalPointHom C₁).app (op ⦋0⦌) ((eqToHom (by rw [h0_γ, h1_γ]) :
          ((SSet.yonedaEquiv τ_γ).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
            (SSet.yonedaEquiv τ_γ).obj (thickObj 2 1)) ⟶ (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)).app (op ⦋0⦌)
          (((SSet.yonedaEquiv τ_γ).map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide))))) ∧
        IsIso (homMk e_t0) ∧
        homMk e_U ≫ θ_σ.hom.app (HomotopyCategory.mk (ULift.up U')) =
          homMk e_γ ≫ (mapHomotopyCategory (L.map F)).map (homMk e_t0) := by
  intro L S χCat p pAmb q_U r_UX r_U0 S_U P_0_amb u_SU σ_U hσ_U_sec eAmb C₀ C₁ F hC₀ hC₁
    p_U' p_t0' x_U τ_U γ τ_γ_amb τ_γ
  let s_1 : (Δ[1] : SSet.{u + 2}) ⟶ simplicialOvercategory q_U :=
    e_S ≫ σ_U ≫ pullback.fst r_UX (sliceOverXOp hX)
  let σ_amb : (Δ[3] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    (simplicialJoinStdIso.{u + 2} 1 1).inv ≫
      (simplicialOvercategoryHomEquiv q_U (Δ[1] : SSet.{u + 2}) s_1).val
  let σ : (Δ[3] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := opThreeSimplex σ_amb
  have hs1_proj : s_1 ≫ simplicialOvercategoryProjection q_U = eAmb := by
    dsimp only [s_1, eAmb]
    rw [Category.assoc, Category.assoc,
      ← simplicialOvercategoryRestrict_projection (stdSimplex.δ (1 : Fin 2))
        (edgePosetDiagram_δ_one (SSet.const U' : qcPoint.{u}.1 ⟶ (partAX_qc hX).1)),
      ← Category.assoc (pullback.fst r_UX (sliceOverXOp hX)), pullback.condition,
      Category.assoc, reassoc_of% hσ_U_sec, sliceOverXOp_projection hX]
    simp only [pAmb, p, χCat, S, Category.assoc]
  have hσ_inl : simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[1] ≫
      (simplicialOvercategoryHomEquiv q_U (Δ[1] : SSet.{u + 2}) s_1).val = eAmb := by
    rw [← hs1_proj]
    exact (simplicialOvercategoryProjection_homEquiv q_U s_1).symm
  have hσ_inr : simplicialJoinInr (Δ[1] : SSet.{u + 2}) Δ[1] ≫
      (simplicialOvercategoryHomEquiv q_U (Δ[1] : SSet.{u + 2}) s_1).val = q_U :=
    (simplicialOvercategoryHomEquiv q_U (Δ[1] : SSet.{u + 2}) s_1).property
  have hMapInl {k : ℕ} (f : (Δ[k] : SSet.{u + 2}) ⟶ Δ[1]) (g : ⦋k⦌ ⟶ ⦋3⦌)
      (hg : f ≫ simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[1] ≫ (simplicialJoinStdIso.{u + 2} 1 1).hom =
        stdSimplex.map g) :
      stdSimplex.map g ≫ σ_amb = f ≫ eAmb := by
    rw [← hg]; dsimp only [σ_amb]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, hσ_inl]
  have hMapInr {k : ℕ} (f : (Δ[k] : SSet.{u + 2}) ⟶ Δ[1]) (g : ⦋k⦌ ⟶ ⦋3⦌)
      (hg : f ≫ simplicialJoinInr (Δ[1] : SSet.{u + 2}) Δ[1] ≫ (simplicialJoinStdIso.{u + 2} 1 1).hom =
        stdSimplex.map g) :
      stdSimplex.map g ≫ σ_amb = f ≫ q_U := by
    rw [← hg]; dsimp only [σ_amb]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, hσ_inr]
  have hJoinPt (i : Fin 4) (A : SmallQuasicategory.{u + 1})
      (hi : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[3]) ≫ σ_amb =
        SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A))) :
      (SSet.yonedaEquiv σ).obj (thickObj 3 i.rev) = A := by
    have hV : (SSet.yonedaEquiv σ_amb).obj (thickObj 3 i) = op A := by
      have h1 := congrArg SSet.yonedaEquiv hi
      rw [SSet.yonedaEquiv_const] at h1
      have h2 := congrArg (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}) h1
      rw [Equiv.apply_symm_apply] at h2
      have h3 : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[3]) =
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ i) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        apply stdSimplex.obj₀Equiv.injective; rfl
      rw [h3, yonedaEquiv_stdSimplex_map_comp_nerve] at h2
      exact (coherentNerveVertexEquiv_eval _).symm.trans h2
    rw [opThreeSimplex_obj σ_amb i.rev, Fin.rev_rev, hV]
  have hConstEq (k : Fin 4) : (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[3]) =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ k) := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply stdSimplex.obj₀Equiv.injective; rfl
  have hσ_obj0 : (SSet.yonedaEquiv σ).obj (thickObj 3 0) = qcPoint.{u} := by
    refine hJoinPt 3 qcPoint.{u} ?_
    rw [hConstEq 3, hMapInr (stdSimplex.δ (0 : Fin 2)) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3) (by
      rw [simplicialJoinStdIso_inr, stdSimplex_δ_eq_map, ← stdSimplex.map_comp]
      exact congrArg stdSimplex.map (by ext j; fin_cases j; rfl))]
    exact edgePosetDiagram_δ_zero _
  have hσ_obj1 : (SSet.yonedaEquiv σ).obj (thickObj 3 1) = partAX_qc hX := by
    refine hJoinPt 2 (partAX_qc hX) ?_
    rw [hConstEq 2, hMapInr (stdSimplex.δ (1 : Fin 2)) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2) (by
      rw [simplicialJoinStdIso_inr, stdSimplex_δ_eq_map, ← stdSimplex.map_comp]
      exact congrArg stdSimplex.map (by ext j; fin_cases j; rfl))]
    exact edgePosetDiagram_δ_one _
  have hσ_obj2 : (SSet.yonedaEquiv σ).obj (thickObj 3 2) = C₁ := by
    refine hJoinPt 1 C₁ ?_
    rw [hConstEq 1, hMapInl (stdSimplex.δ (0 : Fin 2)) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1) (by
      rw [simplicialJoinStdIso_inl, stdSimplex_δ_eq_map, ← stdSimplex.map_comp]
      exact congrArg stdSimplex.map (by ext j; fin_cases j; rfl))]
    rw [← edgeEndpointPoint_one eAmb]
    apply SSet.yonedaEquiv.injective
    apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
    rw [SSet.yonedaEquiv_const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C₁)),
      Equiv.apply_symm_apply]
    exact (Opposite.op_unop _).symm
  have hσ_obj3 : (SSet.yonedaEquiv σ).obj (thickObj 3 3) = C₀ := by
    refine hJoinPt 0 C₀ ?_
    rw [hConstEq 0, hMapInl (stdSimplex.δ (1 : Fin 2)) (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) (by
      rw [simplicialJoinStdIso_inl, stdSimplex_δ_eq_map, ← stdSimplex.map_comp]
      exact congrArg stdSimplex.map (by ext j; fin_cases j; rfl))]
    rw [← edgeEndpointPoint_zero eAmb]
    apply SSet.yonedaEquiv.injective
    apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
    rw [SSet.yonedaEquiv_const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C₀)),
      Equiv.apply_symm_apply]
    exact (Opposite.op_unop _).symm
  -- Edges of `σ`:
  have hσ_f01 : stdSimplex.map (simplexEdge (0 : Fin 4) 1 (by decide)) ≫ σ =
      catInfinityEdgeOf (SSet.const U' : qcPoint.{u}.1 ⟶ (partAX_qc hX).1) := by
    rw [opThreeSimplex_edge σ_amb 0 1 (by decide)]
    change opOneSimplex (stdSimplex.map (simplexEdge (2 : Fin 4) 3 (by decide)) ≫ σ_amb) = _
    rw [hMapInr (𝟙 Δ[1]) (simplexEdge (2 : Fin 4) 3 (by decide)) (by
      rw [Category.id_comp, simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map (by ext j; fin_cases j <;> rfl)), Category.id_comp]
    exact edgePosetDiagram_eq_opEdge (SSet.const U' : qcPoint.{u}.1 ⟶ (partAX_qc hX).1)
  have hσ_f23 : stdSimplex.map (simplexEdge (2 : Fin 4) 3 (by decide)) ≫ σ = catInfinityEdgeOf F := by
    rw [opThreeSimplex_edge σ_amb 2 3 (by decide)]
    change opOneSimplex (stdSimplex.map (simplexEdge (0 : Fin 4) 1 (by decide)) ≫ σ_amb) = _
    rw [hMapInl (𝟙 Δ[1]) (simplexEdge (0 : Fin 4) 1 (by decide)) (by
      rw [Category.id_comp, simplicialJoinStdIso_inl]
      exact congrArg stdSimplex.map (by ext j; fin_cases j <;> rfl)), Category.id_comp]
    exact opOneSimplex_eq_catInfinityEdgeOf_ambientOppositeEdgeFunctor eAmb
  have hCrossEdge (j : Fin 2) (V : X _⦋0⦌) (hVj : edgeVertex e_S j = ULift.up V)
      (C' : SmallQuasicategory.{u + 1}) (hC' : C' = partAC hX V) :
      stdSimplex.map (simplexEdge j.castSucc.castSucc (2 : Fin 4) (by change j.val ≤ 2; omega)) ≫ σ_amb =
        edgePosetDiagram (A := partAX_qc hX) (B := C') (partAp hX V ≫ eqToHom (congrArg Subtype.val hC'.symm)) := by
    have hEqEdge : stdSimplex.map (simplexEdge j.castSucc.castSucc (2 : Fin 4) (by change j.val ≤ 2; omega)) ≫ σ_amb =
        overcategoryVertexEdgeMap ((sliceOverXOp hX).app (op ⦋0⦌) (ULift.up V)) := by
      have hPtS : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) ≫
          s_1 ≫ r_UX = SSet.const ((sliceOverXOp hX).app (op ⦋0⦌) (ULift.up V)) := by
        dsimp only [s_1]
        rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc σ_U, hσ_U_sec,
          Category.id_comp, ← Category.assoc]
        have hE : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) ≫ e_S =
            SSet.const (ULift.up V) := by
          rw [← hVj]; apply SSet.yonedaEquiv.injective; rw [SSet.const_comp, SSet.yonedaEquiv_const]
        rw [hE, SSet.const_comp]
      have hMap : stdSimplex.map (simplexEdge j.castSucc.castSucc (2 : Fin 4) (by change j.val ≤ 2; omega)) ≫ σ_amb =
          (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
            simplicialJoinBifunctor.map (SSet.const (stdSimplex.obj₀Equiv.symm j) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
            (simplicialOvercategoryHomEquiv q_U (Δ[1] : SSet.{u + 2}) s_1).val := by
        dsimp only [σ_amb]
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        have hC0 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) =
            (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply stdSimplex.obj₀Equiv.injective; rfl
        rw [← hC0, stdSimplex_δ_eq_map,
          simplicialJoinStdIso_naturality.{u + 2} (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (SimplexCategory.δ 1)]
        congr 1
        exact congrArg stdSimplex.map (by ext k; fin_cases j <;> fin_cases k <;> rfl)
      rw [hMap]
      have hBif : simplicialJoinBifunctor.map
            ((SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) ×ₘ stdSimplex.δ (1 : Fin 2)) =
          simplicialJoinBifunctor.map (SSet.const (stdSimplex.obj₀Equiv.symm j) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 2}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
        rw [← CategoryTheory.Functor.map_comp]; congr 1
      rw [hBif, Category.assoc,
        ← simplicialOvercategoryHomEquiv_restrict (stdSimplex.δ (1 : Fin 2))
          (edgePosetDiagram_δ_one (SSet.const U' : qcPoint.{u}.1 ⟶ (partAX_qc hX).1)) s_1,
        ← simplicialOvercategoryHomEquiv_naturality
          (coherentUnstraighteningNervePoint (coefficientObject (partAX_qc hX)))
          (SSet.const (stdSimplex.obj₀Equiv.symm j)) (s_1 ≫ r_UX),
        hPtS]
      dsimp only [overcategoryVertexEdgeMap]
      congr 1
      rw [simplicialOvercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero]
    rw [hEqEdge, (sliceOverXOp_vertex_edge hX V).2.1]
    subst hC'; simp only [eqToHom_refl, Category.comp_id]; dsimp only [partAp]
  have hσ_f12 : stdSimplex.map (simplexEdge (1 : Fin 4) 2 (by decide)) ≫ σ = catInfinityEdgeOf p_t0' := by
    rw [opThreeSimplex_edge σ_amb 1 2 (by decide)]
    change opOneSimplex (stdSimplex.map (simplexEdge (1 : Fin 2).castSucc.castSucc 2 (by change (1 : Fin 2).val ≤ 2; omega)) ≫ σ_amb) = _
    rw [hCrossEdge 1 t₀ he1 C₁ hC₁]
    exact edgePosetDiagram_eq_opEdge p_t0'
  have hσ_f13 : stdSimplex.map (simplexEdge (1 : Fin 4) 3 (by decide)) ≫ σ = catInfinityEdgeOf p_U' := by
    rw [opThreeSimplex_edge σ_amb 1 3 (by decide)]
    change opOneSimplex (stdSimplex.map (simplexEdge (0 : Fin 2).castSucc.castSucc 2 (by change (0 : Fin 2).val ≤ 2; omega)) ≫ σ_amb) = _
    rw [hCrossEdge 0 U he0 C₀ hC₀]
    exact edgePosetDiagram_eq_opEdge p_U'
  -- Apply `threeSimplex_evalPoint_natIso_general`!
  obtain ⟨θ_σ, u, a_t0, eU_raw, e_γ, e_t0_raw, heU_raw, heγ_raw, he_t0_raw, he_t0_iso, hEq_raw⟩ :=
    threeSimplex_evalPoint_natIso_general σ hσ_obj0 hσ_obj1 hσ_obj2 hσ_obj3
      (SSet.const U') p_t0' p_U' F hσ_f01 hσ_f12 hσ_f13 hσ_f23
  -- Identify `δ 2 ≫ σ = τ_U` and `δ 1 ≫ σ = τ_γ`!
  have hFace2 : stdSimplex.δ (2 : Fin 4) ≫ σ = τ_U := by
    rw [opThreeSimplex_face, show (2 : Fin 4).rev = 1 from rfl]
    dsimp only [τ_U, σ_amb]; congr 1
    have hMap : stdSimplex.δ (1 : Fin 4) ≫ (simplicialJoinStdIso.{u + 2} 1 1).inv =
        (simplicialJoinStdIso.{u + 2} 0 1).inv ≫
          simplicialJoinBifunctor.map (SSet.const (stdSimplex.obj₀Equiv.symm 0) ×ₘ 𝟙 (Δ[1] : SSet.{u + 2})) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      have hC0 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) =
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        apply stdSimplex.obj₀Equiv.injective; rfl
      rw [← hC0, ← CategoryTheory.Functor.map_id stdSimplex ⦋1⦌,
        simplicialJoinStdIso_naturality.{u + 2} (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋1⦌),
        stdSimplex_δ_eq_map]
      congr 1; exact congrArg stdSimplex.map (by ext k; fin_cases k <;> rfl)
    rw [← Category.assoc, hMap, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality q_U _ s_1]
    have hPt0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) ≫ s_1 =
        SSet.const x_U := by
      dsimp only [s_1, x_U]
      have hE0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) ≫ e_S =
          SSet.const (ULift.up U) := by
        rw [← he0]; apply SSet.yonedaEquiv.injective; rw [SSet.const_comp, SSet.yonedaEquiv_const]
      rw [← Category.assoc, hE0, SSet.const_comp]; rfl
    rw [hPt0]
  have hFace1 : stdSimplex.δ (1 : Fin 4) ≫ σ = τ_γ := by
    change stdSimplex.δ (1 : Fin 4) ≫ opThreeSimplex σ_amb = opTwoSimplex τ_γ_amb
    rw [opThreeSimplex_face, show (1 : Fin 4).rev = 2 from rfl]
    dsimp only [τ_γ_amb, σ_amb]; congr 1
    have hMap : stdSimplex.δ (2 : Fin 4) ≫ (simplicialJoinStdIso.{u + 2} 1 1).inv =
        (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 2}) ×ₘ stdSimplex.δ (0 : Fin 2)) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
        ← CategoryTheory.Functor.map_id stdSimplex ⦋1⦌,
        stdSimplex_δ_eq_map (i := (2 : Fin 4)), stdSimplex_δ_eq_map (i := (0 : Fin 2)),
        simplicialJoinStdIso_naturality.{u + 2} (𝟙 ⦋1⦌) (SimplexCategory.δ 0)]
      congr 1; exact congrArg stdSimplex.map (by ext k; fin_cases k <;> rfl)
    rw [← Category.assoc, hMap, Category.assoc,
      ← simplicialOvercategoryHomEquiv_restrict (stdSimplex.δ (0 : Fin 2)) (edgePosetDiagram_δ_zero _) s_1]
    have hGammaFst : γ ≫ pullback.fst _ pAmb = s_1 ≫ r_U0 := by
      dsimp only [γ, u_SU, s_1]; rw [Category.assoc, Category.assoc, pullback.lift_fst,
        Category.assoc, Category.assoc]
    rw [hGammaFst]
  have h0_U : (SSet.yonedaEquiv τ_U).obj (thickObj 2 0) = qcPoint.{u} := by
    rw [← hFace2, stdSimplex_δ_eq_map, yonedaEquiv_stdSimplex_map_comp_nerve]; exact hσ_obj0
  have h2_U : (SSet.yonedaEquiv τ_U).obj (thickObj 2 2) = C₀ := by
    rw [← hFace2, stdSimplex_δ_eq_map, yonedaEquiv_stdSimplex_map_comp_nerve]; exact hσ_obj3
  have h0_γ : (SSet.yonedaEquiv τ_γ).obj (thickObj 2 0) = qcPoint.{u} := by
    rw [← hFace1, stdSimplex_δ_eq_map, yonedaEquiv_stdSimplex_map_comp_nerve]; exact hσ_obj0
  have h1_γ : (SSet.yonedaEquiv τ_γ).obj (thickObj 2 1) = C₁ := by
    rw [← hFace1, stdSimplex_δ_eq_map, yonedaEquiv_stdSimplex_map_comp_nerve]; exact hσ_obj2
  have h2_γ : (SSet.yonedaEquiv τ_γ).obj (thickObj 2 2) = C₀ := by
    rw [← hFace1, stdSimplex_δ_eq_map, yonedaEquiv_stdSimplex_map_comp_nerve]; exact hσ_obj3
  have ha_t0_eq : a_t0 = (evalPointHom C₁).app (op ⦋0⦌) ((eqToHom (by rw [h0_γ, h1_γ]) :
      ((SSet.yonedaEquiv τ_γ).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
        (SSet.yonedaEquiv τ_γ).obj (thickObj 2 1)) ⟶ (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)).app (op ⦋0⦌)
      (((SSet.yonedaEquiv τ_γ).map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌)
        (thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide))))) := by
    rw [← e_t0_raw.src_eq, he_t0_raw]
    change (catInfinity.lift C₁).map (SimplexCategory.δ (1 : Fin 2)).op
      ((evalPointHom C₁).app (op ⦋1⦌) (twoSimplexHomEdge1 (stdSimplex.δ (3 : Fin 4) ≫ σ) _ _)) = _
    rw [← NatTrans.naturality_apply]
    congr 1
    dsimp only [twoSimplexHomEdge1]
    rw [← NatTrans.naturality_apply]
    change (eqToHom _ : ((SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ σ)).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
        (SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ σ)).obj (thickObj 2 2)) ⟶
        (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)).app (op ⦋0⦌)
      (((SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ σ)).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
        (SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ σ)).obj (thickObj 2 2)).δ (1 : Fin 2)
        (twoSimplexHomEdge (stdSimplex.δ (3 : Fin 4) ≫ σ)).edge) = _
    rw [(twoSimplexHomEdge (stdSimplex.δ (3 : Fin 4) ≫ σ)).src_eq]
    have hFaceEq : ∀ {τ₁ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}}
        (hτ : τ₁ = stdSimplex.δ (1 : Fin 4) ≫ σ)
        (h0a : (SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ σ)).obj (thickObj 2 0) = qcPoint.{u})
        (h2a : (SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ σ)).obj (thickObj 2 2) = C₁)
        (h0b : (SSet.yonedaEquiv τ₁).obj (thickObj 2 0) = qcPoint.{u})
        (h1b : (SSet.yonedaEquiv τ₁).obj (thickObj 2 1) = C₁),
        (eqToHom (by rw [h0a, h2a]) :
          ((SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ σ)).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
            (SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ σ)).obj (thickObj 2 2)) ⟶
          (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)).app (op ⦋0⦌)
          (((SSet.yonedaEquiv (stdSimplex.δ (3 : Fin 4) ≫ σ)).map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide)))) =
        (eqToHom (by rw [h0b, h1b]) :
          ((SSet.yonedaEquiv τ₁).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
            (SSet.yonedaEquiv τ₁).obj (thickObj 2 1)) ⟶
          (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)).app (op ⦋0⦌)
          (((SSet.yonedaEquiv τ₁).map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide)))) := by
      rintro _ rfl h0a h2a h0b h1b
      have h3 := yonedaEquiv_stdSimplex_map_comp_nerve (SimplexCategory.δ (3 : Fin 4)) σ
      have h1 := yonedaEquiv_stdSimplex_map_comp_nerve (SimplexCategory.δ (1 : Fin 4)) σ
      have hCmp : ∀ {F₃ F₁ : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ catInfinitySimplicial.{u + 1}}
          (hF3 : F₃ = cosimplicialThickening.map (SimplexCategory.δ (3 : Fin 4)) ≫ SSet.yonedaEquiv σ)
          (hF1 : F₁ = cosimplicialThickening.map (SimplexCategory.δ (1 : Fin 4)) ≫ SSet.yonedaEquiv σ)
          (ha0 : F₃.obj (thickObj 2 0) = qcPoint.{u}) (ha2 : F₃.obj (thickObj 2 2) = C₁)
          (hb0 : F₁.obj (thickObj 2 0) = qcPoint.{u}) (hb1 : F₁.obj (thickObj 2 1) = C₁),
          (eqToHom (by rw [ha0, ha2]) : (F₃.obj (thickObj 2 0) ⟶[SSet.{u + 2}] F₃.obj (thickObj 2 2)) ⟶
            (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)).app (op ⦋0⦌)
            ((F₃.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
              (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide)))) =
          (eqToHom (by rw [hb0, hb1]) : (F₁.obj (thickObj 2 0) ⟶[SSet.{u + 2}] F₁.obj (thickObj 2 1)) ⟶
            (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)).app (op ⦋0⦌)
            ((F₁.map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌)
              (thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide)))) := by
        rintro _ _ rfl rfl ha0 ha2 hb0 hb1
        have h0s : (SSet.yonedaEquiv σ).obj (thickObj 3 0) = qcPoint.{u} := ha0
        have h2s : (SSet.yonedaEquiv σ).obj (thickObj 3 2) = C₁ := ha2
        refine congrArg ((eqToHom (by rw [h0s, h2s]) :
            ((SSet.yonedaEquiv σ).obj (thickObj 3 0) ⟶[SSet.{u + 2}] (SSet.yonedaEquiv σ).obj (thickObj 3 2)) ⟶
            (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)).app (op ⦋0⦌))
          (congrArg (((SSet.yonedaEquiv σ).map (thickObj 3 0) (thickObj 3 2)).app (op ⦋0⦌)) ?_)
        apply ComposableArrows.ext₀
        apply SimplicialThickening.Path.ext
        ext ⟨t⟩
        fin_cases t
        · exact ⟨fun _ => ⟨⟨0⟩, Or.inl rfl, rfl⟩, fun _ => ⟨⟨0⟩, Or.inl rfl, rfl⟩⟩
        · exact ⟨by rintro ⟨a, rfl | rfl, h'⟩ <;> exact absurd (congrArg (fun z => z.down.val) h') (by decide),
                 by rintro ⟨a, rfl | rfl, h'⟩ <;> exact absurd (congrArg (fun z => z.down.val) h') (by decide)⟩
        · exact ⟨fun _ => ⟨⟨1⟩, Or.inr rfl, rfl⟩, fun _ => ⟨⟨2⟩, Or.inr rfl, rfl⟩⟩
        · exact ⟨by rintro ⟨a, rfl | rfl, h'⟩ <;> exact absurd (congrArg (fun z => z.down.val) h') (by decide),
                 by rintro ⟨a, rfl | rfl, h'⟩ <;> exact absurd (congrArg (fun z => z.down.val) h') (by decide)⟩
      exact hCmp h3 h1 h0a h2a h0b h1b
    exact hFaceEq hFace1.symm
      (by rw [stdSimplex_δ_eq_map, yonedaEquiv_stdSimplex_map_comp_nerve]; exact hσ_obj0)
      (by rw [stdSimplex_δ_eq_map, yonedaEquiv_stdSimplex_map_comp_nerve]; exact hσ_obj2) h0_γ h1_γ
  have hEdgeEq : ∀ {σ₁ σ₂ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}} (hσ : σ₁ = σ₂)
      (ha1 : (SSet.yonedaEquiv σ₁).obj (thickObj 2 0) = qcPoint.{u})
      (hb1 : (SSet.yonedaEquiv σ₁).obj (thickObj 2 2) = C₀)
      (ha2 : (SSet.yonedaEquiv σ₂).obj (thickObj 2 0) = qcPoint.{u})
      (hb2 : (SSet.yonedaEquiv σ₂).obj (thickObj 2 2) = C₀),
      (evalPointHom C₀).app (op ⦋1⦌) (twoSimplexHomEdge1 σ₁ ha1 hb1) =
        (evalPointHom C₀).app (op ⦋1⦌) (twoSimplexHomEdge1 σ₂ ha2 hb2) := by
    rintro _ _ rfl _ _ _ _; rfl
  have hPtU : (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ (partAX_qc hX).1).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = U' := by simp
  have hCastPt : ∀ {x y : (partAX_qc hX).1 _⦋0⦌} (hxy : x = y)
      (eU : Edge u ((L.map p_U').app (op ⦋0⦌) (ULift.up x)))
      (et0 : Edge a_t0 ((L.map p_t0').app (op ⦋0⦌) (ULift.up x))),
      IsIso (homMk et0) →
      homMk eU ≫ θ_σ.hom.app (HomotopyCategory.mk (ULift.up x)) =
        homMk e_γ ≫ (mapHomotopyCategory (L.map F)).map (homMk et0) →
      ∃ (eU' : Edge u ((L.map p_U').app (op ⦋0⦌) (ULift.up y)))
        (et0' : Edge a_t0 ((L.map p_t0').app (op ⦋0⦌) (ULift.up y))),
        eU'.edge = eU.edge ∧ IsIso (homMk et0') ∧
        homMk eU' ≫ θ_σ.hom.app (HomotopyCategory.mk (ULift.up y)) =
          homMk e_γ ≫ (mapHomotopyCategory (L.map F)).map (homMk et0') := by
    rintro _ _ rfl eU et0 hi he; exact ⟨eU, et0, rfl, hi, he⟩
  obtain ⟨e_U, e_t0, he_U_eq, he_t0_iso', hEq'⟩ := hCastPt hPtU eU_raw e_t0_raw he_t0_iso hEq_raw
  exact ⟨θ_σ, h0_U, h2_U, h0_γ, h1_γ, h2_γ, u, a_t0, e_U, e_γ, e_t0,
    he_U_eq.trans (heU_raw.trans (hEdgeEq hFace2 _ _ h0_U h2_U)),
    heγ_raw.trans (hEdgeEq hFace1 _ _ h0_γ h2_γ),
    ha_t0_eq, he_t0_iso', hEq'⟩

end Step3dHelpers

end

end HigherToposTheory.EtaleSliceFullFaithfulness
