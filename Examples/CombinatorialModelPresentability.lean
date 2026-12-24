module

import HigherToposTheory.Chapter5.CombinatorialModelPresentability

/-!
# Examples for combinatorial simplicial model presentations (HTT Proposition A.3.7.6)

This file provides concrete positive and negative/boundary witnesses exercising
`HigherToposTheory.CombinatorialModelPresentability`:

1. **Positive + boundary witness for `spaces.{0}`**:
   - `spaces.{0}` is locally `0`-small (`isLocallySmallQuasicategory_spaces`), yet not `0`-small
     (`not_small_spaces`).
   - `kanBifibrantNerveIsoSpaces.{0}` recovers `spaces.{0}` strictly as the bifibrant simplicial
     nerve of the left proper combinatorial simplicial model category `U KanModelSSet.{0}`.
2. **Positive witness — empty localization of `spaces.{0}`**:
   - `exists_combinatorialSimplicialModel_of_smallSpacesLocalization.{0} ∅` produces a left proper
     combinatorial simplicial localization whose bifibrant nerve is locally `0`-small and admits
     all `0`-small colimits.
3. **Positive + negative/boundary witness — nontrivial Bousfield localization of `KanModelSSet.{0}`**:
   - Localizing `U KanModelSSet.{0}` at the boundary inclusion `∂Δ[1] ⟶ Δ[1]` yields a left proper
     combinatorial simplicial model category whose bifibrant nerve is strictly isomorphic to the
     reflective full subcategory of `{∂Δ[1] ⟶ Δ[1]}`-local Kan complexes.
   - The terminal Kan complex `pt` IS local (positive witness), whereas the discrete two-point Kan
     complex `twoPoints` is NOT local (negative witness showing the localization is a proper
     reflective subcategory).
4. **Positive witnesses — projective simplicial presheaves and Dugger presentation**:
   - `exists_combinatorialSimplicialModel_of_smallDiagramLocalization (Discrete PUnit.{1})`
   - `exists_duggerPresentation_of_combinatorial SSet.{0}` (for `kanQuillenModelCategory.{0}`).
-/

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits
open MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.CombinatorialModelPresentability
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

namespace CombinatorialModelPresentabilityExamples

/-! ### 1. Positive + boundary witness: `spaces.{0}` is locally small, not small, and presented by `KanModelSSet.{0}` -/

example :
    IsLocallySmallQuasicategory.{0, 1} spaces.{0} ∧
    ¬ Small.{0} (spaces.{0} _⦋0⦌) ∧
    (letI : Category.{0} KanModelSSet.{0} := kanModelSSetCategory.{0}
     letI : EnrichedOrdinaryCategory SSet.{0} KanModelSSet.{0} := kanModelSSetEnriched.{0}
     letI : ModelCategory (ForgetEnrichment SSet.{0} KanModelSSet.{0}) := kanQuillenForgetModel.{0}
     Nonempty (SplitUniverseQuillen.ObjectPresentation.nerve
       (SplitUniverseQuillen.BifibrantCategory KanModelSSet.{0}) ≅ spaces.{0})) :=
  ⟨isLocallySmallQuasicategory_spaces.{0}, not_small_spaces.{0}, ⟨kanBifibrantNerveIsoSpaces.{0}⟩⟩

/-! ### 2. Positive witness: empty localization of `spaces.{0}` -/

example :
    letI : Category.{0} KanModelSSet.{0} := kanModelSSetCategory.{0}
    letI : EnrichedOrdinaryCategory SSet.{0} KanModelSSet.{0} := kanModelSSetEnriched.{0}
    letI : ModelCategory (ForgetEnrichment SSet.{0} KanModelSSet.{0}) := kanQuillenForgetModel.{0}
    ∃ loc : LeftBousfieldLocalization (ForgetEnrichment SSet.{0} KanModelSSet.{0}),
      IsCombinatorialModelCategory.{0}
        (ForgetEnrichment SSet.{0} (ModelStructureChange.WithModel KanModelSSet.{0} loc.model)) ∧
      IsSimplicialModelCategory.{0}
        (ForgetEnrichment SSet.{0} (ModelStructureChange.WithModel KanModelSSet.{0} loc.model)) ∧
      IsLeftProper
        (ForgetEnrichment SSet.{0} (ModelStructureChange.WithModel KanModelSSet.{0} loc.model)) ∧
      IsLocallySmallQuasicategory.{0, 1}
        (SplitUniverseQuillen.ObjectPresentation.nerve
          (SplitUniverseQuillen.BifibrantCategory
            (ModelStructureChange.WithModel KanModelSSet.{0} loc.model))) ∧
      PresheafAmbient.AdmitsSmallColimits.{0, 1}
        (SplitUniverseQuillen.ObjectPresentation.nerve
          (SplitUniverseQuillen.BifibrantCategory
            (ModelStructureChange.WithModel KanModelSSet.{0} loc.model))) := by
  let : Category.{0} KanModelSSet.{0} := kanModelSSetCategory.{0}
  let : EnrichedOrdinaryCategory SSet.{0} KanModelSSet.{0} := kanModelSSetEnriched.{0}
  let : ModelCategory (ForgetEnrichment SSet.{0} KanModelSSet.{0}) := kanQuillenForgetModel.{0}
  let E : Set ((Δ[1] : SSet.{1}) ⟶ SplitUniverseQuillen.ObjectPresentation.nerve
      (SplitUniverseQuillen.BifibrantCategory KanModelSSet.{0})) := ∅
  obtain ⟨loc, hComb, hSimp, hLP, -, -, hLocSmall, hCol⟩ :=
    exists_combinatorialSimplicialModel_of_smallSpacesLocalization.{0} E
  exact ⟨loc, hComb, hSimp, hLP, hLocSmall, hCol⟩

/-! ### 3. Positive + negative/boundary witness: nontrivial Bousfield localization at `∂Δ[1] ⟶ Δ[1]` -/

private abbrev endpoints : (∂Δ[1] : SSet.{0}) ⟶ Δ[1] := (boundary 1).ι
private abbrev twoPoints : SSet.{0} := (Functor.const _).obj Bool
private abbrev ptSpace : SSet.{0} := (Functor.const _).obj PUnit.{1}

private theorem boundary_constant {n : SimplexCategory} (x : (∂Δ[1] : SSet.{0}).obj (op n))
    (i j : Fin (n.len + 1)) : stdSimplex.asOrderHom x.1 i = stdSimplex.asOrderHom x.1 j := by
  by_contra h
  refine x.2 fun k ↦ ?_
  by_cases hk : stdSimplex.asOrderHom x.1 i = k
  · exact ⟨i, hk⟩
  · exact ⟨j, by omega⟩

private def namePoints : (∂Δ[1] : SSet.{0}) ⟶ twoPoints where
  app n := ↾fun x ↦ decide (stdSimplex.asOrderHom x.1 0 = 0)
  naturality m n φ := by
    ext x
    exact congrArg (fun k ↦ decide (k = 0)) (boundary_constant x (φ.unop.toOrderHom 0) 0)

private theorem namePoints_not_extend (g : (Δ[1] : SSet.{0}) ⟶ twoPoints) :
    endpoints ≫ g ≠ namePoints := by
  intro h
  have hv (k : Fin 2) : SSet.yonedaEquiv g = decide (k = 0) := by
    let x : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm k
    have hk : x ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
      intro hs
      obtain ⟨a, ha⟩ := hs (k + 1)
      have hk : k = k + 1 := ha
      omega
    have h₁ : g.app (op ⦋0⦌) x = decide (k = 0) :=
      congrArg (fun f : (∂Δ[1] : SSet.{0}) ⟶ twoPoints ↦ f.app (op ⦋0⦌) ⟨x, hk⟩) h
    have h₂ : g.app (op ⦋0⦌) x = SSet.yonedaEquiv g := by
      obtain ⟨y, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
      rw [Equiv.apply_symm_apply]
      rfl
    exact h₂.symm.trans h₁
  have h₀ := (hv 0).symm.trans (hv 1)
  simp at h₀

private theorem pre_endpoints_pt_isIso :
    IsIso ((MonoidalClosed.pre endpoints).app ptSpace) := by
  have hTerm : IsTerminal ptSpace := Functor.isTerminalConst _ Types.isTerminalPUnit
  have h1 : IsTerminal ((ihom (Δ[1] : SSet.{0})).obj ptSpace) :=
    hTerm.isTerminalObj (ihom (Δ[1] : SSet.{0}))
  have h2 : IsTerminal ((ihom (∂Δ[1] : SSet.{0})).obj ptSpace) :=
    hTerm.isTerminalObj (ihom (∂Δ[1] : SSet.{0}))
  refine ⟨⟨h1.from _, h1.hom_ext _ _, h2.hom_ext _ _⟩⟩

private theorem pre_endpoints_pt_weakEquivalence :
    simplicialGeometricWeakEquivalences ((MonoidalClosed.pre endpoints).app ptSpace) := by
  have := pre_endpoints_pt_isIso
  exact simplicialGeometricWeakEquivalences.of_isIso _

private theorem pre_endpoints_twoPoints_not_weakEquivalence :
    ¬ simplicialGeometricWeakEquivalences ((MonoidalClosed.pre endpoints).app twoPoints) := by
  intro hw
  have hMono : Mono endpoints := inferInstanceAs (Mono (boundary 1).ι)
  have hKan : twoPoints.KanComplex := kanComplex_const Bool
  have hFibTwo : @fibrations SSet.{0} _ SSet.modelCategoryQuillen.instCategoryWithFibrations _ _
      (terminal.from twoPoints) :=
    (HomotopicalAlgebra.isFibrant_iff twoPoints).1 hKan |>.mem
  let : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
  have hc : Cofibration endpoints := (SSet.modelCategoryQuillen.cofibration_iff _).2 hMono
  have hf : Fibration ((MonoidalClosed.pre endpoints).app twoPoints) := by
    let : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
      MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
    rw [← MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight,
      fibration_iff, ← trivialCofibrations_rlp]
    intro _ _ j hj
    have hjCof : Cofibration j := (cofibration_iff _).2 hj.1
    have hjAnod : anodyneExtensions j := by
      rw [SSet.anodyneExtensions_eq_llp_rlp]
      intro _ _ p hp
      have hpFib : Fibration p := (SSet.modelCategoryQuillen.fibration_iff p).2 hp
      exact (trivialCofibrations_rlp (C := SSet.{0}) ▸ (fibration_iff p).1 hpFib) j hj
    have hPush := (simplicialSetTensorCotensor_isModelCompatible.{0}).2
      endpoints j hc ((SSet.modelCategoryQuillen.cofibration_iff j).1 hjCof) (Or.inr hjAnod)
    exact (hasLiftingProperty_pushoutProduct_terminal_iff simplicialSetTensorCotensor.{0}
      endpoints j).1 (hasLiftingProperty_of_wfs _ _ hPush hFibTwo)
  have hTriv : trivialFibrations SSet.{0} ((MonoidalClosed.pre endpoints).app twoPoints) :=
    (mem_trivialFibrations_iff _).2 ⟨hf, (weakEquivalence_iff _).2 hw⟩
  have hCof0 : Cofibration (initial.to (𝟙_ SSet.{0})) :=
    (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
  have hLift : HasLiftingProperty (initial.to (𝟙_ SSet.{0}))
      ((MonoidalClosed.pre endpoints).app twoPoints) :=
    (cofibrations_rlp (C := SSet.{0}) ▸ hTriv) _ hCof0.mem
  let b : (𝟙_ SSet.{0}) ⟶ (ihom (∂Δ[1] : SSet.{0})).obj twoPoints :=
    MonoidalClosed.curry ((ρ_ (∂Δ[1] : SSet.{0})).hom ≫ namePoints)
  let sq : CommSq (initial.to _) (initial.to (𝟙_ SSet.{0}))
      ((MonoidalClosed.pre endpoints).app twoPoints) b := ⟨initialIsInitial.hom_ext _ _⟩
  let l := sq.lift
  let g : (Δ[1] : SSet.{0}) ⟶ twoPoints := (ρ_ (Δ[1] : SSet.{0})).inv ≫ MonoidalClosed.uncurry l
  have hfac : endpoints ≫ g = namePoints := by
    have h1 : l ≫ (MonoidalClosed.pre endpoints).app twoPoints = b := sq.fac_right
    have h2 := congrArg MonoidalClosed.uncurry h1
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry] at h2
    have h3 : (ρ_ (∂Δ[1] : SSet.{0})).inv ≫ endpoints ▷ (𝟙_ SSet.{0}) =
        endpoints ≫ (ρ_ (Δ[1] : SSet.{0})).inv :=
      (MonoidalCategory.rightUnitor_inv_naturality endpoints).symm
    calc endpoints ≫ g
        = (endpoints ≫ (ρ_ (Δ[1] : SSet.{0})).inv) ≫ MonoidalClosed.uncurry l := by
            simp only [g, Category.assoc]
      _ = ((ρ_ (∂Δ[1] : SSet.{0})).inv ≫ endpoints ▷ (𝟙_ SSet.{0})) ≫
            MonoidalClosed.uncurry l := by rw [h3]
      _ = (ρ_ (∂Δ[1] : SSet.{0})).inv ≫ (ρ_ (∂Δ[1] : SSet.{0})).hom ≫ namePoints := by
            rw [Category.assoc, h2]
      _ = namePoints := by rw [Iso.inv_hom_id_assoc]
  exact namePoints_not_extend g hfac

private theorem isInitial_to_cofibration {I Z : SSet.{0}} (hI : IsInitial I) :
    @cofibrations SSet.{0} _ SSet.modelCategoryQuillen.instCategoryWithCofibrations _ _
      (hI.to Z) := by
  have hIsoI : hI.to Z = (hI.uniqueUpToIso initialIsInitial).hom ≫ initial.to Z :=
    hI.hom_ext _ _
  have hMono : Mono (hI.to Z) := by rw [hIsoI]; exact mono_comp _ _
  exact ((SSet.modelCategoryQuillen.cofibration_iff _).2 hMono).mem

private theorem isTerminal_from_fibration {T Z : SSet.{0}} (hT : IsTerminal T)
    (hZ : Z.KanComplex) :
    @fibrations SSet.{0} _ SSet.modelCategoryQuillen.instCategoryWithFibrations _ _
      (hT.from Z) := by
  let : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
  have hFib : IsFibrant Z := (HomotopicalAlgebra.isFibrant_iff Z).1 hZ
  exact ((HomotopicalAlgebra.isFibrant_iff_of_isTerminal (hT.from Z) hT).1 hFib).mem

/-- Nontrivial left Bousfield localization of `KanModelSSet.{0}` at `∂Δ[1] ⟶ Δ[1]`:
produces a left proper combinatorial simplicial model category presenting a genuine **proper**
reflective full subcategory of `N(KanModelSSet.{0}°)` containing `ptSpace` and excluding
`twoPoints`. -/
example :
    letI : Category.{0} KanModelSSet.{0} := kanModelSSetCategory.{0}
    letI : EnrichedOrdinaryCategory SSet.{0} KanModelSSet.{0} := kanModelSSetEnriched.{0}
    letI : ModelCategory (ForgetEnrichment SSet.{0} KanModelSSet.{0}) := kanQuillenForgetModel.{0}
    let S : MorphismProperty (ForgetEnrichment SSet.{0} KanModelSSet.{0}) :=
      MorphismProperty.ofHoms fun _ : Unit ↦
        ForgetEnrichment.homOf SSet.{0} (eHomEquiv (C := KanModelSSet.{0}) SSet.{0} endpoints)
    let T := @transportTensorCotensorToForgetEnrichment.{0, 1} KanModelSSet.{0}
      kanModelSSetCategory.{0} kanModelSSetEnriched.{0} simplicialSetTensorCotensor.{0}
    let hT := kanQuillenForgetModel_properties.{0}.2.2
    ∃ (loc : LeftBousfieldLocalization (ForgetEnrichment SSet.{0} KanModelSSet.{0}))
      (vPt vTwo : (SplitUniverseQuillen.ObjectPresentation.nerve
        (SplitUniverseQuillen.BifibrantCategory KanModelSSet.{0})) _⦋0⦌),
      IsCombinatorialModelCategory.{0}
        (ForgetEnrichment SSet.{0} (ModelStructureChange.WithModel KanModelSSet.{0} loc.model)) ∧
      IsSimplicialModelCategory.{0}
        (ForgetEnrichment SSet.{0} (ModelStructureChange.WithModel KanModelSSet.{0} loc.model)) ∧
      IsLeftProper
        (ForgetEnrichment SSet.{0} (ModelStructureChange.WithModel KanModelSSet.{0} loc.model)) ∧
      Nonempty (SplitUniverseQuillen.ObjectPresentation.nerve
          (SplitUniverseQuillen.BifibrantCategory
            (ModelStructureChange.WithModel KanModelSSet.{0} loc.model)) ≅
        (fullSubcategory (SplitUniverseQuillen.ObjectPresentation.nerve
            (SplitUniverseQuillen.BifibrantCategory KanModelSSet.{0}))
          (bousfieldLocalObjectProperty T hT S) : SSet.{1})) ∧
      IsReflectiveSubcategory (bousfieldLocalObjectProperty T hT S) ∧
      bousfieldLocalObjectProperty T hT S (SSet.HomotopyCategory.mk vPt) ∧
      ¬ bousfieldLocalObjectProperty T hT S (SSet.HomotopyCategory.mk vTwo) := by
  let : Category.{0} KanModelSSet.{0} := kanModelSSetCategory.{0}
  let : EnrichedOrdinaryCategory SSet.{0} KanModelSSet.{0} := kanModelSSetEnriched.{0}
  let : ModelCategory (ForgetEnrichment SSet.{0} KanModelSSet.{0}) := kanQuillenForgetModel.{0}
  let eHom : ForgetEnrichment.of SSet.{0} (C := KanModelSSet.{0}) (∂Δ[1] : SSet.{0}) ⟶
      ForgetEnrichment.of SSet.{0} (C := KanModelSSet.{0}) (Δ[1] : SSet.{0}) :=
    ForgetEnrichment.homOf SSet.{0} (eHomEquiv (C := KanModelSSet.{0}) SSet.{0} endpoints)
  let S : MorphismProperty (ForgetEnrichment SSet.{0} KanModelSSet.{0}) :=
    MorphismProperty.ofHoms fun _ : Unit ↦ eHom
  let T := @transportTensorCotensorToForgetEnrichment.{0, 1} KanModelSSet.{0}
    kanModelSSetCategory.{0} kanModelSSetEnriched.{0} simplicialSetTensorCotensor.{0}
  obtain ⟨hComb, hLP, hT⟩ := kanQuillenForgetModel_properties.{0}
  let : IsSmall.{0} S := isSmall_ofHoms _
  obtain ⟨loc, hCombM, hSimpM, hLM, -, hIso, hRefl, -⟩ :=
    exists_smallBousfieldModelLocalization T hT hComb hLP S
  let e := forgetEnrichmentEquiv.{0, 1} KanModelSSet.{0}
  have hAllCof (Z : KanModelSSet.{0}) :
      IsCofibrant (ForgetEnrichment.of SSet.{0} (C := KanModelSSet.{0}) Z) := by
    rw [HomotopicalAlgebra.isCofibrant_iff, cofibration_iff]
    have hInit : IsInitial (e.functor.obj (⊥_ (ForgetEnrichment SSet.{0} KanModelSSet.{0}))) :=
      initialIsInitial.isInitialObj e.functor
    have hEq : e.functor.map (initial.to (ForgetEnrichment.of SSet.{0} (C := KanModelSSet.{0}) Z)) =
        hInit.to Z := hInit.hom_ext _ _
    change @cofibrations SSet.{0} _ SSet.modelCategoryQuillen.instCategoryWithCofibrations _ _
      (e.functor.map (initial.to (ForgetEnrichment.of SSet.{0} (C := KanModelSSet.{0}) Z)))
    rw [hEq]
    exact isInitial_to_cofibration hInit
  have hFibOfKan (Z : KanModelSSet.{0}) (hZ : (Z : SSet.{0}).KanComplex) :
      IsFibrant (ForgetEnrichment.of SSet.{0} (C := KanModelSSet.{0}) Z) := by
    have hTerm : IsTerminal (e.functor.obj (⊤_ (ForgetEnrichment SSet.{0} KanModelSSet.{0}))) :=
      terminalIsTerminal.isTerminalObj e.functor
    have hEq : e.functor.map (terminal.from (ForgetEnrichment.of SSet.{0} (C := KanModelSSet.{0}) Z)) =
        hTerm.from Z := hTerm.hom_ext _ _
    refine ⟨?_⟩
    change @fibrations SSet.{0} _ SSet.modelCategoryQuillen.instCategoryWithFibrations _ _
      (e.functor.map (terminal.from (ForgetEnrichment.of SSet.{0} (C := KanModelSSet.{0}) Z)))
    rw [hEq]
    exact isTerminal_from_fibration hTerm hZ
  let ptObj : SplitUniverseQuillen.BifibrantCategory KanModelSSet.{0} :=
    ⟨ptSpace, hAllCof ptSpace, hFibOfKan ptSpace (kanComplex_const PUnit.{1})⟩
  let twoObj : SplitUniverseQuillen.BifibrantCategory KanModelSSet.{0} :=
    ⟨twoPoints, hAllCof twoPoints, hFibOfKan twoPoints (kanComplex_const Bool)⟩
  let vPt := (simplicialNerveVertexEquiv
    (ForgetEnrichment SSet.{0} (SplitUniverseQuillen.BifibrantCategory KanModelSSet.{0}))).symm ptObj
  let vTwo := (simplicialNerveVertexEquiv
    (ForgetEnrichment SSet.{0} (SplitUniverseQuillen.BifibrantCategory KanModelSSet.{0}))).symm twoObj
  have hCof : ∀ ⦃X Y : ForgetEnrichment SSet.{0} KanModelSSet.{0}⦄ (f : X ⟶ Y),
      S f → IsCofibrant X ∧ IsCofibrant Y := by
    rintro _ _ _ ⟨⟨⟩⟩
    exact ⟨hAllCof _, hAllCof _⟩
  have hWhiskerEq (Z : SSet.{0}) :
      eHomWhiskerRight SSet.{0} eHom (ForgetEnrichment.of SSet.{0} (C := KanModelSSet.{0}) Z) =
        (MonoidalClosed.pre endpoints).app Z := by
    let : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
      MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
    refine Eq.trans ?_
      (MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight SSet.{0} endpoints Z)
    rfl
  have hPtLocal : bousfieldLocalObjectProperty T hT S (SSet.HomotopyCategory.mk vPt) := by
    rw [bousfieldLocalObjectProperty_iff_mapping_weakEquivalence T hT S hCof vPt]
    rintro _ _ _ ⟨⟨⟩⟩
    have hvPt : SplitUniverseQuillen.ObjectPresentation.nerveObject vPt =
        ForgetEnrichment.of SSet.{0} (C := KanModelSSet.{0}) ptSpace := by
      simp only [vPt, SplitUniverseQuillen.ObjectPresentation.nerveObject]
      erw [Equiv.apply_symm_apply]
      rfl
    rw [hvPt, hWhiskerEq ptSpace]
    exact pre_endpoints_pt_weakEquivalence
  have hTwoNotLocal : ¬ bousfieldLocalObjectProperty T hT S (SSet.HomotopyCategory.mk vTwo) := by
    rw [bousfieldLocalObjectProperty_iff_mapping_weakEquivalence T hT S hCof vTwo]
    intro h
    have hw := h eHom (MorphismProperty.ofHoms.mk ())
    have hvTwo : SplitUniverseQuillen.ObjectPresentation.nerveObject vTwo =
        ForgetEnrichment.of SSet.{0} (C := KanModelSSet.{0}) twoPoints := by
      simp only [vTwo, SplitUniverseQuillen.ObjectPresentation.nerveObject]
      erw [Equiv.apply_symm_apply]
      rfl
    rw [hvTwo, hWhiskerEq twoPoints] at hw
    exact pre_endpoints_twoPoints_not_weakEquivalence hw
  exact ⟨loc, vPt, vTwo, hCombM, hSimpM, hLM, hIso, hRefl, hPtLocal, hTwoNotLocal⟩

/-! ### 4. Positive witnesses: small diagram presheaves and Dugger presentation -/

example :
    letI := WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory
      (Discrete PUnit.{1})ᵒᵖ
    letI := @transportModelToForgetEnrichment.{0, 1} ((Discrete PUnit.{1})ᵒᵖ ⥤ SSet.{0}) _
      (WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory (Discrete PUnit.{1})ᵒᵖ)
      (projectiveKanQuillenModelCategory (Discrete PUnit.{1})ᵒᵖ)
    IsCombinatorialModelCategory.{0} (ForgetEnrichment SSet.{0} ((Discrete PUnit.{1})ᵒᵖ ⥤ SSet.{0})) ∧
    IsLeftProper (ForgetEnrichment SSet.{0} ((Discrete PUnit.{1})ᵒᵖ ⥤ SSet.{0})) ∧
    IsSimplicialModelCategory.{0} (ForgetEnrichment SSet.{0} ((Discrete PUnit.{1})ᵒᵖ ⥤ SSet.{0})) := by
  obtain ⟨hComb, hLP, hSimp, -⟩ :=
    exists_combinatorialSimplicialModel_of_smallDiagramLocalization.{0} (Discrete PUnit.{1})
  exact ⟨hComb, hLP, hSimp⟩

example :
    letI := kanQuillenModelCategory.{0}
    ∃ (J : Type 0) (sJ : SmallCategory J),
      letI := sJ
      let N := Jᵒᵖ ⥤ SSet.{0}
      letI : EnrichedOrdinaryCategory SSet.{0} N :=
        WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory Jᵒᵖ
      ∃ (F : J × SimplexCategory ⥤ SSet.{0}) (m : ModelCategory N),
        letI := m
        IsCombinatorialModelCategory.{0} N ∧
        IsLeftProper N ∧
        IsSimplicialModelCategory.{0} N ∧
        cofibrations N = projectiveCofibrations Jᵒᵖ SSet.{0} ∧
        ∃ q : IsQuillenAdjunction (WeakExponentialLimit.Dugger.adjunction F),
          q.WeakEquivalenceCriterion := by
  let : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
  obtain ⟨hLP, hIs, hJs, hI, hJ⟩ := KanModelStructure.combinatorial.{0}
  have hComb : IsCombinatorialModelCategory.{0} SSet.{0} := ⟨hLP, ⟨_, hIs, hI⟩, ⟨_, hJs, hJ⟩⟩
  exact exists_duggerPresentation_of_combinatorial SSet.{0} hComb

end CombinatorialModelPresentabilityExamples

end
