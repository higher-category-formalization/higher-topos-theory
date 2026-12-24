module

import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter5.AccessibleLocalizations
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences

/-!
# Witnesses and negative controls for HTT Proposition 5.5.1.2 and Remark 5.5.1.6

1. **Non-trivial accessible localization of a presentable quasicategory (`C = Δ[1] : SSet.{1}`)**:
   - `Δ[1]` is presentable at smallness universe `0` (via `Δ[1] ≅ nerve (ULift.{1} Bool)`).
   - Reflecting onto the full subcategory `finals` of final vertices gives a strictly non-trivial
     localization adjunction `L : Δ[1] ⟶ finals ⊣ G : finals ⟶ Δ[1]` (`L ≫ G ≠ 𝟙 Δ[1]`) whose
     localization endofunctor `L ≫ G` is `ℵ₀`-continuous.
   - This directly witnesses all three equivalent conditions of HTT Proposition 5.5.1.2
     (`accessibleLocalization_tfae`), extracts a continuity rank for `G` via
     `exists_isSmallKappaContinuous_rightAdjoint_of_isLocalizationAdjunction`, and proves
     presentability of both `finals` and `essentialImageSubcategory (L ≫ G)` via HTT Remark 5.5.1.6.
2. **Negative control A (separating accessibility from presentability in Remark 5.5.1.6)**:
   - The empty quasicategory `E = nerve (ULift.{1, 0} PEmpty.{1})` is accessible (in fact
     `ℵ₀`-accessible), and its identity localization `𝟙 E` satisfies all three conditions of HTT
     Proposition 5.5.1.2, yet `E` is **not** presentable (`¬ IsPresentableQuasicategory.{0, 1} E`)
     because the empty diagram has no colimit cone in `E`. Thus the presentability hypothesis on `C`
     in Remark 5.5.1.6 cannot be weakened to accessibility.
3. **Negative control B (separating `κ`-continuity from `IsLocalizationEndofunctor` in 5.5.1.2)**:
   - On the presentable 3-element chain `C₃ = nerve (ULift.{1} (Fin 3))`, the monotone shift
     `0 ↦ 1, 1 ↦ 2, 2 ↦ 2` is `ℵ₀`-continuous, yet fails `IsLocalizationEndofunctor` because
     its square strictly disagrees with itself at `0` (`2 ≠ 1`).
-/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Cardinal Simplicial

namespace HigherToposTheory.AccessibleLocalizationExamples

noncomputable section

/-! ### Helpers for nerves of small finite complete lattices in `SSet.{1}` -/

private theorem admitsSmallColimits_nerve_completeLattice (P : Type 1) [CompleteLattice P] :
    PresheafAmbient.AdmitsSmallColimits.{0, 1} (nerve P) := by
  intro K _ p
  let s : P := sSup (Set.range (posetNerveEval p))
  let pt : (Δ[0] : SSet.{1}) ⟶ nerve P := SSet.const (nerveEquiv.symm s)
  have hLe : ∀ y z, posetNerveEval p y ≤ posetNerveEval pt z := fun y _ ↦ by
    change posetNerveEval p y ≤ s
    exact le_sSup (Set.mem_range_self y)
  let c : simplicialRightCone K ⟶ nerve P :=
    (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) P).symm ⟨(p, pt), hLe⟩
  have hBase : simplicialRightConeDiagram.app K ≫ c = p :=
    nervePosetJoinHomEquiv_symm_inl _
  have hPoint : simplicialRightConePoint.app K ≫ c = pt :=
    nervePosetJoinHomEquiv_symm_inr _
  refine ⟨c, hBase, (isColimitDiagram_nerve_iff c).2 ?_⟩
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c)))
    (posetNerveEval (simplicialRightConePoint.app K ≫ c) (stdSimplex.obj₀Equiv.symm 0))
  rw [hBase, hPoint]
  exact isLUB_sSup _

private theorem isPresentable_nerve_finiteCompleteLattice (P : Type 0) [CompleteLattice P]
    [Finite P] :
    IsPresentableQuasicategory.{0, 1} (nerve (ULift.{1} P)) := by
  have hSmall : IsEssentiallySmallQuasicategory.{0, 1} (nerve (ULift.{1} P)) :=
    ⟨nerve (ULift.{1} P), small_nerve_liftedPoset P, inferInstance, 𝟙 _,
      SSet.categoricalEquivalences.id_mem _⟩
  have hLoc : IsLocallySmallQuasicategory.{0, 1} (nerve (ULift.{1} P)) :=
    fun x y ↦ essentiallySmall_rightMappingSpace hSmall x y
  have hCard : HasCardinalLT P Cardinal.aleph0.{0} := by
    unfold HasCardinalLT
    simp
  have hAcc : IsKappaAccessibleQuasicategory.{1, 0, 0} (nerve (ULift.{1} P)) Cardinal.aleph0.{0} :=
    isKappaAccessibleQuasicategory_of_smallPoset Cardinal.isRegular_aleph0 hCard
      (SSet.categoricalEquivalences.id_mem _)
  exact ⟨⟨hLoc, ⟨Cardinal.aleph0.{0}, hAcc⟩⟩,
    admitsSmallColimits_nerve_completeLattice (ULift.{1} P)⟩

private def deltaOneIsoNerveBool : (Δ[1] : SSet.{1}) ≅ nerve (ULift.{1} Bool) :=
  NatIso.ofComponents
    (fun d ↦ Equiv.toIso
      { toFun := fun f ↦
          { obj := fun i ↦ ULift.up (decide ((stdSimplex.objEquiv f).toOrderHom i = 1))
            map := fun {i j} h ↦ homOfLE (by
              have hle : (stdSimplex.objEquiv f).toOrderHom i ≤
                  (stdSimplex.objEquiv f).toOrderHom j :=
                (stdSimplex.objEquiv f).toOrderHom.monotone (leOfHom h)
              change decide ((stdSimplex.objEquiv f).toOrderHom i = 1) ≤
                decide ((stdSimplex.objEquiv f).toOrderHom j = 1)
              generalize (stdSimplex.objEquiv f).toOrderHom i = hi at hle ⊢
              generalize (stdSimplex.objEquiv f).toOrderHom j = hj at hle ⊢
              fin_cases hi <;> fin_cases hj <;> simp_all)
            map_id := fun _ ↦ rfl
            map_comp := fun _ _ ↦ rfl }
        invFun := fun g ↦
          stdSimplex.objEquiv.symm
            (SimplexCategory.Hom.mk
              ⟨fun i ↦ if (g.obj i).down then 1 else 0,
               fun {i j} h ↦ by
                 have hle : g.obj i ≤ g.obj j := leOfHom (g.map (homOfLE h))
                 have hle' : (g.obj i).down ≤ (g.obj j).down := hle
                 cases hi : (g.obj i).down <;> cases hj : (g.obj j).down <;> simp_all
                 exact absurd hle' (by decide)⟩)
        left_inv := fun f ↦ by
          apply stdSimplex.objEquiv.injective
          dsimp only
          rw [Equiv.apply_symm_apply]
          apply SimplexCategory.Hom.ext
          apply OrderHom.ext
          funext i
          change (if decide ((stdSimplex.objEquiv f).toOrderHom i = 1) then (1 : Fin 2) else 0) =
            (stdSimplex.objEquiv f).toOrderHom i
          generalize (stdSimplex.objEquiv f).toOrderHom i = k
          fin_cases k <;> rfl
        right_inv := fun g ↦
          ComposableArrows.ext
            (fun i ↦ by
              apply ULift.ext
              change decide ((if (g.obj i).down then (1 : Fin 2) else 0) = 1) = (g.obj i).down
              cases (g.obj i).down <;> rfl)
            (fun _ _ ↦ Subsingleton.elim _ _) })
    (fun {d e} f ↦ by
      ext x i
      rfl)

/-! ### Part 1: Non-trivial accessible localization of `Δ[1] : SSet.{1}` -/

private abbrev I : SSet.{1} := Δ[1]
private abbrev finals := fullSubcategory I (hFinal I)
private abbrev G : (finals : SSet.{1}) ⟶ I := finals.ι

private theorem isPresentable_deltaOne : IsPresentableQuasicategory.{0, 1} I :=
  IsPresentableQuasicategory.of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso deltaOneIsoNerveBool.inv)
    (isPresentable_nerve_finiteCompleteLattice Bool)

private theorem isKappaFiltered_nonempty {K : SSet.{1}}
    (hK : IsKappaFiltered K Cardinal.aleph0.{0}) : Nonempty (K _⦋0⦌) := by
  let bot0 : SSet.{1} := ((⊥ : Subcomplex (Δ[0] : SSet.{1})) : SSet.{1})
  let emptyMap : bot0 ⟶ K :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ x.property.elim
      naturality := fun _ _ _ ↦ by ext x; exact x.property.elim }
  have hCard : HasCardinalLT bot0.N Cardinal.aleph0.{0} := by
    have : IsEmpty bot0.N := ⟨fun x ↦ x.simplex.property⟩
    simp only [HasCardinalLT, Cardinal.mk_eq_zero, Cardinal.lift_zero]
    have h0 : (0 : Cardinal.{1}) = Cardinal.lift.{1, 0} 0 := Cardinal.lift_zero.symm
    rw [h0, Cardinal.lift_lt]
    exact Cardinal.aleph0_pos
  obtain ⟨ext, _⟩ := hK.2.2 hCard emptyMap
  exact ⟨ext.app (op ⦋0⦌) (simplicialRightConeVertex _)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The walking arrow `Δ[1] : SSet.{1}` is presentable, and its reflection onto its final vertex
is a strictly non-trivial (`L ≫ G ≠ 𝟙 Δ[1]`) `ℵ₀`-continuous localization endofunctor whose target
and essential image are both accessible and presentable (HTT Proposition 5.5.1.2, Remark 5.5.1.6). -/
theorem deltaOne_final_localization_accessible_and_presentable :
    ∃ L : I ⟶ (finals : SSet.{1}),
      L ≫ G ≠ 𝟙 I ∧
      IsLocalizationEndofunctor (L ≫ G) ∧
      IsSmallKappaContinuous.{1, 0, 0} (L ≫ G) Cardinal.aleph0.{0} ∧
      IsAccessibleQuasicategory.{0, 1} (essentialImageSubcategory (L ≫ G) : SSet.{1}) ∧
      IsPresentableQuasicategory.{0, 1} (finals : SSet.{1}) ∧
      IsPresentableQuasicategory.{0, 1} (essentialImageSubcategory (L ≫ G) : SSet.{1}) ∧
      (∃ τ : Cardinal.{0}, IsSmallKappaContinuous.{1, 0, 0} G τ) := by
  let : I.Quasicategory := quasicategory_stdSimplex 1
  let : (finals : SSet.{1}).Quasicategory := PointwiseKanExtension.quasicategory_fullSubcategory _
  have hRefl : IsReflectiveSubcategory (hFinal I) :=
    isReflectiveSubcategory_hFinal_of_exists_isHFinal
      ⟨stdSimplex.obj₀Equiv.symm 1, isHFinal_stdSimplex_one⟩
  obtain ⟨L, hAdj⟩ := hRefl
  have hFF : SimplicialMap.IsFullyFaithful G := isFullyFaithful_fullSubcategory_ι (hFinal I)
  have hNe : L ≫ G ≠ 𝟙 I := by
    intro he
    let zero : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let v := L.app (op ⦋0⦌) zero
    have hv : v.val = zero := by
      change NatTrans.app (L ≫ G) (op ⦋0⦌) zero = NatTrans.app (𝟙 I) (op ⦋0⦌) zero
      exact congrArg (fun f : I ⟶ I ↦ f.app (op ⦋0⦌) zero) he
    apply not_isHFinal_stdSimplex_zero
    change SimplicialMap.IsHFinal zero
    rw [← hv]
    exact (mem_fullSubcategory_obj_zero (hFinal I) _).1 v.property
  have hLoc : IsLocalizationEndofunctor (L ≫ G) :=
    ⟨(finals : SSet.{1}), inferInstance, L, G, hAdj, hFF, NaturallyEquivalent.refl (L ≫ G)⟩
  -- Every vertex of `finals` has underlying vertex `1 : Δ[1] _⦋0⦌`, so `L ≫ G` is the constant
  -- endofunctor at `1`, hence preserves colimits of every nonempty (in particular `ℵ₀`-filtered)
  -- diagram.
  have hEqOne (v : (finals : SSet.{1}) _⦋0⦌) : v.val = stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
    have hf : SimplicialMap.IsHFinal v.val := (mem_fullSubcategory_obj_zero (hFinal I) _).1 v.property
    have h0 : stdSimplex.obj₀Equiv v.val = 1 := by
      by_contra hne
      have hval : stdSimplex.obj₀Equiv v.val = 0 := by
        generalize stdSimplex.obj₀Equiv v.val = k at hne ⊢
        fin_cases k
        · rfl
        · exact absurd rfl hne
      have hv0 : v.val = stdSimplex.obj₀Equiv.symm 0 := by
        apply stdSimplex.obj₀Equiv.injective
        rw [Equiv.apply_symm_apply]
        exact hval
      rw [hv0] at hf
      exact not_isHFinal_stdSimplex_zero hf
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]
    exact h0
  have hConstLG : L ≫ G = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    apply SSet.hom_ext
    rintro ⟨d⟩
    apply ConcreteCategory.hom_ext
    intro s
    apply stdSimplex.ext
    intro i
    have hi : (stdSimplex.objEquiv ((L ≫ G).app (op d) s)).toOrderHom i =
        stdSimplex.obj₀Equiv ((L ≫ G).app (op ⦋0⦌)
          (I.map (SimplexCategory.const ⦋0⦌ d i).op s)) := by
      have hNat := ConcreteCategory.congr_hom
        ((L ≫ G).naturality (SimplexCategory.const ⦋0⦌ d i).op) s
      exact congrArg (fun t ↦ (stdSimplex.objEquiv t).toOrderHom 0) hNat.symm
    change (stdSimplex.objEquiv ((L ≫ G).app (op d) s)).toOrderHom i = 1
    rw [hi]
    change stdSimplex.obj₀Equiv ((L.app (op ⦋0⦌) _).val) = 1
    rw [hEqOne]
    simp only [Equiv.apply_symm_apply]
  have hColI : HasSmallKappaFilteredColimits.{1, 0, 0} I Cardinal.aleph0.{0} :=
    ⟨inferInstance, Cardinal.isRegular_aleph0, fun _ p ↦ isPresentable_deltaOne.2 p⟩
  have hCont : IsSmallKappaContinuous.{1, 0, 0} (L ≫ G) Cardinal.aleph0.{0} := by
    refine ⟨hColI, inferInstance, fun {K} _ hK c _ ↦ ?_⟩
    obtain ⟨k₀⟩ := isKappaFiltered_nonempty hK
    let tBool : (nerve (ULift.{1} Bool)) _⦋0⦌ := nerveEquiv.symm (ULift.up true)
    have hTrans : c ≫ (L ≫ G) ≫ deltaOneIsoNerveBool.hom = SSet.const tBool := by
      rw [← Category.assoc, hConstLG, SSet.comp_const, SSet.const_comp]
      rfl
    have hColBool : IsColimitDiagram (c ≫ (L ≫ G) ≫ deltaOneIsoNerveBool.hom) := by
      refine (isColimitDiagram_nerve_iff (c ≫ (L ≫ G) ≫ deltaOneIsoNerveBool.hom)).2 ?_
      have hVal : ∀ x, posetNerveEval (simplicialJoinInl K Δ[0] ≫
          c ≫ (L ≫ G) ≫ deltaOneIsoNerveBool.hom) x = ULift.up true := fun x ↦ by
        rw [hTrans]; rfl
      have hPt : rightConeApex (c ≫ (L ≫ G) ≫ deltaOneIsoNerveBool.hom) = ULift.up true := by
        change posetNerveEval (simplicialRightConePoint.app K ≫
          c ≫ (L ≫ G) ≫ deltaOneIsoNerveBool.hom) (stdSimplex.obj₀Equiv.symm 0) = _
        rw [hTrans]; rfl
      rw [hPt]
      refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
      · exact le_top
      · exact hb ⟨k₀, hVal k₀⟩
    have hAdjInv : IsQuasicategoryLeftAdjoint deltaOneIsoNerveBool.inv deltaOneIsoNerveBool.hom :=
      isQuasicategoryLeftAdjoint_of_areHomotopic_id
        (by rw [Iso.inv_hom_id]; exact AreHomotopic.refl _)
        (by rw [Iso.hom_inv_id]; exact AreHomotopic.refl _)
    have hBack := hAdjInv.isColimitDiagram_comp (c ≫ (L ≫ G) ≫ deltaOneIsoNerveBool.hom) hColBool
    have hEq : (c ≫ (L ≫ G) ≫ deltaOneIsoNerveBool.hom) ≫ deltaOneIsoNerveBool.inv = c ≫ L ≫ G := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rwa [hEq] at hBack
  have hTfae31 := (accessibleLocalization_tfae isPresentable_deltaOne.1 (L ≫ G) hLoc).out 3 1
  have hAccEss : IsAccessibleQuasicategory.{0, 1} (essentialImageSubcategory (L ≫ G) : SSet.{1}) :=
    hTfae31.1 ⟨Cardinal.aleph0.{0}, hCont⟩
  have hPresFinals : IsPresentableQuasicategory.{0, 1} (finals : SSet.{1}) :=
    IsPresentableQuasicategory.of_isLocalizationFunctor_isSmallKappaContinuous
      hAdj hFF isPresentable_deltaOne hCont
  have hPresEss : IsPresentableQuasicategory.{0, 1} (essentialImageSubcategory (L ≫ G) : SSet.{1}) :=
    IsPresentableQuasicategory.essentialImageSubcategory_of_isSmallKappaContinuous
      isPresentable_deltaOne (L ≫ G) hLoc hCont
  obtain ⟨τ, hGCont, _⟩ :=
    exists_isSmallKappaContinuous_rightAdjoint_of_isLocalizationAdjunction
      hAdj hFF isPresentable_deltaOne.1 hPresFinals.1
  exact ⟨L, hNe, hLoc, hCont, hAccEss, hPresFinals, hPresEss, ⟨τ, hGCont⟩⟩

/-! ### Part 2: Negative control A — accessible localization of an accessible non-presentable
quasicategory need not be presentable -/

private abbrev emptyQuasicategory : SSet.{1} := nerve (ULift.{1, 0} PEmpty.{1})

private theorem emptyQuasicategory_isEmpty (x : emptyQuasicategory _⦋0⦌) : False :=
  ((nerveEquiv (C := ULift.{1, 0} PEmpty.{1}) x)).down.elim

private theorem isFullyFaithful_id_empty :
    SimplicialMap.IsFullyFaithful (𝟙 emptyQuasicategory) :=
  (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).2
    fun x _ ↦ (emptyQuasicategory_isEmpty x).elim

private theorem isAccessible_emptyQuasicategory :
    IsAccessibleQuasicategory.{0, 1} emptyQuasicategory := by
  have hLoc : IsLocallySmallQuasicategory.{0, 1} emptyQuasicategory :=
    fun x _ ↦ (emptyQuasicategory_isEmpty x).elim
  have hCol : HasSmallKappaFilteredColimits.{1, 0, 0} emptyQuasicategory Cardinal.aleph0.{0} := by
    refine ⟨inferInstance, Cardinal.isRegular_aleph0, fun {K} _ hK p ↦ ?_⟩
    obtain ⟨k₀⟩ := isKappaFiltered_nonempty hK
    exact (emptyQuasicategory_isEmpty (p.app (op ⦋0⦌) k₀)).elim
  have hSmall : FunctorToTypes.Small.{0} emptyQuasicategory :=
    small_nerve_liftedPoset.{0} PEmpty.{1}
  have hAcc : IsKappaAccessibleQuasicategory.{1, 0, 0} emptyQuasicategory Cardinal.aleph0.{0} :=
    ⟨hCol, emptyQuasicategory, inferInstance, hSmall, 𝟙 _, isFullyFaithful_id_empty,
      fun x ↦ (emptyQuasicategory_isEmpty x).elim,
      fun x ↦ (emptyQuasicategory_isEmpty x).elim⟩
  exact ⟨hLoc, ⟨Cardinal.aleph0.{0}, hAcc⟩⟩

/-- The empty quasicategory is accessible and its identity endofunctor is an `ℵ₀`-continuous
localization endofunctor satisfying all three conditions of HTT Proposition 5.5.1.2, yet it is
not presentable (no initial object / no colimit of the empty diagram). Thus the presentability
hypothesis on `C` in HTT Remark 5.5.1.6 cannot be weakened to accessibility. -/
theorem empty_accessible_localization_not_presentable :
    IsAccessibleQuasicategory.{0, 1} emptyQuasicategory ∧
    IsLocalizationEndofunctor (𝟙 emptyQuasicategory) ∧
    IsSmallKappaContinuous.{1, 0, 0} (𝟙 emptyQuasicategory) Cardinal.aleph0.{0} ∧
    IsAccessibleQuasicategory.{0, 1}
      (essentialImageSubcategory (𝟙 emptyQuasicategory) : SSet.{1}) ∧
    ¬ IsPresentableQuasicategory.{0, 1} emptyQuasicategory := by
  have hAcc := isAccessible_emptyQuasicategory
  have hAdjId : IsQuasicategoryLeftAdjoint (𝟙 emptyQuasicategory) (𝟙 emptyQuasicategory) :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [Category.comp_id]; exact AreHomotopic.refl _)
      (by rw [Category.comp_id]; exact AreHomotopic.refl _)
  have hLoc : IsLocalizationEndofunctor (𝟙 emptyQuasicategory) :=
    ⟨emptyQuasicategory, inferInstance, 𝟙 _, 𝟙 _, hAdjId, isFullyFaithful_id_empty,
      NaturallyEquivalent.refl _⟩
  have hCol : HasSmallKappaFilteredColimits.{1, 0, 0} emptyQuasicategory Cardinal.aleph0.{0} := by
    refine ⟨inferInstance, Cardinal.isRegular_aleph0, fun {K} _ hK p ↦ ?_⟩
    obtain ⟨k₀⟩ := isKappaFiltered_nonempty hK
    exact (emptyQuasicategory_isEmpty (p.app (op ⦋0⦌) k₀)).elim
  have hCont : IsSmallKappaContinuous.{1, 0, 0} (𝟙 emptyQuasicategory) Cardinal.aleph0.{0} :=
    hAdjId.isSmallKappaContinuous hCol
  have hTfae31 := (accessibleLocalization_tfae hAcc (𝟙 emptyQuasicategory) hLoc).out 3 1
  have hAccEss : IsAccessibleQuasicategory.{0, 1}
      (essentialImageSubcategory (𝟙 emptyQuasicategory) : SSet.{1}) :=
    hTfae31.1 ⟨Cardinal.aleph0.{0}, hCont⟩
  have hNotPres : ¬ IsPresentableQuasicategory.{0, 1} emptyQuasicategory := by
    intro hPres
    have hSmall : FunctorToTypes.Small.{0} emptyQuasicategory :=
      small_nerve_liftedPoset.{0} PEmpty.{1}
    obtain ⟨c, _, _⟩ := hPres.2 (𝟙 emptyQuasicategory)
    exact emptyQuasicategory_isEmpty (c.app (op ⦋0⦌) (simplicialRightConeVertex emptyQuasicategory))
  exact ⟨hAcc, hLoc, hCont, hAccEss, hNotPres⟩

/-! ### Part 3: Negative control B — `ℵ₀`-continuous endofunctor failing `IsLocalizationEndofunctor` -/

private abbrev chain3 : SSet.{1} := nerve (ULift.{1} (Fin 3))

private def shift3Functor : ULift.{1} (Fin 3) ⥤ ULift.{1} (Fin 3) where
  obj x := ULift.up (if x.down = 0 then 1 else 2)
  map {x y} h := homOfLE (by
    have hle : x ≤ y := leOfHom h
    have hle' : x.down ≤ y.down := hle
    change (if x.down = 0 then (1 : Fin 3) else 2) ≤ if y.down = 0 then 1 else 2
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    fin_cases x <;> fin_cases y <;> simp_all)

private abbrev shift3 : chain3 ⟶ chain3 := nerveMap shift3Functor

set_option backward.isDefEq.respectTransparency false in
/-- On the presentable 3-element chain `nerve (ULift (Fin 3))`, the monotone shift
`0 ↦ 1, 1 ↦ 2, 2 ↦ 2` is `ℵ₀`-continuous, yet is not a localization endofunctor because its
square differs from itself at `0` (`2 ≠ 1`), violating idempotency up to equivalence. -/
theorem shift3_continuous_not_localization :
    IsPresentableQuasicategory.{0, 1} chain3 ∧
    IsSmallKappaContinuous.{1, 0, 0} shift3 Cardinal.aleph0.{0} ∧
    ¬ IsLocalizationEndofunctor shift3 := by
  have hPres : IsPresentableQuasicategory.{0, 1} chain3 :=
    isPresentable_nerve_finiteCompleteLattice (Fin 3)
  have hCol : HasSmallKappaFilteredColimits.{1, 0, 0} chain3 Cardinal.aleph0.{0} :=
    ⟨inferInstance, Cardinal.isRegular_aleph0, fun _ p ↦ hPres.2 p⟩
  have hCont : IsSmallKappaContinuous.{1, 0, 0} shift3 Cardinal.aleph0.{0} := by
    refine ⟨hCol, inferInstance, fun {K} _ hK c hc ↦ ?_⟩
    obtain ⟨k₀⟩ := isKappaFiltered_nonempty hK
    have hc' := (isColimitDiagram_nerve_iff c).1 hc
    refine (isColimitDiagram_nerve_iff (c ≫ shift3)).2 ?_
    have hEval (q : K ⟶ chain3) (k : K _⦋0⦌) :
        posetNerveEval (q ≫ shift3) k =
          ULift.up (if (posetNerveEval q k).down = 0 then 1 else 2) := rfl
    have hPt : rightConeApex (c ≫ shift3) =
        ULift.up (if (rightConeApex c).down = 0 then 1 else 2) := rfl
    rw [← Category.assoc, hPt]
    set m := (rightConeApex c).down
    refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · rcases hb with ⟨k, rfl⟩
      rw [hEval]
      have hle : (posetNerveEval (simplicialJoinInl K Δ[0] ≫ c) k).down ≤ m :=
        hc'.1 ⟨k, rfl⟩
      change (if (posetNerveEval (simplicialJoinInl K Δ[0] ≫ c) k).down = 0
        then (1 : Fin 3) else 2) ≤ if m = 0 then 1 else 2
      generalize (posetNerveEval (simplicialJoinInl K Δ[0] ≫ c) k).down = a at hle ⊢
      clear_value m
      fin_cases a <;> fin_cases m <;> simp_all
    · by_cases hm0 : m = 0
      · simp only [hm0, ↓reduceIte]
        have hk0 : (posetNerveEval (simplicialJoinInl K Δ[0] ≫ c) k₀).down = 0 := by
          have hle : (posetNerveEval (simplicialJoinInl K Δ[0] ≫ c) k₀).down ≤ m :=
            hc'.1 ⟨k₀, rfl⟩
          rw [hm0] at hle
          exact le_antisymm hle (Fin.zero_le _)
        have hMem : ULift.up (1 : Fin 3) ∈
            Set.range (posetNerveEval ((simplicialJoinInl K Δ[0] ≫ c) ≫ shift3)) :=
          ⟨k₀, by rw [hEval, hk0]; rfl⟩
        exact hb hMem
      · simp only [hm0, ↓reduceIte]
        have hEx : ∃ k : K _⦋0⦌,
            (posetNerveEval (simplicialJoinInl K Δ[0] ≫ c) k).down ≠ 0 := by
          by_contra hAll
          push Not at hAll
          have hUB : ULift.up (0 : Fin 3) ∈
              upperBounds (Set.range (posetNerveEval (simplicialJoinInl K Δ[0] ≫ c))) := by
            rintro _ ⟨k, rfl⟩
            change (posetNerveEval (simplicialJoinInl K Δ[0] ≫ c) k).down ≤ 0
            rw [hAll k]
          have hmle : m ≤ 0 := hc'.2 hUB
          exact hm0 (le_antisymm hmle (Fin.zero_le _))
        obtain ⟨k, hk⟩ := hEx
        have hMem : ULift.up (2 : Fin 3) ∈
            Set.range (posetNerveEval ((simplicialJoinInl K Δ[0] ≫ c) ≫ shift3)) :=
          ⟨k, by rw [hEval]; simp only [hk, ↓reduceIte]⟩
        exact hb hMem
  have hNotLoc : ¬ IsLocalizationEndofunctor shift3 := by
    intro hLoc
    obtain ⟨η, hη⟩ := ((localizationUnitCriterion shift3).out 1 3).1 hLoc
    let v0 : chain3 _⦋0⦌ := nerveEquiv.symm (ULift.up (0 : Fin 3))
    let v1 : chain3 _⦋0⦌ := shift3.app (op ⦋0⦌) v0
    let v2 : chain3 _⦋0⦌ := shift3.app (op ⦋0⦌) v1
    let e : chain3.Edge v1 v2 := η.app v1
    have hIso : IsIso (SSet.HomotopyCategory.homMk e) := (hη v0).2
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct e).1 hIso
    have hEdgeLe : ∀ {a b : chain3 _⦋0⦌} (ed : chain3.Edge a b),
        (nerveEquiv a).down ≤ (nerveEquiv b).down := fun {a b} ed ↦ by
      have hsrc := congrArg (fun x : chain3 _⦋0⦌ ↦ (nerveEquiv x).down) ed.src_eq
      have htgt := congrArg (fun x : chain3 _⦋0⦌ ↦ (nerveEquiv x).down) ed.tgt_eq
      have hle : ed.edge.obj 0 ≤ ed.edge.obj 1 := leOfHom (ed.edge.map (homOfLE (by decide)))
      have h0 : ed.edge.obj 0 = nerveEquiv (chain3.δ 1 ed.edge) := rfl
      have h1 : ed.edge.obj 1 = nerveEquiv (chain3.δ 0 ed.edge) := rfl
      rw [← hsrc, ← htgt]
      exact hle
    have hEq : (nerveEquiv v1).down = (nerveEquiv v2).down :=
      le_antisymm (hEdgeLe e) (hEdgeLe inv.inv)
    have h12 : (1 : Fin 3) = 2 := hEq
    exact absurd h12 (by decide)
  exact ⟨hPres, hCont, hNotLoc⟩

end

end HigherToposTheory.AccessibleLocalizationExamples
