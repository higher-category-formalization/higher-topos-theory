import HigherToposTheory.Chapter1.CoherentPosetHom
import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter5.LocalizationUniversalProperty
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.SimplicialEnrichedCollageProduct

/-!
# Examples and negative controls for HTT §5.2.7 (`5.2.7.2`, `5.2.7.6`–`5.2.7.11`)

1. **Positive witness — `{1} ⊆ Δ[1]` is reflective (HTT Example 5.2.7.10 & Proposition 5.2.7.8)**:
   In the walking arrow `Δ[1]`, the vertex `1` is final (`SimplicialMap.IsHFinal`), so by
   HTT Example 5.2.7.10 (`isReflectiveSubcategory_hFinal_of_exists_isHFinal`) the full
   subcategory spanned by final objects (`{1}`) is reflective, yielding a localization functor
   `L : Δ[1] ⟶ fullSubcategory Δ[1] (hFinal Δ[1])` (`IsLocalizationFunctor L`).
2. **Positive witness — pullback along a coCartesian fibration (HTT Corollary 5.2.7.11)**:
   The projection `snd : Δ[1] ⊗ Δ[1] ⟶ Δ[1]` is a coCartesian fibration, so pulling back the
   reflective full subcategory `hFinal Δ[1]` yields a reflective full subcategory of `Δ[1] ⊗ Δ[1]`
   and a left adjoint to `pullback.fst (snd Δ[1] Δ[1]) (fullSubcategory Δ[1] (hFinal Δ[1])).ι`.
3. **Negative control — `{0} ⊆ Δ[1]` is NOT reflective**:
   Let `P₀ : ObjectProperty Δ[1].HomotopyCategory` be the property selecting only vertex `0`.
   There is no 1-simplex `1 → 0` in `Δ[1]`, so the vertex `1` admits no `P₀`-localization
   morphism. By HTT Proposition 5.2.7.8 (`isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism`),
   `¬ IsReflectiveSubcategory P₀`.
4. **Negative control — `𝟙 0` is NOT a `{1}`-localization in `Δ[1]`**:
   The degenerate edge `SSet.const 0 : Δ[1] ⟶ Δ[1]` fails `IsLocalizationMorphism` for `{1}`
   because its target `0` does not lie in `{1}`.
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex)
open scoped Simplicial

namespace LocalizationsExamples

noncomputable section

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

private abbrev deltaOne : SSet.{0} := Δ[1]

private instance : deltaOne.Quasicategory := quasicategory_stdSimplex 1

private theorem intervalThickeningVertex (i : Fin 2) :
    ((coherentRealizationStdSimplexIso.{0}.hom.app ⦋1⦌).obj
      (vertex coherentRealization coherentRealizationObjectsIso (X := deltaOne) (iv i))).as.down =
      i := by
  have h := coherentRealizationObjectsIso_stdSimplex ⦋1⦌
    (vertex coherentRealization coherentRealizationObjectsIso (X := deltaOne) (iv i))
  have hv : coherentRealizationObjectsIso.hom.app deltaOne
      (vertex coherentRealization coherentRealizationObjectsIso (X := deltaOne) (iv i)) = iv i :=
    ConcreteCategory.congr_hom (coherentRealizationObjectsIso.inv_hom_id_app deltaOne) (iv i)
  rw [hv] at h
  exact congrArg (fun a : deltaOne _⦋0⦌ ↦ a 0) h.symm

private def isTerminal_coherentIntervalHom (i j : Fin 2) (h : i ≤ j) :
    IsTerminal
      (vertex coherentRealization coherentRealizationObjectsIso (X := deltaOne) (iv i) ⟶[SSet.{0}]
       vertex coherentRealization coherentRealizationObjectsIso (X := deltaOne) (iv j)) := by
  let a := vertex coherentRealization coherentRealizationObjectsIso (X := deltaOne) (iv i)
  let b := vertex coherentRealization coherentRealizationObjectsIso (X := deltaOne) (iv j)
  let e := coherentRealizationStdSimplexIso.{0}.app ⦋1⦌
  have : IsIso (e.hom.map a b) := EndpointChain.homMap_isIso e a b
  have hab : (e.hom.obj a).as ≤ (e.hom.obj b).as := by
    change ((coherentRealizationStdSimplexIso.{0}.hom.app ⦋1⦌).obj a).as.down ≤
      ((coherentRealizationStdSimplexIso.{0}.hom.app ⦋1⦌).obj b).as.down
    rwa [intervalThickeningVertex, intervalThickeningVertex]
  let t := asIso (e.hom.map a b)
  refine IsTerminal.ofIso ?_ t.symm
  refine IsTerminal.ofUniqueHom
    (fun Y ↦ CartesianMonoidalCategory.toUnit Y ≫ SimplicialThickening.pathVertex hab)
    (fun Y f ↦ ?_)
  apply LeanFormalizations.Quasicategories.SimplicialEnrichedCollage.interval_hom_ext

/-- In `Δ[1]`, the vertex `1` is final (`SimplicialMap.IsHFinal`). -/
private theorem isHFinal_deltaOne_one : SimplicialMap.IsHFinal (iv 1 : deltaOne _⦋0⦌) := by
  intro x
  let i : Fin 2 := stdSimplex.obj₀Equiv (coherentRealizationObjectsIso.hom.app deltaOne x)
  have hx : x = SimplicialMap.homotopyEnrichmentVertex deltaOne (iv i) := by
    change x = (coherentRealizationObjectsIso.inv.app deltaOne) (iv i)
    dsimp only [i]
    rw [Equiv.symm_apply_apply]
    exact (ConcreteCategory.congr_hom
      (coherentRealizationObjectsIso.hom_inv_id_app deltaOne) x).symm
  rw [hx]
  exact ⟨isTerminalLocalizedObj toSimplicialGeometricHomotopyCategory
    simplicialGeometricWeakEquivalences (isTerminal_coherentIntervalHom i 1 (Fin.le_last i))⟩

/-- Positive witness for HTT Example 5.2.7.10 and Definition 5.2.7.2: the full subcategory of
final objects in `Δ[1]` is reflective and admits a localization functor. -/
example :
    IsReflectiveSubcategory (hFinal deltaOne) ∧
      ∃ L : deltaOne ⟶ (fullSubcategory deltaOne (hFinal deltaOne) : SSet.{0}),
        IsLocalizationFunctor L := by
  have hRefl : IsReflectiveSubcategory (hFinal deltaOne) :=
    isReflectiveSubcategory_hFinal_of_exists_isHFinal ⟨iv 1, isHFinal_deltaOne_one⟩
  obtain ⟨L, hAdj⟩ := id hRefl
  exact ⟨hRefl, L, isLocalizationFunctor_of_leftAdjoint_fullSubcategory (hFinal deltaOne) hAdj⟩

/-- The reflection of `Δ[1]` onto its final objects inverts the forward edge.
Precomposition hits the constant functor at `0` and misses the identity of `Δ[1]`. -/
example :
    ∃ L : deltaOne ⟶ (fullSubcategory deltaOne (hFinal deltaOne) : SSet.{0}),
      IsLocalizationFunctor L ∧
      (mapHomotopyCategory ((pre L).app deltaOne)).essImage
        (HomotopyCategory.mk (functionSpaceVertexEquiv deltaOne deltaOne (SSet.const (iv 0)))) ∧
      ¬ (mapHomotopyCategory ((pre L).app deltaOne)).essImage
        (HomotopyCategory.mk (functionSpaceVertexEquiv deltaOne deltaOne (𝟙 deltaOne))) := by
  let P := hFinal deltaOne
  let T := fullSubcategory deltaOne P
  obtain ⟨L, adj⟩ := (show IsReflectiveSubcategory P from
    isReflectiveSubcategory_hFinal_of_exists_isHFinal ⟨iv 1, isHFinal_deltaOne_one⟩)
  have hL := isLocalizationFunctor_of_leftAdjoint_fullSubcategory P adj
  let e : deltaOne.Edge (iv 0) (iv 1) :=
    Edge.mk (SSet.yonedaEquiv (𝟙 deltaOne))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_one_eq_const,
        SSet.yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_zero_eq_const,
        SSet.yonedaEquiv_const])
  let i := T.ι
  have ht (x : (T : SSet.{0}) _⦋0⦌) : IsTerminal (HomotopyCategory.mk x.val) :=
    (SimplicialMap.IsHFinal.isTerminal_homotopyCategory
      ((mem_fullSubcategory_obj_zero P _).1 x.property)).some
  have hi : SimplicialMap.IsFullyFaithful i := isFullyFaithful_fullSubcategory_ι P
  obtain ⟨ff⟩ := hi.ordinary
  let := ff.full
  let := ff.faithful
  have hInvert : IsIso (HomotopyCategory.homMk (e.map L)) := by
    have : IsIso ((mapHomotopyCategory i).map (HomotopyCategory.homMk (e.map L))) :=
      isIso_of_isTerminal (ht (L.app _ (iv 0))) (ht (L.app _ (iv 1))) _
    exact isIso_of_reflects_iso _ (mapHomotopyCategory i)
  refine ⟨L, hL, ?_, ?_⟩
  · let f : (T : SSet.{0}) ⟶ deltaOne := SSet.const (iv 0)
    have h : L ≫ f = SSet.const (iv 0) := SSet.comp_const _ _
    exact ⟨HomotopyCategory.mk (functionSpaceVertexEquiv _ _ f), ⟨eqToIso (by
      change HomotopyCategory.mk (((pre L).app deltaOne).app _ (functionSpaceVertexEquiv _ _ f)) = _
      rw [functionSpaceVertexEquiv_pre, h])⟩⟩
  · intro h
    have hf := (hL.mem_essImage_precomposition_iff (𝟙 deltaOne)).1 h e hInvert
    have he : e.map (𝟙 deltaOne) = e := by ext; rfl
    have hf' : IsIso (HomotopyCategory.homMk e) := he ▸ hf
    exact (by decide : ¬ (1 : Fin 2) ≤ 0)
      (le_of_hom_homotopyCategory_stdSimplex (inv (HomotopyCategory.homMk e)))

/-- Positive witness for HTT Corollary 5.2.7.11: pulling back `hFinal Δ[1]` along the
coCartesian fibration `snd : Δ[1] ⊗ Δ[1] ⟶ Δ[1]` yields a reflective full subcategory and
a left adjoint to the pullback inclusion. -/
example :
    let p : deltaOne ⊗ deltaOne ⟶ deltaOne := snd deltaOne deltaOne
    IsReflectiveSubcategory (fun x : (deltaOne ⊗ deltaOne).HomotopyCategory ↦
      hFinal deltaOne ((SSet.mapHomotopyCategory p).obj x)) ∧
    ∃ L : deltaOne ⊗ deltaOne ⟶ pullback p (fullSubcategory deltaOne (hFinal deltaOne)).ι,
      IsQuasicategoryLeftAdjoint L
        (pullback.fst p (fullSubcategory deltaOne (hFinal deltaOne)).ι) := by
  intro p
  have hp : IsCocartesianFibration p := by
    rw [isCocartesianFibration_iff_exists_isCocartesianEdge]
    have hPb : IsPullback (fst deltaOne deltaOne) p (stdSimplex.isTerminalObj₀.from deltaOne)
        (stdSimplex.isTerminalObj₀.from deltaOne) :=
      { w := stdSimplex.isTerminalObj₀.hom_ext _ _
        isLimit' := ⟨PullbackCone.IsLimit.mk _
          (fun s ↦ lift s.fst s.snd)
          (fun s ↦ CartesianMonoidalCategory.lift_fst _ _)
          (fun s ↦ CartesianMonoidalCategory.lift_snd _ _)
          (fun s m hm₁ hm₂ ↦ CartesianMonoidalCategory.hom_ext _ _
            (hm₁.trans (CartesianMonoidalCategory.lift_fst _ _).symm)
            (hm₂.trans (CartesianMonoidalCategory.lift_snd _ _).symm))⟩ }
    have hInnerTerm : InnerFibration (stdSimplex.isTerminalObj₀.from deltaOne) := by
      have hTerm : InnerFibration (terminal.from deltaOne) :=
        (quasicategory_iff_innerFibration deltaOne).1 inferInstance
      have hEq : stdSimplex.isTerminalObj₀.from deltaOne =
          terminal.from deltaOne ≫ (terminalIsoIsTerminal stdSimplex.isTerminalObj₀).hom :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hEq, innerFibration_iff]
      exact innerFibrations.comp_mem _ _ ((innerFibration_iff _).1 hTerm)
        (innerFibrations.of_isIso _)
    have hInner : InnerFibration p := by
      rw [innerFibration_iff]
      exact innerFibrations.of_isPullback hPb
        ((innerFibration_iff (stdSimplex.isTerminalObj₀.from deltaOne)).1 hInnerTerm)
    refine ⟨hInner, fun f x hx ↦ ?_⟩
    let x₀ : (deltaOne ⊗ deltaOne) _⦋0⦌ := SSet.yonedaEquiv x
    have hx_const : x = SSet.const x₀ := by
      rw [← SSet.yonedaEquiv_symm_zero]; exact (Equiv.symm_apply_apply _ _).symm
    let e : (Δ[1] : SSet.{0}) ⟶ deltaOne ⊗ deltaOne := lift (SSet.const x₀.1) f
    refine ⟨e, ?_, CartesianMonoidalCategory.lift_snd _ _, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const, hx_const,
          SSet.const_comp]
        rfl
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
        exact hx.symm
    · have : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0
      refine isCocartesianEdge_of_isPullback hPb e ?_
      rw [CartesianMonoidalCategory.lift_fst]
      exact (isCocartesianEdge_iff_shared _ _).2
        (LeanFormalizations.Quasicategories.isCocartesianEdge_const
          (stdSimplex.isTerminalObj₀.from deltaOne) x₀.1)
  have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have : (deltaOne ⊗ deltaOne).Quasicategory := quasicategory_of_innerFibration p
  have hRefl : IsReflectiveSubcategory (hFinal deltaOne) :=
    isReflectiveSubcategory_hFinal_of_exists_isHFinal ⟨iv 1, isHFinal_deltaOne_one⟩
  exact ⟨hp.isReflectiveSubcategory_preimage (hFinal deltaOne) hRefl,
    hp.exists_leftAdjoint_pullback_fullSubcategory (hFinal deltaOne) hRefl⟩

/-- Negative control for HTT Proposition 5.2.7.8: the full subcategory `{0} ⊆ Δ[1]` is NOT
reflective because there is no morphism `1 → 0` in `Δ[1]`. -/
example :
    ¬ IsReflectiveSubcategory (C := deltaOne)
      (fun x ↦ stdSimplex.obj₀Equiv (SSet.HomotopyCategory.objEquiv x) = 0) := by
  intro hRefl
  obtain ⟨f, hf0, hfLoc⟩ :=
    (isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism _).1 hRefl (iv 1)
  have hf1 : stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) (iv 1)) = 0 := hfLoc.1
  let d : ⦋1⦌ ⟶ ⦋1⦌ := stdSimplex.fullyFaithful.preimage f
  have hd : stdSimplex.map d = f := stdSimplex.fullyFaithful.map_preimage f
  have h0 : d.toOrderHom 0 = 1 := by
    have h := congrArg stdSimplex.obj₀Equiv hf0
    rw [Equiv.apply_symm_apply, ← hd] at h
    exact h
  have h1 : d.toOrderHom 1 = 0 := by
    rw [← hd] at hf1
    exact hf1
  have hle : d.toOrderHom 0 ≤ d.toOrderHom 1 := d.toOrderHom.monotone (by decide)
  rw [h0, h1] at hle
  exact absurd hle (by decide)

/-- Negative control for HTT Definition 5.2.7.6: the identity edge `𝟙 0` in `Δ[1]` is NOT a
`{1}`-localization morphism. -/
example :
    ¬ IsLocalizationMorphism (C := deltaOne)
      (fun x ↦ stdSimplex.obj₀Equiv (SSet.HomotopyCategory.objEquiv x) = 1)
      (SSet.const (iv 0) : (Δ[1] : SSet.{0}) ⟶ deltaOne) := by
  intro hLoc
  have h1 : stdSimplex.obj₀Equiv
      ((SSet.const (iv 0) : (Δ[1] : SSet.{0}) ⟶ deltaOne).app (op ⦋0⦌) (iv 1)) = 1 := hLoc.1
  have h0 : stdSimplex.obj₀Equiv
      ((SSet.const (iv 0) : (Δ[1] : SSet.{0}) ⟶ deltaOne).app (op ⦋0⦌) (iv 1)) = 0 := rfl
  rw [h0] at h1
  exact absurd h1 (by decide)

end

end LocalizationsExamples
