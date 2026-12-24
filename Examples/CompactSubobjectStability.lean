module

import HigherToposTheory.Chapter6.CompactSubobjectStability
import HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter6.ZeroToposClassification

/-!
# Moving example for HTT Lemma 6.4.3.5

We instantiate `exists_regularCardinal_accessible_stable_subobjects_finiteLimits` (HTT Lemma 6.4.3.5)
on the nerve `X = nerve (ULift.{1, 0} (Set (Fin 2)))` of the four-element Boolean locale
`{∅, {0}, {1}, {0, 1}}`.

1. `X` is a presentable quasicategory (`IsPresentableQuasicategoryAtSuccessor.{0} X`) with
   universal small colimits (`HasSmallUniversalColimits.{1, 0} X`). This holds for the nerve of
   every frame (`isPresentable_nerve`, `hasSmallUniversalColimits_nerve`).
2. HTT Lemma 6.4.3.5 yields a regular cardinal `τ` such that `X` is `τ`-accessible and `X^τ` is
   stable under subobjects and finite limits.
3. Using the empty finite limit (the terminal object `{0, 1}`), the non-constant proper subobjects
   `{0} ⊂ {0, 1}` and `{1} ⊂ {0, 1}` (`vZero ≠ vUniv`, `vOne ≠ vUniv`), and the non-constant
   binary product cone `∅ = {0} ∩ {1}` over `∂Δ[1]` (`vZero ≠ vOne`, `vEmpty ≠ vZero`,
   `vEmpty ≠ vOne`), we witness both subobject stability and finite-limit stability on genuinely
   non-constant diagrams in `X^τ`.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Cardinal Simplicial

namespace HigherToposTheory.Examples.CompactSubobjectStability

noncomputable section

/-- The four-element Boolean locale `Set (Fin 2)` lifted to `Type 1`. -/
abbrev BoolLocale : Type 1 := ULift.{1, 0} (Set (Fin 2))

private instance : CompleteDistribLattice BoolLocale :=
  Equiv.ulift.completeDistribLattice

/-- The ambient quasicategory `X = nerve (ULift (Set (Fin 2)))`. -/
abbrev X : SSet.{1} := nerve BoolLocale

private abbrev vEmpty : X _⦋0⦌ := ComposableArrows.mk₀ (ULift.up (∅ : Set (Fin 2)))
private abbrev vZero : X _⦋0⦌ := ComposableArrows.mk₀ (ULift.up ({0} : Set (Fin 2)))
private abbrev vOne : X _⦋0⦌ := ComposableArrows.mk₀ (ULift.up ({1} : Set (Fin 2)))
private abbrev vUniv : X _⦋0⦌ := ComposableArrows.mk₀ (ULift.up (Set.univ : Set (Fin 2)))

/-- The nerve of a complete lattice admits all `u`-small colimits (in fact all `Type 1`-indexed
colimits). -/
private theorem admitsSmallColimits_nerve (U : Type 1) [CompleteLattice U] :
    PresheafUniversalProperty.AdmitsSmallColimits.{0} (nerve U) := by
  have hCol : HasSmallColimits (nerve U) :=
    hasSmallColimits_nerve_iff.2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩
  intro K _ d
  exact hCol K d

/-- The lifted nerve of a complete lattice in `Type` is a presentable quasicategory. It is
accessible at every regular cardinal above the size of the lattice. -/
theorem isPresentable_nerve (P : Type) [CompleteLattice P] :
    IsPresentableQuasicategoryAtSuccessor.{0} (nerve (ULift.{1} P)) := by
  let κ : Cardinal.{0} := Order.succ (max ℵ₀ #P)
  have hP : HasCardinalLT P κ :=
    (hasCardinalLT_iff_cardinal_mk_lt _ _).2 ((le_max_right _ _).trans_lt (Order.lt_succ _))
  exact ⟨admitsSmallColimits_nerve _, κ, isKappaAccessibleQuasicategory_of_smallPoset
    (Cardinal.isRegular_succ (le_max_left _ _)) hP (categoricalEquivalences.of_isIso (𝟙 _))⟩

/-- `X` is a presentable quasicategory. -/
theorem isPresentable_X : IsPresentableQuasicategoryAtSuccessor.{0} X :=
  isPresentable_nerve (Set (Fin 2))

/-- The nerve of a complete lattice admits all pullbacks. -/
theorem isCartesianFibration_arrowEndpoint_nerve {U : Type 1} [CompleteLattice U] :
    IsCartesianFibration (arrowEndpoint (nerve U) 1) := by
  refine isCartesianFibration_arrowTarget_iff_cospanLimits.2 fun p ↦ ?_
  let u : U := sInf (Set.range (posetNerveEval p))
  let q : (Δ[0] : SSet.{1}) ⟶ nerve U := SSet.const (ComposableArrows.mk₀ u)
  let c := (nervePosetJoinHomEquiv Δ[0] _ U).symm
    ⟨(q, p), fun _ k ↦ sInf_le ⟨k, rfl⟩⟩
  have hcR : simplicialJoinInr (Δ[0] : SSet.{1}) _ ≫ c = p :=
    nervePosetJoinHomEquiv_symm_inr _
  have hcL : simplicialJoinInl (Δ[0] : SSet.{1}) _ ≫ c = q :=
    nervePosetJoinHomEquiv_symm_inl _
  have hcLim : IsLimitDiagram c := by
    rw [isLimitDiagram_nerve_iff, hcR]
    have hApex : leftConeApex c = u := by
      dsimp only [leftConeApex]
      change nerveEquiv ((simplicialJoinInl (Δ[0] : SSet.{1}) _ ≫ c).app
        (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = u
      rw [hcL]; rfl
    rw [hApex]
    exact isGLB_sInf _
  exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨c, hcR⟩,
    by rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]⟩

/-- Small colimits in the nerve of a frame `U` are universal. -/
theorem hasSmallUniversalColimits_nerve (U : Type 1) [Order.Frame U] :
    HasSmallUniversalColimits.{1, 0} (nerve U) := by
  let X : SSet.{1} := nerve U
  intro K _
  have hColimK : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c := fun d ↦ by
    obtain ⟨q, hqbase, hqcol⟩ := admitsSmallColimits_nerve U d
    exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hqbase⟩,
      by rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]⟩
  refine (hasUniversalColimitsOfShape_iff_cartesianTransformation
    isCartesianFibration_arrowEndpoint_nerve hColimK).2 fun α hα hCol1 ↦ ?_
  let α' : simplicialJoin K (Δ[0] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj X := α
  rw [isColimitDiagram_nerve_iff] at hCol1 ⊢
  let u : U := rightConeApex (α' ≫ arrowEndpoint X 0)
  -- For each vertex `k : K _⦋0⦌`, the cone leg square is a pullback square, hence a binary meet!
  have hMeet (k : K _⦋0⦌) :
      posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ α' ≫ arrowEndpoint X 0) k =
        posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ α' ≫ arrowEndpoint X 1) k ⊓ u := by
    let leg : (Δ[1] : SSet.{1}) ⟶ simplicialJoin K (Δ[0] : SSet.{1}) := rightConeLeg k
    have hCart : IsCartesianEdge (arrowEndpoint X 1) (leg ≫ α') :=
      (isCartesianTransformation_iff_cartesianEdges α).1 hα leg
    have hPb : IsPullbackSquare (uncurry (leg ≫ α')) :=
      (isCartesianEdge_arrowTarget_iff_isPullbackSquare (leg ≫ α')).1 hCart
    have hGLB := (isPullbackSquare_nerve_iff (uncurry (leg ≫ α'))).1 hPb
    have hLeg0 : stdSimplex.δ (1 : Fin 2) ≫ leg =
        SSet.const k ≫ simplicialJoinInl K (Δ[0] : SSet.{1}) := by
      dsimp only [leg, rightConeLeg]
      rw [← Category.assoc]
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] := by
        apply (Iso.comp_inv_eq _).2
        have hδ : stdSimplex.δ (1 : Fin 2) =
            stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) :=
          congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
        exact hδ.trans (simplicialJoinStdIso_inl 0 0).symm
      rw [h1, simplicialJoinInl_naturality]
    have hLeg1 : stdSimplex.δ (0 : Fin 2) ≫ leg = simplicialJoinInr K (Δ[0] : SSet.{1}) := by
      dsimp only [leg, rightConeLeg]
      rw [← Category.assoc]
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] := by
        apply (Iso.comp_inv_eq _).2
        have hδ : stdSimplex.δ (0 : Fin 2) =
            stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) :=
          congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
        exact hδ.trans (simplicialJoinStdIso_inr 0 0).symm
      rw [h1, simplicialJoinInr_naturality, Category.id_comp]
    have hCorner (i j : Fin 2) :
        squareCorner (uncurry (leg ≫ α')) i j =
          nerveEquiv (((leg ≫ α') ≫ arrowEndpoint X i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) :=
      rfl
    have hc00 : squareCorner (uncurry (leg ≫ α')) 0 0 =
        posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ α' ≫ arrowEndpoint X 0) k := by
      rw [hCorner 0 0]
      dsimp only [posetNerveEval]
      congr 1
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero,
        SSet.yonedaEquiv_symm_zero, ← stdSimplex.δ_one_eq_const]
      rw [← Category.assoc, ← Category.assoc, hLeg0, Category.assoc, Category.assoc]
    have hc10 : squareCorner (uncurry (leg ≫ α')) 1 0 =
        posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ α' ≫ arrowEndpoint X 1) k := by
      rw [hCorner 1 0]
      dsimp only [posetNerveEval]
      congr 1
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero,
        SSet.yonedaEquiv_symm_zero, ← stdSimplex.δ_one_eq_const]
      rw [← Category.assoc, ← Category.assoc, hLeg0, Category.assoc, Category.assoc]
    have hc01 : squareCorner (uncurry (leg ≫ α')) 0 1 = u := by
      rw [hCorner 0 1]
      dsimp only [u, rightConeApex]
      congr 1
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
        ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
        ← stdSimplex.δ_zero_eq_const]
      have hId : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{1}) ⟶ Δ[0]) = 𝟙 Δ[0] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hId, Category.id_comp, ← Category.assoc, ← Category.assoc, hLeg1, Category.assoc]
    rw [hc00, hc10, hc01] at hGLB
    exact hGLB.unique isGLB_pair
  -- Also `u ≤ rightConeApex (α' ≫ arrowEndpoint X 1)` from the apex arrow of `α'`!
  have huLe : u ≤ rightConeApex (α' ≫ arrowEndpoint X 1) := by
    let eApex := arrowVertexEdge ((simplicialJoinInr K (Δ[0] : SSet.{1}) ≫ α').app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0))
    have hSrc : eApex.edge.obj 0 = u := congrArg nerveEquiv eApex.src_eq
    have hTgt : eApex.edge.obj 1 = rightConeApex (α' ≫ arrowEndpoint X 1) :=
      congrArg nerveEquiv eApex.tgt_eq
    rw [← hSrc, ← hTgt]
    exact leOfHom (eApex.edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  -- Distribute `⊓ u` over the supremum in the frame `U`!
  let S : Set U :=
    Set.range (posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ α' ≫ arrowEndpoint X 1))
  have hCol1' : IsLUB S (rightConeApex (α' ≫ arrowEndpoint X 1)) := hCol1
  have hRng : Set.range (posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ α' ≫ arrowEndpoint X 0)) =
      (· ⊓ u) '' S := by
    ext w
    simp only [S, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨_, ⟨k, rfl⟩, (hMeet k).symm⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, hMeet k⟩
  change IsLUB (Set.range (posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫
    α' ≫ arrowEndpoint X 0))) u
  rw [hRng]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, _, rfl⟩
    exact inf_le_right
  · intro b hb
    have hS : rightConeApex (α' ≫ arrowEndpoint X 1) ≤ u ⇨ b :=
      hCol1'.2 fun a ha ↦ le_himp_iff.2 (hb ⟨a, ha, rfl⟩)
    exact (le_inf huLe le_rfl).trans (le_himp_iff.1 hS)

/-- Small colimits in `X` are universal (`HasSmallUniversalColimits.{1, 0} X`). -/
theorem hasSmallUniversalColimits_X : HasSmallUniversalColimits.{1, 0} X :=
  hasSmallUniversalColimits_nerve BoolLocale

/-- Every edge in the nerve of a partial order is a monomorphism. -/
theorem isMonomorphism_of_edge {U : Type 1} [PartialOrder U] {a b : (nerve U) _⦋0⦌}
    (e : SSet.Edge a b) :
    IsMonomorphism e := by
  apply isMonomorphism_of_isCartesianEdge_minSquare
  rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, isPullbackSquare_nerve_iff]
  have h0 : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, ← stdSimplex.δ_one_eq_const]
    exact e.δ_one_yonedaEquiv_symm
  have h1 : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, ← stdSimplex.δ_zero_eq_const]
    exact e.δ_zero_yonedaEquiv_symm
  have hCorner (i j : Fin 2) :
      squareCorner (uncurry (minSquare (SSet.yonedaEquiv.symm e.edge))) i j =
        nerveEquiv (if i = 1 ∧ j = 1 then b else a) := by
    dsimp only [squareCorner]
    congr 1
    fin_cases i <;> fin_cases j
    · exact h0
    · exact h0
    · exact h0
    · exact h1
  rw [hCorner 1 0, hCorner 0 1, hCorner 0 0]
  change IsGLB ({nerveEquiv a, nerveEquiv a} : Set U) (nerveEquiv a)
  rw [Set.pair_eq_singleton]
  exact isGLB_singleton

/-- The inclusion edge `{0} ⊂ {0, 1}` in `X`. -/
private def edgeZeroUniv : SSet.Edge vZero vUniv :=
  SSet.Edge.mk
    (ComposableArrows.mk₁ (X₀ := ULift.up ({0} : Set (Fin 2))) (X₁ := ULift.up (Set.univ : Set (Fin 2)))
      (homOfLE (Set.subset_univ _)))
    (nerveEquiv.injective rfl) (nerveEquiv.injective rfl)

/-- The inclusion edge `{1} ⊂ {0, 1}` in `X`. -/
private def edgeOneUniv : SSet.Edge vOne vUniv :=
  SSet.Edge.mk
    (ComposableArrows.mk₁ (X₀ := ULift.up ({1} : Set (Fin 2))) (X₁ := ULift.up (Set.univ : Set (Fin 2)))
      (homOfLE (Set.subset_univ _)))
    (nerveEquiv.injective rfl) (nerveEquiv.injective rfl)

/-- Genuine non-constant moving witness for HTT Lemma 6.4.3.5 on `X = nerve (ULift (Set (Fin 2)))`:
there exists a regular cardinal `τ` such that `X` is `τ`-accessible, and `X^τ` contains the
distinct vertices `vUniv`, `vZero`, `vOne`, `vEmpty`, witnessed via:
* the empty finite limit (`vUniv` is terminal),
* the non-constant proper subobjects `vZero ↣ vUniv` and `vOne ↣ vUniv` (`vZero ≠ vUniv`,
  `vOne ≠ vUniv`), and
* the non-constant binary product cone `vEmpty = vZero × vOne` over `∂Δ[1]` (`vZero ≠ vOne`,
  `vEmpty ≠ vZero`, `vEmpty ≠ vOne`). -/
theorem moving_subobject_and_finiteLimit_stability_witness :
    ∃ τ : Cardinal.{0}, τ.IsRegular ∧
      IsKappaAccessibleQuasicategory.{1, 0, 0} X τ ∧
      vZero ≠ vUniv ∧ vOne ≠ vUniv ∧ vZero ≠ vOne ∧ vEmpty ≠ vZero ∧ vEmpty ≠ vOne ∧
      IsMonomorphism edgeZeroUniv ∧ IsMonomorphism edgeOneUniv ∧
      IsKappaCompactObject.{1, 0, 0} τ vUniv ∧
      IsKappaCompactObject.{1, 0, 0} τ vZero ∧
      IsKappaCompactObject.{1, 0, 0} τ vOne ∧
      IsKappaCompactObject.{1, 0, 0} τ vEmpty := by
  obtain ⟨τ, hτReg, hτAcc, hSub, hFinLim⟩ :=
    exists_regularCardinal_accessible_stable_subobjects_finiteLimits
      isPresentable_X hasSmallUniversalColimits_X
  -- 1. `vUniv` is the empty finite limit (terminal object of `X`), hence `τ`-compact.
  have hUnivComp : IsKappaCompactObject.{1, 0, 0} τ vUniv := by
    let K₀ : SSet.{1} := (⊥ : (Δ[0] : SSet.{1}).Subcomplex).toSSet
    have hK₀Empty : IsEmpty K₀.N := ⟨fun s ↦ s.simplex.2⟩
    have : K₀.Finite := ⟨inferInstance⟩
    let c₀ : simplicialJoin (Δ[0] : SSet.{1}) K₀ ⟶ X := SSet.const vUniv
    have hc₀Lim : IsLimitDiagram c₀ := by
      rw [isLimitDiagram_nerve_iff]
      have hRng : Set.range (posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{1}) K₀ ≫ c₀)) = ∅ := by
        ext w; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        intro k; exact k.2.elim
      change IsGLB (Set.range (posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{1}) K₀ ≫ c₀)))
        (leftConeApex c₀)
      rw [hRng]
      have hApex : leftConeApex c₀ = ULift.up (Set.univ : Set (Fin 2)) := rfl
      rw [hApex]
      exact isGLB_empty_iff.2 fun b ↦ Set.subset_univ b.down
    have hBase₀ : ∀ k : K₀ _⦋0⦌,
        IsKappaCompactObject.{1, 0, 0} τ
          ((simplicialLeftConeDiagram.app K₀ ≫ c₀).app (op ⦋0⦌) k) := fun k ↦ k.2.elim
    exact hFinLim (K := K₀) c₀ hc₀Lim hBase₀
  -- 2. Apply subobject stability to the non-constant monomorphisms `vZero ↣ vUniv` and `vOne ↣ vUniv`.
  have hm0 : IsMonomorphism edgeZeroUniv := isMonomorphism_of_edge edgeZeroUniv
  have hm1 : IsMonomorphism edgeOneUniv := isMonomorphism_of_edge edgeOneUniv
  have hZeroComp : IsKappaCompactObject.{1, 0, 0} τ vZero := hSub edgeZeroUniv hm0 hUnivComp
  have hOneComp : IsKappaCompactObject.{1, 0, 0} τ vOne := hSub edgeOneUniv hm1 hUnivComp
  -- 3. Apply finite-limit stability to the non-constant binary product cone `vEmpty = vZero ∩ vOne`
  --    indexed by `∂Δ[1]`.
  have hEmptyComp : IsKappaCompactObject.{1, 0, 0} τ vEmpty := by
    let K₂ : SSet.{1} := (∂Δ[1] : SSet.{1})
    have : K₂.Finite := inferInstanceAs (∂Δ[1] : SSet.{1}).Finite
    let d₂ : K₂ ⟶ X :=
      (nervePosetHomEquiv K₂ BoolLocale).symm
        ⟨fun v ↦ if stdSimplex.obj₀Equiv v.1 = 0 then ULift.up {0} else ULift.up {1}, by
          intro e
          have hEq : K₂.δ 1 e = K₂.δ 0 e := by
            rcases e with ⟨s, hs⟩
            obtain ⟨i, hi⟩ := (mem_boundary_iff_notMem_range s).1 hs
            have hNe : ∀ a : Fin 2, (stdSimplex.objEquiv s).toOrderHom a ≠ i :=
              fun a ha ↦ hi ⟨a, ha⟩
            have hConst : ∀ a b : Fin 2, (stdSimplex.objEquiv s).toOrderHom a =
                (stdSimplex.objEquiv s).toOrderHom b := by
              intro a b
              have hCases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
              have ha := hNe a
              have hb := hNe b
              rcases hCases ((stdSimplex.objEquiv s).toOrderHom a) with ha0 | ha1 <;>
                rcases hCases ((stdSimplex.objEquiv s).toOrderHom b) with hb0 | hb1 <;>
                fin_cases i <;> simp_all
            apply Subtype.ext
            apply stdSimplex.obj₀Equiv.injective
            exact hConst 0 1
          rw [hEq]⟩
    let qEmpty : (Δ[0] : SSet.{1}) ⟶ X := SSet.const vEmpty
    let c₂ : simplicialJoin (Δ[0] : SSet.{1}) K₂ ⟶ X :=
      (nervePosetJoinHomEquiv Δ[0] K₂ BoolLocale).symm
        ⟨(qEmpty, d₂), fun _ k ↦ show (∅ : Set (Fin 2)) ⊆ (posetNerveEval d₂ k).down from
          Set.empty_subset _⟩
    have hc₂R : simplicialJoinInr (Δ[0] : SSet.{1}) K₂ ≫ c₂ = d₂ :=
      nervePosetJoinHomEquiv_symm_inr _
    have hc₂L : simplicialJoinInl (Δ[0] : SSet.{1}) K₂ ≫ c₂ = qEmpty :=
      nervePosetJoinHomEquiv_symm_inl _
    have hc₂Lim : IsLimitDiagram c₂ := by
      rw [isLimitDiagram_nerve_iff]
      change IsGLB (Set.range (posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{1}) K₂ ≫ c₂)))
        (leftConeApex c₂)
      rw [hc₂R]
      have hApex : leftConeApex c₂ = ULift.up (∅ : Set (Fin 2)) := by
        dsimp only [leftConeApex]
        change nerveEquiv ((simplicialJoinInl (Δ[0] : SSet.{1}) K₂ ≫ c₂).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) = _
        rw [hc₂L]; rfl
      rw [hApex]
      refine ⟨fun w hw ↦ Set.empty_subset w.down, fun w hw ↦ ?_⟩
      have h0 : w ≤ ULift.up ({0} : Set (Fin 2)) := hw ⟨⟨stdSimplex.obj₀Equiv.symm 0,
          (mem_boundary_iff_notMem_range _).2 ⟨1, fun ⟨a, ha⟩ ↦ by
            fin_cases a; exact absurd ha (by decide)⟩⟩, by
        change (nervePosetHomEquiv K₂ BoolLocale d₂).1 _ = _
        dsimp only [d₂]
        rw [Equiv.apply_symm_apply]
        simp only [Equiv.apply_symm_apply, ↓reduceIte]⟩
      have h1 : w ≤ ULift.up ({1} : Set (Fin 2)) := hw ⟨⟨stdSimplex.obj₀Equiv.symm 1,
          (mem_boundary_iff_notMem_range _).2 ⟨0, fun ⟨a, ha⟩ ↦ by
            fin_cases a; exact absurd ha (by decide)⟩⟩, by
        change (nervePosetHomEquiv K₂ BoolLocale d₂).1 _ = _
        dsimp only [d₂]
        rw [Equiv.apply_symm_apply]
        simp only [Equiv.apply_symm_apply]
        rfl⟩
      intro a ha
      have ha0 : a = 0 := h0 ha
      have ha1 : a = 1 := h1 ha
      exact absurd (ha0.symm.trans ha1) (by decide)
    have hBase₂ : ∀ k : K₂ _⦋0⦌,
        IsKappaCompactObject.{1, 0, 0} τ
          ((simplicialLeftConeDiagram.app K₂ ≫ c₂).app (op ⦋0⦌) k) := by
      intro k
      have hR' : simplicialLeftConeDiagram.app K₂ ≫ c₂ = d₂ := hc₂R
      rw [hR']
      have hd : d₂.app (op ⦋0⦌) k =
          nerveEquiv.symm (if stdSimplex.obj₀Equiv k.1 = 0 then ULift.up {0} else ULift.up {1}) := by
        apply nerveEquiv.injective
        rw [Equiv.apply_symm_apply]
        change (nervePosetHomEquiv K₂ BoolLocale d₂).1 k = _
        dsimp only [d₂]
        rw [Equiv.apply_symm_apply]
      rw [hd]
      split_ifs
      · exact hZeroComp
      · exact hOneComp
    have hRes := hFinLim (K := K₂) c₂ hc₂Lim hBase₂
    have hApexV : c₂.app (op ⦋0⦌) (simplicialLeftConeVertex K₂) = vEmpty := by
      have h := congrArg SSet.yonedaEquiv hc₂L
      exact h.trans (SSet.yonedaEquiv_const vEmpty)
    exact hApexV ▸ hRes
  -- Distinctness of all four vertices!
  have hne0U : vZero ≠ vUniv := fun h ↦ by
    have hSet : ({0} : Set (Fin 2)) = Set.univ := congrArg (fun v : X _⦋0⦌ ↦ (v.obj 0).down) h
    have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hSet.symm ▸ Set.mem_univ 1
    exact absurd this (by decide)
  have hne1U : vOne ≠ vUniv := fun h ↦ by
    have hSet : ({1} : Set (Fin 2)) = Set.univ := congrArg (fun v : X _⦋0⦌ ↦ (v.obj 0).down) h
    have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hSet.symm ▸ Set.mem_univ 0
    exact absurd this (by decide)
  have hne01 : vZero ≠ vOne := fun h ↦ by
    have hSet : ({0} : Set (Fin 2)) = {1} := congrArg (fun v : X _⦋0⦌ ↦ (v.obj 0).down) h
    have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hSet ▸ Set.mem_singleton 0
    exact absurd this (by decide)
  have hneE0 : vEmpty ≠ vZero := fun h ↦ by
    have hSet : (∅ : Set (Fin 2)) = {0} := congrArg (fun v : X _⦋0⦌ ↦ (v.obj 0).down) h
    have : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := hSet.symm ▸ Set.mem_singleton 0
    exact this
  have hneE1 : vEmpty ≠ vOne := fun h ↦ by
    have hSet : (∅ : Set (Fin 2)) = {1} := congrArg (fun v : X _⦋0⦌ ↦ (v.obj 0).down) h
    have : (1 : Fin 2) ∈ (∅ : Set (Fin 2)) := hSet.symm ▸ Set.mem_singleton 1
    exact this
  exact ⟨τ, hτReg, hτAcc, hne0U, hne1U, hne01, hneE0, hneE1, hm0, hm1,
    hUnivComp, hZeroComp, hOneComp, hEmptyComp⟩

end

end HigherToposTheory.Examples.CompactSubobjectStability
