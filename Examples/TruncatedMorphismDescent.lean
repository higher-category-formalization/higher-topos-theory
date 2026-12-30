module

import HigherToposTheory
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowPresentation

/-!
# Examples for descent of `(n - 2)`-truncated morphisms (HTT Theorem 6.4.4.5)

This file exercises the public API of `HigherToposTheory.TruncatedMorphismDescent` via the root
`import HigherToposTheory
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowPresentation` with:

1. **Positive witness 1 (`SSet.coherentIso.{0}`, the walking isomorphism with two distinct vertices)**:
   verifies all hypotheses of `truncatedMorphismDescent_tfae` and `truncatedMorphismDescent_nat_tfae`
   (`AdmitsSmallColimits`, `HasSmallUniversalColimits`, `HasDisjointCoproducts`, and
   `HasTruncatedPushoutDescent`), deduces all five equivalent conditions at degree `k = -1`
   (`n = 1`), verifies `isCartesianFibration_truncatedArrowTarget` and
   `isRightFibration_truncatedArrowPullbackTarget`, and exhibits a nonconstant `(-1)`-truncated
   morphism with distinct endpoints (`x₀ ≠ x₁`).
2. **Positive witness 2 (`spaces.{u}`, the ∞-category of spaces)**:
   verifies `HasTruncatedPushoutDescent k spaces.{u}` for every integer `k : ℤ` directly from
   HTT Lemma 6.1.3.14(2) (`HigherToposTheory.originalArrowPushout`).
3. **Negative & boundary witness (`nerve (Fin 2)`, the walking arrow `0 → 1`)**:
   - **Disjointness failure**: `¬ HasDisjointCoproducts (nerve (Fin 2))` (the pushout square
     `0 → 1, 0 → 1, 1 → 1, 1 → 1` has initial upper-left corner `0` but is not a pullback).
   - **Boundary positive at `k = -2`**: `HasTruncatedPushoutDescent (-2) (nerve (Fin 2))`
     (every `(-2)`-truncated morphism is an equivalence, hence an identity in the poset `Fin 2`,
     so pushout descent holds at degree `-2`).
   - **Negative at `k = -1`**: `¬ HasTruncatedPushoutDescent (-1) (nerve (Fin 2))`
     (the explicit pushout square of arrows `(0 → 0) → (0 → 1)`, `(0 → 0) → (1 → 1)`,
     `(0 → 1) → (1 → 1)`, `(1 → 1) → (1 → 1)` has `(-1)`-truncated span vertices and Cartesian
     north and west edges, yet its east edge `(0 → 1) → (1 → 1)` is not Cartesian).
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.TruncatedMorphismDescent
open HigherToposTheory.DisjointCoproductPullback
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.TruncatedMorphismDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### 1. Positive witness: `SSet.coherentIso.{0}` -/

private theorem trivialKan_coherentIso :
    trivialKanFibrations (terminal.from SSet.coherentIso.{0}) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro _ _ _ hi
  exact SSet.coherentIso.rlp_terminal_from _ hi

private theorem colimitDiagram_coherentIso {K : SSet.{0}} (q : simplicialRightCone K ⟶ SSet.coherentIso.{0}) :
    IsColimitDiagram q :=
  (isRelativeColimitDiagram_terminal_iff q).1
    (isRelativeColimitDiagram_of_trivialKanFibrations trivialKan_coherentIso q)

private theorem mono_opFunctor_map {A B : SSet.{0}} (i : A ⟶ B) [Mono i] :
    Mono (SSet.opFunctor.map i) := by
  have : ∀ d, Mono ((SSet.opFunctor.map i).app d) := fun d ↦ inferInstanceAs (Mono (i.app d))
  exact NatTrans.mono_of_mono_app _

private theorem mono_leftConeDiagram (K : SSet.{0}) :
    Mono (simplicialLeftConeDiagram.app K) := by
  have h : Mono ((𝟙_ SSet.{0}) ◁ simplicialJoinInr (Δ[0] : SSet.{0}) K) :=
    HigherToposTheory.mono_productJoinInr (𝟙_ SSet.{0}) (Δ[0] : SSet.{0}) K
  have hEq : simplicialJoinInr (Δ[0] : SSet.{0}) K =
      (λ_ K).inv ≫ ((𝟙_ SSet.{0}) ◁ simplicialJoinInr (Δ[0] : SSet.{0}) K) ≫
        (λ_ (simplicialJoin (Δ[0] : SSet.{0}) K)).hom := by
    rw [← Category.assoc, ← MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  change Mono (simplicialJoinInr (Δ[0] : SSet.{0}) K)
  rw [hEq]
  exact mono_comp _ _

private theorem trivialKan_coherentIso_op :
    trivialKanFibrations (terminal.from SSet.coherentIso.{0}.op) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro A B i hi
  refine ⟨fun {t b} _ ↦ ?_⟩
  let : Mono i := hi
  let : Mono (SSet.opFunctor.map i) := mono_opFunctor_map i
  let e := SSet.opFunctorCompOpFunctorIso.app SSet.coherentIso.{0}
  have hLift := SSet.coherentIso.rlp_terminal_from (SSet.opFunctor.map i) inferInstance
  have sq : CommSq (SSet.opFunctor.map t ≫ e.hom) (SSet.opFunctor.map i)
      (terminal.from SSet.coherentIso.{0}) (terminal.from B.op) := ⟨terminal.hom_ext _ _⟩
  let _ := hLift.sq_hasLift sq
  refine ⟨⟨{
    l := (SSet.opFunctorCompOpFunctorIso.app B).inv ≫ SSet.opFunctor.map (sq.lift ≫ e.inv) ≫
      (SSet.opFunctorCompOpFunctorIso.app SSet.coherentIso.{0}.op).hom
    fac_left := ?_
    fac_right := terminal.hom_ext _ _ }⟩⟩
  have hNat : i ≫ (SSet.opFunctorCompOpFunctorIso.app B).inv =
      (SSet.opFunctorCompOpFunctorIso.app A).inv ≫ SSet.opFunctor.map (SSet.opFunctor.map i) :=
    SSet.opFunctorCompOpFunctorIso.inv.naturality i
  have hNatT : SSet.opFunctor.map (SSet.opFunctor.map t) ≫
      (SSet.opFunctorCompOpFunctorIso.app SSet.coherentIso.{0}.op).hom =
      (SSet.opFunctorCompOpFunctorIso.app A).hom ≫ t :=
    SSet.opFunctorCompOpFunctorIso.hom.naturality t
  rw [← Category.assoc, hNat, Category.assoc,
    ← Category.assoc (SSet.opFunctor.map (SSet.opFunctor.map i)),
    ← Functor.map_comp, sq.fac_left_assoc, Category.assoc, e.hom_inv_id,
    show SSet.opFunctor.map t ≫ 𝟙 ((SSet.opFunctor ⋙ SSet.opFunctor).obj SSet.coherentIso.{0}) =
      SSet.opFunctor.map t from Category.comp_id _,
    hNatT, Iso.inv_hom_id_assoc]

private theorem limitDiagram_coherentIso {K : SSet.{0}} (q : simplicialLeftCone K ⟶ SSet.coherentIso.{0}) :
    IsLimitDiagram q := by
  rw [isLimitDiagram_iff_isColimitDiagram_opposite]
  exact (isRelativeColimitDiagram_terminal_iff _).1
    (isRelativeColimitDiagram_of_trivialKanFibrations trivialKan_coherentIso_op _)

private theorem admitsSmallColimits_coherentIso :
    PresheafAmbient.AdmitsSmallColimits.{0, 0} SSet.coherentIso.{0} := by
  intro K _ d
  let i := simplicialLeftConeDiagram.app K.op
  have : Mono i := mono_leftConeDiagram K.op
  have hLift : HasLiftingProperty i (terminal.from SSet.coherentIso.{0}.op) :=
    (trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKan_coherentIso_op) i inferInstance
  have sq : CommSq (SSet.opFunctor.map d) i (terminal.from SSet.coherentIso.{0}.op) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  let _ := hLift.sq_hasLift sq
  let v : (simplicialOvercategory (SSet.opFunctor.map d)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv (SSet.opFunctor.map d)).symm ⟨sq.lift, sq.fac_left⟩
  let c : (simplicialUndercategory d) _⦋0⦌ :=
    SSet.opObjEquiv ((simplicialUndercategoryOpIso d).inv.app (op ⦋0⦌) v)
  let q := simplicialUndercategoryVertexEquiv d c
  exact ⟨q.val, q.property, colimitDiagram_coherentIso q.val⟩

private theorem pullbacks_coherentIso :
    IsCartesianFibration (arrowEndpoint SSet.coherentIso.{0} 1) := by
  apply isCartesianFibration_arrowTarget_iff_cospanLimits.2
  intro p
  let i := simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{0})
  have : Mono i := mono_leftConeDiagram (Λ[2, 2] : SSet.{0})
  have hLift := SSet.coherentIso.rlp_terminal_from i inferInstance
  have sq : CommSq p i (terminal.from SSet.coherentIso.{0}) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  let _ := hLift.sq_hasLift sq
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨sq.lift, sq.fac_left⟩, ?_⟩
  rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  exact limitDiagram_coherentIso sq.lift

private theorem hasSmallUniversalColimits_coherentIso :
    HasSmallUniversalColimits.{0, 0} SSet.coherentIso.{0} := by
  intro K _
  refine (hasUniversalColimitsOfShape_iff_cartesianTransformation pullbacks_coherentIso fun d ↦ ?_).2
    (fun α _ _ ↦ colimitDiagram_coherentIso _)
  obtain ⟨q, hq, hcol⟩ := admitsSmallColimits_coherentIso d
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩, ?_⟩
  rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  exact hcol

private theorem hasDisjointCoproducts_coherentIso :
    HasDisjointCoproducts SSet.coherentIso.{0} :=
  fun s _ _ ↦ (isPullbackSquare_iff_isLimitDiagram_cospan s).2 (limitDiagram_coherentIso _)

private theorem hasTruncatedPushoutDescent_coherentIso (k : ℤ) :
    HasTruncatedPushoutDescent k SSet.coherentIso.{0} := by
  intro s _ _ _ _ _ _
  exact ⟨(isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2 (limitDiagram_coherentIso _),
    (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2 (limitDiagram_coherentIso _)⟩

/-- **Positive witness 1:** On `SSet.coherentIso.{0}`, all five conditions of HTT Theorem 6.4.4.5
hold at degree `k = -1` (`n = 1`), the fibrations of Notation 6.4.4.2 are Cartesian / right
fibrations, and the walking isomorphism `x₀ → x₁` is a nonconstant `(-1)`-truncated morphism
with distinct endpoints. -/
example :
    HasTruncatedPushoutDescent (-1) SSet.coherentIso.{0} ∧
      IsLocalArrowClass.{0, 0} (truncatedMorphismClass (-1) SSet.coherentIso.{0}) ∧
      RightFibrationClassifierPreservesSmallLimits.{0, 0} (-1) SSet.coherentIso.{0} ∧
      HasSmallTruncatedDescent.{0, 0} (-1) SSet.coherentIso.{0} ∧
      HasSmallTruncatedDescentIff.{0, 0} (-1) SSet.coherentIso.{0} ∧
      IsCartesianFibration (truncatedArrowTarget (-1) SSet.coherentIso.{0}) ∧
      IsRightFibration (truncatedArrowPullbackTarget (-1) SSet.coherentIso.{0}) ∧
      SSet.yonedaEquiv.symm SSet.coherentIso.hom.{0}.edge ∈
        truncatedMorphismClass (-1) SSet.coherentIso.{0} ∧
      SSet.coherentIso.x₀.{0} ≠ SSet.coherentIso.x₁.{0} := by
  have hTFAE := truncatedMorphismDescent_nat_tfae
    admitsSmallColimits_coherentIso hasSmallUniversalColimits_coherentIso
    hasDisjointCoproducts_coherentIso 1
  norm_num at hTFAE
  have h1 : HasTruncatedPushoutDescent (-1) SSet.coherentIso.{0} :=
    hasTruncatedPushoutDescent_coherentIso (-1)
  have hMem : SSet.yonedaEquiv.symm SSet.coherentIso.hom.{0}.edge ∈
      truncatedMorphismClass (-1) SSet.coherentIso.{0} := by
    rw [mem_truncatedMorphismClass_iff]
    let p := terminal.from SSet.coherentIso.{0}
    let e := SSet.Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm SSet.coherentIso.hom.{0}.edge))
    have hRight : IsRightFibration p := by
      apply (isRightFibration_iff_rightFibrations _).2
      rintro _ _ _ ⟨_, _⟩
      exact SSet.coherentIso.rlp_terminal_from _ inferInstance
    have hEdge := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1 hRight).2
      (SSet.yonedaEquiv.symm e.edge)
    have hEq := (isCartesianEdge_iff_isIso_homMk_of_isTerminal p terminalIsTerminal e).1 hEdge
    exact ((isTruncatedMorphism_neg_two_iff_isIso e).2 hEq).mono (by decide)
  refine ⟨h1, (hTFAE.out 1 2).1 h1, (hTFAE.out 1 3).1 h1, (hTFAE.out 1 4).1 h1,
    (hTFAE.out 1 5).1 h1,
    HigherToposTheory.TruncatedMorphismDescent.isCartesianFibration_truncatedArrowTarget (-1) pullbacks_coherentIso,
    HigherToposTheory.TruncatedMorphismDescent.isRightFibration_truncatedArrowPullbackTarget (-1) pullbacks_coherentIso,
    hMem, coherentIso_x₀_ne_x₁⟩

/-! ### 2. Positive witness: `spaces.{u}` (HTT Lemma 6.1.3.14(2)) -/

/-- **Positive witness 2:** In `spaces.{u}`, pushout descent `HasTruncatedPushoutDescent k spaces.{u}`
holds unconditionally for every integer `k : ℤ` by HTT Lemma 6.1.3.14(2) (`originalArrowPushout`). -/
example (k : ℤ) : HasTruncatedPushoutDescent k spaces.{u} := by
  intro s hs hT hL _ _ _
  obtain ⟨hB, hR⟩ := originalArrowPushout s hs hT hL
  exact ⟨hR, hB⟩

/-! ### 3. Negative & boundary witness: `nerve (Fin 2)` (the walking arrow `0 → 1`) -/

private abbrev Two : SSet.{0} := nerve (Fin 2)

/-- Build a simplicial map `Δ[1] ⊗ Δ[1] ⟶ nerve (Fin 2)` from a monotone map `Fin 2 × Fin 2 → Fin 2`. -/
private def twoSquare (f : Fin 2 → Fin 2 → Fin 2)
    (hf : ∀ a₁ a₂ b₁ b₂, a₁ ≤ a₂ → b₁ ≤ b₂ → f a₁ b₁ ≤ f a₂ b₂) :
    ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⟶ Two where
  app d := TypeCat.ofHom fun p ↦
    { obj := fun i ↦ f ((stdSimplex.objEquiv p.1).toOrderHom i) ((stdSimplex.objEquiv p.2).toOrderHom i)
      map := fun h ↦ homOfLE (hf _ _ _ _
        ((stdSimplex.objEquiv p.1).toOrderHom.monotone (leOfHom h))
        ((stdSimplex.objEquiv p.2).toOrderHom.monotone (leOfHom h))) }
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro p
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem twoSquare_corner (f : Fin 2 → Fin 2 → Fin 2) (hf) (a b : Fin 2) :
    HigherToposTheory.squareCorner (twoSquare f hf) a b = f a b := rfl

private theorem isInitial_zero_two :
    LeanFormalizations.Quasicategories.IsInitial Two (ComposableArrows.mk₀ (0 : Fin 2)) := by
  rw [HigherToposTheory.isInitial_iff_isColimitDiagram_empty,
    HigherToposTheory.isColimitDiagram_nerve_iff]
  refine ⟨fun x hx ↦ ?_, fun y _ ↦ Fin.zero_le y⟩
  rcases hx with ⟨k, _⟩
  let emptySSet : SSet.{0} := (Functor.const _).obj PEmpty
  exact ((initial.to emptySSet).app (op ⦋0⦌) k).elim

/-- **Disjointness failure:** `nerve (Fin 2)` does NOT have disjoint coproducts. -/
example : ¬ HasDisjointCoproducts Two := by
  intro hDis
  let σ : ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⟶ Two :=
    twoSquare (fun a b ↦ if a = 0 ∧ b = 0 then 0 else 1) (by
      intro a₁ a₂ b₁ b₂ ha hb
      fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
        (try exact absurd ha (by decide)) <;>
        (try exact absurd hb (by decide)) <;> decide)
  have hInit : LeanFormalizations.Quasicategories.IsInitial Two (upperLeftCorner σ) := by
    have hEq : upperLeftCorner σ = ComposableArrows.mk₀ (0 : Fin 2) := by
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      fin_cases i
      rfl
    rw [hEq]
    exact isInitial_zero_two
  have hPush : IsPushoutSquare σ := by
    rw [HigherToposTheory.isPushoutSquare_nerve_iff]
    rw [twoSquare_corner, twoSquare_corner, twoSquare_corner]
    change IsLUB ({(1 : Fin 2), 1} : Set (Fin 2)) 1
    exact ⟨fun x hx ↦ by rcases hx with rfl | rfl <;> exact le_rfl,
      fun y hy ↦ hy (Set.mem_insert _ _)⟩
  have hPull : IsPullbackSquare σ := hDis σ hInit hPush
  rw [HigherToposTheory.isPullbackSquare_nerve_iff] at hPull
  rw [twoSquare_corner, twoSquare_corner, twoSquare_corner] at hPull
  have hLe : (1 : Fin 2) ≤ 0 := hPull.2 (fun x hx ↦ by rcases hx with rfl | rfl <;> exact le_rfl)
  exact absurd hLe (by decide)

/-- Every morphism in the poset `nerve (Fin 2)` is `(-1)`-truncated (a monomorphism). -/
private theorem isTruncatedMorphism_neg_one_two {a b : Two _⦋0⦌} (e : Two.Edge a b) :
    IsTruncatedMorphism (-1) e := by
  have hvQ : IsInfinityLimit (cospanDiag e) (selfPullbackVertex e) := by
    rw [isInfinityLimit_iff_isLimitDiagram, selfPullbackVertex, Equiv.apply_symm_apply]
    rw [HigherToposTheory.isLimitDiagram_nerve_iff]
    have hApex : leftConeApex (selfPullbackCone e) = a.obj 0 := by
      have h1 : (simplicialOvercategoryProjection (cospanDiag e)).app (op ⦋0⦌) (selfPullbackVertex e) =
          SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{0}) Λ[2, 2] ≫ selfPullbackCone e) := by
        have h := simplicialOvercategoryProjection_homEquiv (cospanDiag e)
          (SSet.yonedaEquiv.symm (selfPullbackVertex e))
        have hval : (simplicialOvercategoryHomEquiv (cospanDiag e) (Δ[0] : SSet.{0})
            (SSet.yonedaEquiv.symm (selfPullbackVertex e))).val = selfPullbackCone e := by
          rw [← simplicialOvercategoryVertexEquiv_apply_val]
          exact congrArg Subtype.val ((simplicialOvercategoryVertexEquiv (cospanDiag e)).apply_symm_apply _)
        rw [hval, SSet.yonedaEquiv_symm_zero, SSet.const_comp] at h
        have hy := congrArg SSet.yonedaEquiv h
        simpa only [SSet.yonedaEquiv_const] using hy
      have hApexEq : SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{0}) Λ[2, 2] ≫ selfPullbackCone e) = a :=
        h1.symm.trans (selfPullbackVertex_projection e)
      have hpt : (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{0}) _⦋0⦌) =
          SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0})) := by
        apply SSet.stdSimplex.objEquiv.injective; ext t; fin_cases t; rfl
      dsimp only [leftConeApex]
      rw [hpt]
      exact congrArg (fun f : Two _⦋0⦌ ↦ f.obj 0) hApexEq
    rw [hApex]
    have hSrcApp : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a := by
      have h0 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]).app (op ⦋0⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0}))) = stdSimplex.obj₀Equiv.symm 0 := by
        apply SSet.stdSimplex.objEquiv.injective; ext t; fin_cases t; rfl
      rw [← h0]
      exact (congrArg SSet.yonedaEquiv e.δ_one_yonedaEquiv_symm).trans (SSet.yonedaEquiv.apply_symm_apply a)
    have hTgtApp : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b := by
      have h1' : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]).app (op ⦋0⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0}))) = stdSimplex.obj₀Equiv.symm 1 := by
        apply SSet.stdSimplex.objEquiv.injective; ext t; fin_cases t; rfl
      rw [← h1']
      exact (congrArg SSet.yonedaEquiv e.δ_zero_yonedaEquiv_symm).trans (SSet.yonedaEquiv.apply_symm_apply b)
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · rcases hx with ⟨k, rfl⟩
      have hLe : a.obj 0 ≤ b.obj 0 := by
        have hsrc : e.edge.obj 0 = a.obj 0 := congrArg (fun f : Two _⦋0⦌ ↦ f.obj 0) e.src_eq
        have htgt : e.edge.obj 1 = b.obj 0 := congrArg (fun f : Two _⦋0⦌ ↦ f.obj 0) e.tgt_eq
        rw [← hsrc, ← htgt]
        exact leOfHom (e.edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
      have hk : (simplicialJoinInr (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0}) ≫ selfPullbackCone e).app (op ⦋0⦌) k =
          (cospanDiag e).app (op ⦋0⦌) k := by
        rw [simplicialJoinInr_selfPullbackCone]
      change a.obj 0 ≤ ((simplicialJoinInr (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0}) ≫ selfPullbackCone e).app (op ⦋0⦌) k).obj 0
      rw [hk]
      have hVert (j : Fin 3) (hj : stdSimplex.obj₀Equiv k.1 = j) :
          a.obj 0 ≤ ((cospanDiag e).app (op ⦋0⦌) k).obj 0 := by
        have hkEq : k.1 = stdSimplex.obj₀Equiv.symm j := by
          rw [← hj, Equiv.symm_apply_apply]
        fin_cases j
        · have hk0 : k = SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
            Subtype.ext hkEq
          rw [hk0]
          have hcomp := ConcreteCategory.congr_hom (congrArg (fun g : (Δ[1] : SSet.{0}) ⟶ Two ↦ g.app (op ⦋0⦌))
            (horn₂₂_ι₀₂_comp_cospanDiag e)) (stdSimplex.obj₀Equiv.symm 0)
          change a.obj 0 ≤ ((SSet.horn₂₂.ι₀₂ ≫ cospanDiag e).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0
          rw [hcomp, hSrcApp]
        · have hk1 : k = SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
            Subtype.ext hkEq
          rw [hk1]
          have hcomp := ConcreteCategory.congr_hom (congrArg (fun g : (Δ[1] : SSet.{0}) ⟶ Two ↦ g.app (op ⦋0⦌))
            (horn₂₂_ι₁₂_comp_cospanDiag e)) (stdSimplex.obj₀Equiv.symm 0)
          change a.obj 0 ≤ ((SSet.horn₂₂.ι₁₂ ≫ cospanDiag e).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0
          rw [hcomp, hSrcApp]
        · have hk2 : k = SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) :=
            Subtype.ext hkEq
          rw [hk2]
          have hcomp := ConcreteCategory.congr_hom (congrArg (fun g : (Δ[1] : SSet.{0}) ⟶ Two ↦ g.app (op ⦋0⦌))
            (horn₂₂_ι₀₂_comp_cospanDiag e)) (stdSimplex.obj₀Equiv.symm 1)
          change a.obj 0 ≤ ((SSet.horn₂₂.ι₀₂ ≫ cospanDiag e).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).obj 0
          rw [hcomp, hTgtApp]
          exact hLe
      exact hVert (stdSimplex.obj₀Equiv k.1) rfl
    · apply hy
      refine ⟨SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0), ?_⟩
      change ((simplicialJoinInr (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0}) ≫ selfPullbackCone e).app (op ⦋0⦌) _).obj 0 = a.obj 0
      rw [simplicialJoinInr_selfPullbackCone]
      have hcomp := ConcreteCategory.congr_hom (congrArg (fun g : (Δ[1] : SSet.{0}) ⟶ Two ↦ g.app (op ⦋0⦌))
        (horn₂₂_ι₀₂_comp_cospanDiag e)) (stdSimplex.obj₀Equiv.symm 0)
      change ((SSet.horn₂₂.ι₀₂ ≫ cospanDiag e).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0 = a.obj 0
      rw [hcomp, hSrcApp]
  rw [isTruncatedMorphism_iff_diagonal (by omega : (-1 : ℤ) ≤ -1) e hvQ (SSet.Edge.id (selfPullbackVertex e))]
  change IsTruncatedMorphism (-2) _
  rw [isTruncatedMorphism_neg_two_iff_isIso]
  have hId : (SSet.Edge.id (selfPullbackVertex e)).map (simplicialOvercategoryProjection (cospanDiag e)) =
      SSet.Edge.id ((simplicialOvercategoryProjection (cospanDiag e)).app (op ⦋0⦌) (selfPullbackVertex e)) := by
    apply SSet.Edge.ext
    change (simplicialOvercategoryProjection (cospanDiag e)).app (op ⦋1⦌)
        ((simplicialOvercategory (cospanDiag e)).map (SimplexCategory.σ (0 : Fin 1)).op (selfPullbackVertex e)) =
      Two.map (SimplexCategory.σ (0 : Fin 1)).op
        ((simplicialOvercategoryProjection (cospanDiag e)).app (op ⦋0⦌) (selfPullbackVertex e))
    exact ConcreteCategory.congr_hom
      ((simplicialOvercategoryProjection (cospanDiag e)).naturality (SimplexCategory.σ (0 : Fin 1)).op)
      (selfPullbackVertex e)
  rw [hId, SSet.HomotopyCategory.homMk_id]
  infer_instance

/-- In `nerve (Fin 2)`, an arrow is `(-2)`-truncated iff its source equals its target. -/
private theorem eq_of_isTruncatedMorphism_neg_two_two {a b : Two _⦋0⦌} (e : Two.Edge a b)
    (he : IsTruncatedMorphism (-2) e) : a = b := by
  have hIso : IsIso (SSet.HomotopyCategory.homMk e) :=
    (isTruncatedMorphism_neg_two_iff_isIso e).1 he
  let F : Two.HomotopyCategory ⥤ Fin 2 :=
    SSet.Truncated.HomotopyCategory.descOfTruncation (𝟙 ((SSet.truncation 2).obj Two))
  have hab : e.edge.obj 0 ≤ e.edge.obj 1 := leOfHom (e.edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  have hba : e.edge.obj 1 ≤ e.edge.obj 0 := by
    have hInv := F.map (inv (SSet.HomotopyCategory.homMk e))
    have hsrc : F.obj (SSet.HomotopyCategory.mk a) = e.edge.obj 0 :=
      congrArg (fun f : Two _⦋0⦌ ↦ f.obj 0) e.src_eq.symm
    have htgt : F.obj (SSet.HomotopyCategory.mk b) = e.edge.obj 1 :=
      congrArg (fun f : Two _⦋0⦌ ↦ f.obj 0) e.tgt_eq.symm
    exact leOfHom (eqToHom htgt.symm ≫ hInv ≫ eqToHom hsrc)
  have hEq : e.edge.obj 0 = e.edge.obj 1 := le_antisymm hab hba
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases i
  exact (congrArg (fun f : Two _⦋0⦌ ↦ f.obj 0) e.src_eq.symm).trans
    (hEq.trans (congrArg (fun f : Two _⦋0⦌ ↦ f.obj 0) e.tgt_eq))

/-- Helper: an edge `f : Δ[1] ⟶ Ar Two` is Cartesian iff its uncurried square is a pullback square in `Fin 2`. -/
private theorem isCartesianEdge_two_iff (f : (Δ[1] : SSet.{0}) ⟶ (ihom (Δ[1] : SSet.{0})).obj Two) :
    IsCartesianEdge (arrowEndpoint Two 1) f ↔
      IsGLB ({HigherToposTheory.squareCorner (uncurry f) 1 0,
              HigherToposTheory.squareCorner (uncurry f) 0 1} : Set (Fin 2))
        (HigherToposTheory.squareCorner (uncurry f) 0 0) := by
  rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare,
    HigherToposTheory.isPullbackSquare_nerve_iff]

/-- Any square `σ : Δ[1] ⊗ Δ[1] ⟶ nerve (Fin 2)` can be replaced by a pushout square agreeing
with `σ` on the span `Λ[2, 0]`. -/
private theorem exists_pushout_same_span_two (σ : ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⟶ Two) :
    ∃ q : simplicialRightCone (Λ[2, 0] : SSet.{0}) ⟶ Two,
      simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{0}) ≫ q =
        simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{0}) ≫ horn20RightConeIsoSquare.hom ≫ σ ∧
      IsColimitDiagram q := by
  let v (i j : Fin 2) : Fin 2 := HigherToposTheory.squareCorner σ i j
  have hvLe {i₁ i₂ j₁ j₂ : Fin 2} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) : v i₁ j₁ ≤ v i₂ j₂ := by
    let e : (Δ[1] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) ⊗ Δ[1] :=
      CartesianMonoidalCategory.lift
        (SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨fun t ↦ if t = 0 then i₁ else i₂, by
          intro a b hab; fin_cases a <;> fin_cases b <;>
            (try exact absurd hab (by decide)) <;> simp [hi]⟩))
        (SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨fun t ↦ if t = 0 then j₁ else j₂, by
          intro a b hab; fin_cases a <;> fin_cases b <;>
            (try exact absurd hab (by decide)) <;> simp [hj]⟩))
    have h0 : (SSet.yonedaEquiv (e ≫ σ)).obj 0 = v i₁ j₁ := by
      have hNat : Two.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ((e ≫ σ).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))) =
          (e ≫ σ).app (op ⦋0⦌) ((Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (SSet.yonedaEquiv (𝟙 _))) :=
        (ConcreteCategory.congr_hom ((e ≫ σ).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))).symm
      exact congrArg (fun f : Two _⦋0⦌ ↦ f.obj 0) hNat
    have h1 : (SSet.yonedaEquiv (e ≫ σ)).obj 1 = v i₂ j₂ := by
      have hNat : Two.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op ((e ≫ σ).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))) =
          (e ≫ σ).app (op ⦋0⦌) ((Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (SSet.yonedaEquiv (𝟙 _))) :=
        (ConcreteCategory.congr_hom ((e ≫ σ).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))).symm
      exact congrArg (fun f : Two _⦋0⦌ ↦ f.obj 0) hNat
    rw [← h0, ← h1]
    exact leOfHom ((SSet.yonedaEquiv (e ≫ σ)).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  let f : Fin 2 → Fin 2 → Fin 2 := fun i j ↦
    if i = 1 ∧ j = 1 then max (v 1 0) (v 0 1) else v i j
  have hf : ∀ i₁ i₂ j₁ j₂, i₁ ≤ i₂ → j₁ ≤ j₂ → f i₁ j₁ ≤ f i₂ j₂ := by
    intro i₁ i₂ j₁ j₂ hi hj
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂
    all_goals first
      | exact (absurd hi (by decide))
      | exact (absurd hj (by decide))
      | exact le_rfl
      | exact hvLe (by decide) (by decide)
      | exact le_trans (hvLe (by decide) (by decide)) (le_max_left _ _)
      | exact le_trans (hvLe (by decide) (by decide)) (le_max_right _ _)
  let σ' : ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⟶ Two := twoSquare f hf
  refine ⟨horn20RightConeIsoSquare.hom ≫ σ', ?_, ?_⟩
  · have hInl : simplicialJoinInl (Λ[2, 0] : SSet.{0}) (Δ[0] : SSet.{0}) ≫
        horn20RightConeIsoSquare.hom =
        horn20IsoNerveSpan.hom ≫ nerveMap
          { obj := fun p : SpanPoset.{0} ↦ ⟨p.down.1⟩
            map := fun {x y} h ↦ homOfLE (show (⟨x.down.1⟩ : SquarePoset.{0}) ≤ ⟨y.down.1⟩ from
              have hxy : x ≤ y := leOfHom h
              hxy) } ≫ squareIsoNerve.inv := by
      have h := congrArg (· ≫ squareIsoNerve.inv) horn20RightConeIsoSquare_hom_inl.{0}
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
    change (simplicialJoinInl (Λ[2, 0] : SSet.{0}) (Δ[0] : SSet.{0}) ≫ horn20RightConeIsoSquare.hom) ≫ σ' =
      (simplicialJoinInl (Λ[2, 0] : SSet.{0}) (Δ[0] : SSet.{0}) ≫ horn20RightConeIsoSquare.hom) ≫ σ
    rw [hInl, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    have hSqInv (a b : Fin 2) :
        squareIsoNerve.inv.app (op ⦋0⦌) ((Functor.const _).obj (ULift.up (a, b))) =
          (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm b) := by
      apply Prod.ext <;>
      · apply SSet.stdSimplex.objEquiv.injective; ext t; fin_cases t; rfl
    apply SSet.hom_ext; intro d; cases d with | op n =>
    apply ConcreteCategory.hom_ext; intro x
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    let q : SpanPoset.{0} := (horn20IsoNerveSpan.hom.app (op n) x).obj k
    let a : Fin 2 := q.down.1.1
    let b : Fin 2 := q.down.1.2
    have hNe : ¬ (a = 1 ∧ b = 1) := by
      rintro ⟨ha, hb⟩
      exact q.down.2 (Prod.ext ha hb)
    have hEval (τ : ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⟶ Two) :
        ((horn20IsoNerveSpan.hom ≫ nerveMap
          { obj := fun p : SpanPoset.{0} ↦ ⟨p.down.1⟩
            map := fun {x y} h ↦ homOfLE (show (⟨x.down.1⟩ : SquarePoset.{0}) ≤ ⟨y.down.1⟩ from
              have hxy : x ≤ y := leOfHom h
              hxy) } ≫ squareIsoNerve.inv ≫ τ).app (op n) x).obj k =
          HigherToposTheory.squareCorner τ a b := by
      let g : (Λ[2, 0] : SSet.{0}) ⟶ Two :=
        horn20IsoNerveSpan.hom ≫ nerveMap
          { obj := fun p : SpanPoset.{0} ↦ ⟨p.down.1⟩
            map := fun {x y} h ↦ homOfLE (show (⟨x.down.1⟩ : SquarePoset.{0}) ≤ ⟨y.down.1⟩ from
              have hxy : x ≤ y := leOfHom h
              hxy) } ≫ squareIsoNerve.inv ≫ τ
      have hNat := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ n k).op) x
      change (Two.map (SimplexCategory.const ⦋0⦌ n k).op (g.app (op n) x)).obj 0 = _
      have hNat' : Two.map (SimplexCategory.const ⦋0⦌ n k).op (g.app (op n) x) =
          g.app (op ⦋0⦌) ((Λ[2, 0] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ n k).op x) :=
        hNat.symm
      rw [hNat']
      have hPt : ((horn20IsoNerveSpan.hom ≫ nerveMap
          { obj := fun p : SpanPoset.{0} ↦ ⟨p.down.1⟩
            map := fun {x y} h ↦ homOfLE (show (⟨x.down.1⟩ : SquarePoset.{0}) ≤ ⟨y.down.1⟩ from
              have hxy : x ≤ y := leOfHom h
              hxy) }).app (op ⦋0⦌) ((Λ[2, 0] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ n k).op x)) =
          (Functor.const _).obj (ULift.up (a, b)) := by
        have hNat2 : horn20IsoNerveSpan.hom.app (op ⦋0⦌)
            ((Λ[2, 0] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ n k).op x) =
            (nerve SpanPoset.{0}).map (SimplexCategory.const ⦋0⦌ n k).op
              (horn20IsoNerveSpan.hom.app (op n) x) :=
          ConcreteCategory.congr_hom (horn20IsoNerveSpan.hom.naturality (SimplexCategory.const ⦋0⦌ n k).op) x
        refine CategoryTheory.Functor.ext (fun t ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        change ULift.up ((horn20IsoNerveSpan.hom.app (op ⦋0⦌)
          ((Λ[2, 0] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ n k).op x)).obj t).down.1 =
          ULift.up (a, b)
        rw [hNat2]
        rfl
      change (τ.app (op ⦋0⦌) (squareIsoNerve.inv.app (op ⦋0⦌)
        ((horn20IsoNerveSpan.hom ≫ nerveMap _).app (op ⦋0⦌)
          ((Λ[2, 0] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ n k).op x)))).obj 0 = _
      rw [hPt, hSqInv a b]
      rfl
    exact (hEval σ').trans (by rw [twoSquare_corner]; simp only [f, hNe, ↓reduceIte]; exact (hEval σ).symm)
  · change IsPushoutSquare σ'
    rw [HigherToposTheory.isPushoutSquare_nerve_iff]
    rw [twoSquare_corner, twoSquare_corner, twoSquare_corner]
    change IsLUB ({v 1 0, v 0 1} : Set (Fin 2)) (max (v 1 0) (v 0 1))
    exact isLUB_pair

/-- A square in `Fun(Δ¹, nerve (Fin 2))` is a pushout square iff both its source and target
endpoint squares in `nerve (Fin 2)` are pushout squares. -/
private theorem isPushoutSquare_arrow_two_iff
    (s : ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⟶ (ihom (Δ[1] : SSet.{0})).obj Two) :
    IsPushoutSquare s ↔
      IsPushoutSquare (s ≫ arrowEndpoint Two 0) ∧ IsPushoutSquare (s ≫ arrowEndpoint Two 1) := by
  have hiff := isColimitDiagram_functorSimplicialSet_iff (K := (Λ[2, 0] : SSet.{0}))
    (S := (Δ[1] : SSet.{0})) (D := Two) (horn20RightConeIsoSquare.hom ≫ s) (fun t ↦ by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      have hev : evalAtVertex (stdSimplex.obj₀Equiv.symm i) Two = arrowEndpoint Two i := rfl
      rw [hev, Category.assoc]
      exact exists_pushout_same_span_two (s ≫ arrowEndpoint Two i))
  have hev (i : Fin 2) : evalAtVertex (stdSimplex.obj₀Equiv.symm i) Two = arrowEndpoint Two i := rfl
  constructor
  · intro hs
    have hAll := hiff.1 hs
    exact ⟨by simpa only [IsPushoutSquare, Category.assoc, hev] using hAll (stdSimplex.obj₀Equiv.symm 0),
      by simpa only [IsPushoutSquare, Category.assoc, hev] using hAll (stdSimplex.obj₀Equiv.symm 1)⟩
  · rintro ⟨h0, h1⟩
    refine hiff.2 fun t ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · change IsColimitDiagram ((horn20RightConeIsoSquare.hom ≫ s) ≫ arrowEndpoint Two 0)
      simpa only [IsPushoutSquare, Category.assoc] using h0
    · change IsColimitDiagram ((horn20RightConeIsoSquare.hom ≫ s) ≫ arrowEndpoint Two 1)
      simpa only [IsPushoutSquare, Category.assoc] using h1

/-- **Boundary positive witness:** At truncation degree `k = -2`, pushout descent holds in
`nerve (Fin 2)` even though coproducts are NOT disjoint! -/
example : HasTruncatedPushoutDescent (-2) Two := by
  intro s hs _ _ h00 h10 h01
  have h10' := eq_of_isTruncatedMorphism_neg_two_two _ h10
  have h01' := eq_of_isTruncatedMorphism_neg_two_two _ h01
  obtain ⟨hP0, hP1⟩ := (isPushoutSquare_arrow_two_iff s).1 hs
  rw [HigherToposTheory.isPushoutSquare_nerve_iff] at hP0 hP1
  -- In `Fin 2`, source and target agree at `(1, 0)` and `(0, 1)`, hence their LUBs at `(1, 1)` agree!
  have hEq10 : HigherToposTheory.squareCorner (s ≫ arrowEndpoint Two 0) 1 0 =
      HigherToposTheory.squareCorner (s ≫ arrowEndpoint Two 1) 1 0 :=
    congrArg (fun f : Two _⦋0⦌ ↦ f.obj 0) h10'
  have hEq01 : HigherToposTheory.squareCorner (s ≫ arrowEndpoint Two 0) 0 1 =
      HigherToposTheory.squareCorner (s ≫ arrowEndpoint Two 1) 0 1 :=
    congrArg (fun f : Two _⦋0⦌ ↦ f.obj 0) h01'
  constructor
  · rw [isCartesianEdge_two_iff]
    have hc10 : HigherToposTheory.squareCorner (uncurry (TruncatedMorphismDescent.squareRight ≫ s)) 1 0 =
        HigherToposTheory.squareCorner (s ≫ arrowEndpoint Two 1) 1 0 := rfl
    have hc01 : HigherToposTheory.squareCorner (uncurry (TruncatedMorphismDescent.squareRight ≫ s)) 0 1 =
        HigherToposTheory.squareCorner (s ≫ arrowEndpoint Two 0) 1 1 := rfl
    have hc00 : HigherToposTheory.squareCorner (uncurry (TruncatedMorphismDescent.squareRight ≫ s)) 0 0 =
        HigherToposTheory.squareCorner (s ≫ arrowEndpoint Two 0) 1 0 := rfl
    rw [hc10, hc01, hc00, ← hEq10]
    have hLe : HigherToposTheory.squareCorner (s ≫ arrowEndpoint Two 0) 1 0 ≤
        HigherToposTheory.squareCorner (s ≫ arrowEndpoint Two 0) 1 1 :=
      hP0.1 (Set.mem_insert _ _)
    exact ⟨fun x hx ↦ by rcases hx with rfl | rfl; exact le_rfl; exact hLe,
      fun y hy ↦ hy (Set.mem_insert _ _)⟩
  · rw [isCartesianEdge_two_iff]
    have hc10 : HigherToposTheory.squareCorner (uncurry (TruncatedMorphismDescent.squareBottom ≫ s)) 1 0 =
        HigherToposTheory.squareCorner (s ≫ arrowEndpoint Two 1) 0 1 := rfl
    have hc01 : HigherToposTheory.squareCorner (uncurry (TruncatedMorphismDescent.squareBottom ≫ s)) 0 1 =
        HigherToposTheory.squareCorner (s ≫ arrowEndpoint Two 0) 1 1 := rfl
    have hc00 : HigherToposTheory.squareCorner (uncurry (TruncatedMorphismDescent.squareBottom ≫ s)) 0 0 =
        HigherToposTheory.squareCorner (s ≫ arrowEndpoint Two 0) 0 1 := rfl
    rw [hc10, hc01, hc00, ← hEq01]
    have hLe : HigherToposTheory.squareCorner (s ≫ arrowEndpoint Two 0) 0 1 ≤
        HigherToposTheory.squareCorner (s ≫ arrowEndpoint Two 0) 1 1 :=
      hP0.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact ⟨fun x hx ↦ by rcases hx with rfl | rfl; exact le_rfl; exact hLe,
      fun y hy ↦ hy (Set.mem_insert _ _)⟩

/-- **Negative witness at `k = -1`:** Pushout descent FAILS at degree `k = -1` in `nerve (Fin 2)`! -/
example : ¬ HasTruncatedPushoutDescent (-1) Two := by
  intro hPD
  -- Define `s : Δ[1] ⊗ Δ[1] ⟶ Ar (nerve (Fin 2))` via the monotone cube `c (t, i, j) : Fin 2`:
  --   `t = 0` (source): `(0,0)↦0, (1,0)↦0, (0,1)↦1, (1,1)↦1`
  --   `t = 1` (target): `(0,0)↦0, (1,0)↦1, (0,1)↦1, (1,1)↦1`
  let c : Fin 2 → Fin 2 → Fin 2 → Fin 2 := fun t i j ↦
    if j = 1 then 1 else if t = 1 ∧ i = 1 then 1 else 0
  have hc : ∀ t₁ t₂ i₁ i₂ j₁ j₂, t₁ ≤ t₂ → i₁ ≤ i₂ → j₁ ≤ j₂ → c t₁ i₁ j₁ ≤ c t₂ i₂ j₂ := by
    intro t₁ t₂ i₁ i₂ j₁ j₂ ht hi hj
    fin_cases t₁ <;> fin_cases t₂ <;> fin_cases i₁ <;> fin_cases i₂ <;>
      fin_cases j₁ <;> fin_cases j₂ <;>
      (try exact absurd ht (by decide)) <;>
      (try exact absurd hi (by decide)) <;>
      (try exact absurd hj (by decide)) <;> decide
  let cube : ((Δ[1] : SSet.{0}) ⊗ ((Δ[1] : SSet.{0}) ⊗ Δ[1])) ⟶ Two :=
    { app := fun d ↦ TypeCat.ofHom fun p ↦
        { obj := fun k ↦ c ((stdSimplex.objEquiv p.1).toOrderHom k)
            ((stdSimplex.objEquiv p.2.1).toOrderHom k) ((stdSimplex.objEquiv p.2.2).toOrderHom k)
          map := fun h ↦ homOfLE (hc _ _ _ _ _ _
            ((stdSimplex.objEquiv p.1).toOrderHom.monotone (leOfHom h))
            ((stdSimplex.objEquiv p.2.1).toOrderHom.monotone (leOfHom h))
            ((stdSimplex.objEquiv p.2.2).toOrderHom.monotone (leOfHom h))) }
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro p
        refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) }
  let s : ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⟶ (ihom (Δ[1] : SSet.{0})).obj Two := curry cube
  have hT : IsCartesianEdge (arrowEndpoint Two 1) (TruncatedMorphismDescent.squareTop ≫ s) := by
    rw [isCartesianEdge_two_iff]
    change IsGLB ({(0 : Fin 2), 0} : Set (Fin 2)) 0
    exact ⟨fun x hx ↦ by rcases hx with rfl | rfl <;> exact le_rfl,
      fun y hy ↦ hy (Set.mem_insert _ _)⟩
  have hL : IsCartesianEdge (arrowEndpoint Two 1) (TruncatedMorphismDescent.squareLeft ≫ s) := by
    rw [isCartesianEdge_two_iff]
    change IsGLB ({(0 : Fin 2), 1} : Set (Fin 2)) 0
    exact ⟨fun x hx ↦ by rcases hx with rfl | rfl <;> decide,
      fun y hy ↦ hy (Set.mem_insert _ _)⟩
  have hPush : IsPushoutSquare s := by
    rw [isPushoutSquare_arrow_two_iff]
    constructor
    · rw [HigherToposTheory.isPushoutSquare_nerve_iff]
      change IsLUB ({(0 : Fin 2), 1} : Set (Fin 2)) 1
      exact ⟨fun x hx ↦ by rcases hx with rfl | rfl <;> decide,
        fun y hy ↦ hy (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    · rw [HigherToposTheory.isPushoutSquare_nerve_iff]
      change IsLUB ({(1 : Fin 2), 1} : Set (Fin 2)) 1
      exact ⟨fun x hx ↦ by rcases hx with rfl | rfl <;> exact le_rfl,
        fun y hy ↦ hy (Set.mem_insert _ _)⟩
  have hR := (hPD s hPush hT hL (isTruncatedMorphism_neg_one_two _)
    (isTruncatedMorphism_neg_one_two _) (isTruncatedMorphism_neg_one_two _)).1
  rw [isCartesianEdge_two_iff] at hR
  have hLe : (1 : Fin 2) ≤ 0 := hR.2 (fun x hx ↦ by
    change x ∈ ({(1 : Fin 2), 1} : Set (Fin 2)) at hx
    rcases hx with rfl | rfl <;> exact le_rfl)
  exact absurd hLe (by decide)

end

end HigherToposTheory.Examples.TruncatedMorphismDescent
