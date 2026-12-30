module

public import HigherToposTheory.Chapter5.PostnikovTowers
public import HigherToposTheory.Chapter6.LTopPullbackTopoi
public import HigherToposTheory.Chapter6.LTopRTopDuality
public import HigherToposTheory.Chapter7.ClosedSubspaceGermsCorollary
public import HigherToposTheory.Chapter7.ExhaustionSheafColimit
public import HigherToposTheory.Chapter7.HypercompleteSheaves
public import HigherToposTheory.Chapter7.SequentialDirectLimitParacompact

import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.NatSpineCofinality
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.SequentialDiagramComparison
import HigherToposTheory.Chapter5.StrictKanRectification
import HigherToposTheory.Chapter5.TruncationLeftExactComparison
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter6.GeometricMorphismTruncation
import HigherToposTheory.Chapter6.HypercompleteMorphisms
import HigherToposTheory.Chapter6.HypercompletionLocalization
import HigherToposTheory.Chapter6.LeftExactLocalizations.BookCospanCoordinates
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.GermEffectiveEpimorphisms
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import HigherToposTheory.Chapter7.OpenRestriction
import HigherToposTheory.Chapter7.SheafBasisEquivalences
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.SpacesConnectivity
import HigherToposTheory.Chapter7.StalkwiseEquivalences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma
import all HigherToposTheory.Chapter2.JoyalModelCategory
import all HigherToposTheory.Chapter4.StrictKanHomotopyLimits
import all HigherToposTheory.Chapter4.StrictKanLimitCones
import all HigherToposTheory.Chapter7.ClosedSubspaceGermsCorollary

/-!
# Closed-tower counit descent and locally-finite-dimensional hypercompleteness

Internal foundation module for `HigherToposTheory.Chapter7.ClosedExhaustionSheafDescent`.
Contains:
- Topological `Fσ` extension and shrinking for weak closed exhaustions (Section 1),
- `π₀` surjectivity for inverse towers of spaces (Section 2),
- Closed-subspace counit equivalence and closed-tower counit germ-equivalence engine (Section 3),
- Nonuniform locally-finite-dimensional hypercompleteness (Section 5a, following `@Yonoha` on
  [Hub `#3583#issuecomment-8031669527`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3583#issuecomment-8031669527)).
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed MorphismProperty Opposite Set SSet
  TopologicalSpace Topology
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeNerve
open HigherToposTheory.OpenCoverSheafTower HigherToposTheory.ExhaustionSheafColimit
open HigherToposTheory.ProperGeometricMorphisms
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.ClosedExhaustionSheafDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Topological `Fσ` extension and shrinking for weak closed exhaustions -/

section TopologicalFsigma

/-- Restricting a sequential direct limit `A : ℕ → Set X` to any open subset `W ⊆ X` yields a
sequential direct limit of `W`. -/
theorem isSequentialDirectLimit_restrict_open {X : Type u} [TopologicalSpace X]
    {A : ℕ → Set X} (hSeq : IsSequentialDirectLimit A) {W : Set X} (hW : IsOpen W) :
    IsSequentialDirectLimit (fun n : ℕ ↦ (Subtype.val : W → X) ⁻¹' A n) where
  mono _ _ hmn := Set.preimage_mono (hSeq.mono hmn)
  iUnion_eq := by
    ext ⟨x, hxW⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ n, A n := by rw [hSeq.iUnion_eq]; trivial
    exact Set.mem_iUnion.mp hx
  isOpen_iff U := by
    refine ⟨fun hU n ↦ hU.preimage continuous_subtype_val, fun hOpen ↦ ?_⟩
    let U' : Set X := Subtype.val '' U
    have hPreEq : (Subtype.val : W → X) ⁻¹' U' = U :=
      Set.preimage_image_eq U Subtype.val_injective
    have hU'open : IsOpen U' := by
      rw [hSeq.isOpen_iff]
      intro n
      have hStageOpen : IsOpen ((Subtype.val : ((Subtype.val : W → X) ⁻¹' A n) → W) ⁻¹' U) :=
        hOpen n
      rw [isOpen_induced_iff]
      obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.1 hStageOpen
      obtain ⟨T, hTopen, hTeq⟩ := isOpen_induced_iff.1 hVopen
      refine ⟨T ∩ W, hTopen.inter hW, ?_⟩
      ext ⟨x, hxA⟩
      simp only [Set.mem_preimage, Set.mem_inter_iff, U', Set.mem_image]
      constructor
      · rintro ⟨hxT, hxW⟩
        have hxV : (⟨x, hxW⟩ : W) ∈ V := by
          have : (⟨x, hxW⟩ : W) ∈ (Subtype.val : W → X) ⁻¹' T := hxT
          rwa [hTeq] at this
        have hxPre : (⟨⟨x, hxW⟩, hxA⟩ : ((Subtype.val : W → X) ⁻¹' A n)) ∈
            (Subtype.val : _ → W) ⁻¹' V := hxV
        rw [hVeq] at hxPre
        exact ⟨⟨x, hxW⟩, hxPre, rfl⟩
      · rintro ⟨⟨y, hyW⟩, hyU, hyx⟩
        subst hyx
        have hyPre : (⟨⟨y, hyW⟩, hxA⟩ : ((Subtype.val : W → X) ⁻¹' A n)) ∈
            (Subtype.val : _ → W) ⁻¹' U := hyU
        rw [← hVeq] at hyPre
        have hyT : (⟨y, hyW⟩ : W) ∈ (Subtype.val : W → X) ⁻¹' T := by
          rw [hTeq]; exact hyPre
        exact ⟨hyT, hyW⟩
    rw [← hPreEq]
    exact hU'open.preimage continuous_subtype_val

/-- Every closed subset `S` restricts to a closed subset of any subspace `W ⊆ X`. -/
theorem isClosed_restrict_open {X : Type u} [TopologicalSpace X] {S W : Set X} (hS : IsClosed S) :
    IsClosed ((Subtype.val : W → X) ⁻¹' S) :=
  hS.preimage continuous_subtype_val

/-- Extending an open `Fσ` subset `U ∈ paracompactOpenBasis Y` of a closed subset `Y ⊆ X` of a
paracompact Hausdorff space `X` to an open `Fσ` subset `W ∈ paracompactOpenBasis X` with
`W ∩ Y = U` (via Tietze extension). -/
theorem exists_paracompactOpenBasis_preimage_eq {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X]
    {Y : Set X} (hY : IsClosed Y) {U : Set Y} (hU : U ∈ paracompactOpenBasis Y) :
    ∃ W : Set X, W ∈ paracompactOpenBasis X ∧ (Subtype.val : Y → X) ⁻¹' W = U := by
  have : ParacompactSpace Y := hY.isClosedEmbedding_subtypeVal.paracompactSpace
  obtain ⟨φ₀, hφ₀⟩ := mem_paracompactOpenBasis_iff_exists_pos.1 hU
  let φ₀R : C(Y, ℝ) := ⟨fun y ↦ (φ₀ y : ℝ), continuous_subtype_val.comp φ₀.continuous⟩
  obtain ⟨φR, hφR⟩ := φ₀R.exists_restrict_eq hY
  let clamp (t : ℝ) : Set.Icc (0 : ℝ) 1 :=
    ⟨min 1 (max 0 t), ⟨le_min zero_le_one (le_max_left 0 t), min_le_left _ _⟩⟩
  have hClampCont : Continuous clamp :=
    (continuous_const.min (continuous_const.max continuous_id)).subtype_mk _
  let φ : C(X, Set.Icc (0 : ℝ) 1) := ⟨fun x ↦ clamp (φR x), hClampCont.comp φR.continuous⟩
  refine ⟨Set.ofPred fun x : X ↦ 0 < (φ x : ℝ),
    mem_paracompactOpenBasis_iff_exists_pos.2 ⟨φ, rfl⟩, ?_⟩
  ext y
  have hyEq : φR y.1 = (φ₀ y : ℝ) := congrArg (fun f : C(Y, ℝ) ↦ f y) hφR
  have h0 : 0 ≤ (φ₀ y : ℝ) := (φ₀ y).2.1
  have h1 : (φ₀ y : ℝ) ≤ 1 := (φ₀ y).2.2
  have hVal : (φ y.1 : ℝ) = (φ₀ y : ℝ) := by
    change min 1 (max 0 (φR y.1)) = (φ₀ y : ℝ)
    rw [hyEq, max_eq_right h0, min_eq_right h1]
  change 0 < (φ y.1 : ℝ) ↔ y ∈ U
  rw [hVal, hφ₀]
  rfl

/-- Given a paracompact Hausdorff space `X`, a closed subset `Y ⊆ X`, an open `Fσ` subset
`U ∈ paracompactOpenBasis Y` witnessed by `f : C(Y, [0, 1])`, an extension `f' : C(X, [0, 1])` with
positive locus `V = {x : X | 0 < f' x}`, and an open subset `O ⊆ V` containing `U`, there exists an
open `Fσ` subset `U' ∈ paracompactOpenBasis X` contained in `O` such that
`(Subtype.val : Y → X) ⁻¹' U' = U`. -/
theorem exists_paracompactOpenBasis_shrink_step {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X]
    {Y : Set X} (hY : IsClosed Y) {U : Set Y}
    (f : C(Y, Set.Icc (0 : ℝ) 1)) (hf : U = Set.ofPred fun y : Y ↦ 0 < (f y : ℝ))
    (f' : C(X, Set.Icc (0 : ℝ) 1)) (hf' : ∀ y : Y, f' y.1 = f y)
    {O : Set (Set.ofPred fun x : X ↦ 0 < (f' x : ℝ))} (hO : IsOpen O)
    (hUO : ∀ y : Y, (hy : y ∈ U) →
      (⟨y.1, show 0 < (f' y.1 : ℝ) by rw [hf' y]; rw [hf] at hy; exact hy⟩ :
        (Set.ofPred fun x : X ↦ 0 < (f' x : ℝ))) ∈ O) :
    ∃ U' : Set X,
      U' ∈ paracompactOpenBasis X ∧
      (∀ x ∈ U', ∃ hxV : 0 < (f' x : ℝ),
        (⟨x, hxV⟩ : (Set.ofPred fun z : X ↦ 0 < (f' z : ℝ))) ∈ O) ∧
      (Subtype.val : Y → X) ⁻¹' U' = U := by
  classical
  let Vset : Set X := Set.ofPred fun x : X ↦ 0 < (f' x : ℝ)
  have hVmem : Vset ∈ paracompactOpenBasis X :=
    mem_paracompactOpenBasis_iff_exists_pos.2 ⟨f', rfl⟩
  have : ParacompactSpace Vset := paracompactSpace_of_mem_paracompactOpenBasis hVmem
  let K : Set Vset := (Subtype.val : Vset → X) ⁻¹' Y
  have hKclosed : IsClosed K := hY.preimage continuous_subtype_val
  have hKsub : K ⊆ O := by
    rintro ⟨x, hxV⟩ hxY
    have hyU : (⟨x, hxY⟩ : Y) ∈ U := by
      rw [hf]; change 0 < (f ⟨x, hxY⟩ : ℝ); rw [← hf' ⟨x, hxY⟩]; exact hxV
    exact hUO ⟨x, hxY⟩ hyU
  obtain ⟨g, hg0, hg1, hgRange⟩ :=
    exists_continuous_zero_one_of_isClosed hO.isClosed_compl hKclosed
      (Set.disjoint_compl_left_iff_subset.2 hKsub)
  let hFun (x : X) : ℝ := if hx : 0 < (f' x : ℝ) then (f' x : ℝ) * g ⟨x, hx⟩ else 0
  have hhRange (x : X) : hFun x ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [hFun]
    split_ifs with hx
    · refine ⟨mul_nonneg (le_of_lt hx) (hgRange _).1, ?_⟩
      calc
        (f' x : ℝ) * g ⟨x, hx⟩ ≤ (f' x : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (hgRange _).2 (le_of_lt hx)
        _ = (f' x : ℝ) := mul_one _
        _ ≤ 1 := (f' x).2.2
    · exact ⟨le_rfl, zero_le_one⟩
  have hf'Cont : Continuous (fun x : X ↦ (f' x : ℝ)) := continuous_subtype_val.comp f'.continuous
  have hhCont : Continuous hFun := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : 0 < (f' x : ℝ)
    · have hVopen : IsOpen Vset := isOpen_lt continuous_const hf'Cont
      have hOn : ContinuousOn hFun Vset := by
        have hG : Continuous (fun z : Vset ↦ (f' z.1 : ℝ) * g z) :=
          (hf'Cont.comp continuous_subtype_val).mul g.continuous
        rw [continuousOn_iff_continuous_domRestrict]
        convert hG using 1
        ext ⟨z, hz⟩
        have hzp : 0 < (f' z : ℝ) := hz
        simp only [Set.domRestrict_apply, hFun, hzp, ↓reduceDIte]
      exact hOn.continuousAt (hVopen.mem_nhds hx)
    · have hfx0 : (f' x : ℝ) = 0 := le_antisymm (not_lt.1 hx) (f' x).2.1
      have hhx0 : hFun x = 0 := by simp only [hFun, hx, ↓reduceDIte]
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hNhds : (Set.ofPred fun z : X ↦ (f' z : ℝ) < ε) ∈ 𝓝 x :=
        (isOpen_lt hf'Cont continuous_const).mem_nhds (by change (f' x : ℝ) < ε; rw [hfx0]; exact hε)
      filter_upwards [hNhds] with z hz
      rw [hhx0, Real.dist_eq, sub_zero, abs_of_nonneg (hhRange z).1]
      dsimp only [hFun]
      split_ifs with hzv
      · calc
          (f' z : ℝ) * g ⟨z, hzv⟩ ≤ (f' z : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (hgRange _).2 (le_of_lt hzv)
          _ = (f' z : ℝ) := mul_one _
          _ < ε := hz
      · exact hε
  let hMap : C(X, Set.Icc (0 : ℝ) 1) := ⟨fun x ↦ ⟨hFun x, hhRange x⟩, hhCont.subtype_mk hhRange⟩
  refine ⟨Set.ofPred fun x : X ↦ 0 < (hMap x : ℝ),
    mem_paracompactOpenBasis_iff_exists_pos.2 ⟨hMap, rfl⟩, ?_, ?_⟩
  · intro x hx
    change 0 < hFun x at hx
    by_cases hxV : 0 < (f' x : ℝ)
    · refine ⟨hxV, ?_⟩
      by_contra hxO
      have hgZero : g ⟨x, hxV⟩ = 0 := hg0 hxO
      simp only [hFun, hxV, ↓reduceDIte, hgZero, mul_zero, lt_self_iff_false] at hx
    · simp only [hFun, hxV, ↓reduceDIte, lt_self_iff_false] at hx
  · ext y
    change 0 < hFun y.1 ↔ y ∈ U
    rw [hf]
    change 0 < hFun y.1 ↔ 0 < (f y : ℝ)
    by_cases hy : 0 < (f' y.1 : ℝ)
    · have hgOne : g ⟨y.1, hy⟩ = 1 := hg1 y.2
      have hEval : hFun y.1 = (f y : ℝ) := by
        dsimp only [hFun]
        rw [dite_eq_left hy, hgOne, mul_one, hf' y]
      rw [hEval]
    · have hEval : hFun y.1 = 0 := by simp only [hFun, hy, ↓reduceDIte]
      rw [hEval]
      simp only [lt_self_iff_false, false_iff]
      rw [← hf' y]; exact hy

/-- Given a sequential direct limit `A : ℕ → Set X`, a starting stage `n : ℕ`, and compatible open
subsets `U k : Set (A (n + k))` with `U 0 = Set.univ` and
`(Set.inclusion _) ⁻¹' U (k + 1) = U k`, their union `W = ⋃ k, Subtype.val '' U k` is open in `X`,
contains `A n`, and satisfies `(Subtype.val : A (n + k) → X) ⁻¹' W = U k` for every `k : ℕ`. -/
theorem isOpen_iUnion_compatible_stageOpens {X : Type u} [TopologicalSpace X]
    {A : ℕ → Set X} (hSeq : IsSequentialDirectLimit A) (n : ℕ)
    (U : ∀ k : ℕ, Set (A (n + k))) (hUopen : ∀ k, IsOpen (U k))
    (hU0 : U 0 = Set.univ)
    (hUcompat : ∀ k, (Set.inclusion (hSeq.mono (Nat.le_succ (n + k)))) ⁻¹' U (k + 1) = U k) :
    let W : Set X := ⋃ k : ℕ, (Subtype.val : A (n + k) → X) '' U k
    IsOpen W ∧ A n ⊆ W ∧ ∀ k : ℕ, (Subtype.val : A (n + k) → X) ⁻¹' W = U k := by
  intro W
  have hCompatLE : ∀ {k j : ℕ} (hkj : k ≤ j),
      (Set.inclusion (hSeq.mono (Nat.add_le_add_left hkj n))) ⁻¹' U j = U k := by
    intro k j hkj
    induction hkj with
    | refl => ext y; rfl
    | @step m hkm ih =>
      rw [← ih, ← hUcompat m]
      ext y; rfl
  have hPreEq (k : ℕ) : (Subtype.val : A (n + k) → X) ⁻¹' W = U k := by
    ext ⟨x, hxk⟩
    simp only [Set.mem_preimage, W, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨j, ⟨y, hyU, hyx⟩⟩
      rcases le_total k j with hkj | hjk
      · have hMem : (⟨x, hxk⟩ : A (n + k)) ∈
            (Set.inclusion (hSeq.mono (Nat.add_le_add_left hkj n))) ⁻¹' U j := by
          change (⟨x, _⟩ : A (n + j)) ∈ U j
          have hyEq : (⟨x, hSeq.mono (Nat.add_le_add_left hkj n) hxk⟩ : A (n + j)) = y :=
            Subtype.ext hyx.symm
          rwa [hyEq]
        rwa [hCompatLE hkj] at hMem
      · have hMem : y ∈ (Set.inclusion (hSeq.mono (Nat.add_le_add_left hjk n))) ⁻¹' U k := by
          rw [hCompatLE hjk]; exact hyU
        change (⟨y.1, _⟩ : A (n + k)) ∈ U k at hMem
        have hyEq : (⟨y.1, hSeq.mono (Nat.add_le_add_left hjk n) y.2⟩ : A (n + k)) = ⟨x, hxk⟩ :=
          Subtype.ext hyx
        rwa [← hyEq]
    · intro hxU
      exact ⟨k, ⟨⟨x, hxk⟩, hxU, rfl⟩⟩
  have hAnSub : A n ⊆ W := by
    intro x hxn
    have hxU0 : (⟨x, hxn⟩ : A (n + 0)) ∈ U 0 := by rw [hU0]; trivial
    exact Set.mem_iUnion.2 ⟨0, ⟨⟨x, hxn⟩, hxU0, rfl⟩⟩
  have hWopen : IsOpen W := by
    rw [hSeq.isOpen_iff]
    intro m
    rcases le_total n m with hnm | hmn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      rw [hPreEq k]
      exact hUopen k
    · have hUniv : (Subtype.val : A m → X) ⁻¹' W = Set.univ := by
        ext ⟨x, hxm⟩
        simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        exact hAnSub (hSeq.mono hmn hxm)
      rw [hUniv]
      exact isOpen_univ
  exact ⟨hWopen, hAnSub, hPreEq⟩

end TopologicalFsigma

/-! ### Section 2: Path-component lifting for Kan-fibration and `spaces` tower limits -/

section TowerPiZeroSurjectivity

/-- In a Kan complex, two vertices have the same `π₀`-class iff there exists an edge between them. -/
private theorem exists_edge_of_π₀_eq {K : SSet.{u}} [K.KanComplex] {x y : K _⦋0⦌}
    (h : π₀.mk x = π₀.mk y) : Nonempty (K.Edge x y) := by
  have := homotopyCategory_isGroupoid_of_kanComplex (X := K)
  rw [π₀.mk_eq_mk_iff] at h
  have hIso : Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
    induction h with
    | rel a b hab =>
      obtain ⟨e⟩ := hab
      exact ⟨asIso (homMk e)⟩
    | refl => exact ⟨Iso.refl _⟩
    | symm _ _ _ ih => exact ih.map Iso.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.elim fun a ↦ ih₂.map fun b ↦ a ≪≫ b
  obtain ⟨eIso⟩ := hIso
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom eIso.hom
  exact ⟨e⟩

/-- The `1`-simplex face `δ₁ : Δ[0] ⟶ Δ[1]` is a Kan trivial cofibration, so every Kan fibration
lifts edges with a prescribed source vertex. -/
private theorem exists_edge_lift_of_fibration {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    (x₀ : E _⦋0⦌) {y₁ : B _⦋0⦌} (e : B.Edge (p.app (op ⦋0⦌) x₀) y₁) :
    ∃ (x₁ : E _⦋0⦌) (e' : E.Edge x₀ x₁),
      p.app (op ⦋0⦌) x₁ = y₁ ∧ (e'.map p).edge = e.edge := by
  have hHorn : HasLiftingProperty (Λ[1, 0].ι : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1]) p :=
    (SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance _
      (by
        simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff]
        exact ⟨0, MorphismProperty.ofHoms.mk (0 : Fin 2)⟩)
  let ι₀ : (Δ[0] : SSet.{u}) ⟶ Λ[1, 0] := horn.ι (n := 0) (i := 0) (1 : Fin 2) (by decide)
  have hIso : IsIso ι₀ := by
    rw [NatTrans.isIso_iff_isIso_app]
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with | _ d
    rw [isIso_iff_bijective]
    refine ⟨fun a b _ ↦ SSet.stdSimplex.ext _ _ fun i ↦ (Fin.eq_zero (a i)).trans (Fin.eq_zero (b i)).symm,
      fun ⟨s, hs⟩ ↦ ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0), Subtype.ext ?_⟩⟩
    apply SSet.stdSimplex.ext
    intro i
    change (1 : Fin 2).succAbove 0 = s i
    have hVal : (1 : Fin 2).succAbove 0 = 0 := rfl
    rw [hVal]
    by_contra hne
    have hs1 : s i = 1 := by
      rcases Fin.eq_zero_or_eq_succ (s i) with h0 | ⟨j, hj⟩
      · exact (hne h0.symm).elim
      · rw [Fin.eq_zero j] at hj; exact hj
    have hNotAll : insert (0 : Fin 2) (Set.range (SSet.stdSimplex.asOrderHom s)) ≠ Set.univ := by
      simpa [SSet.horn, Subcomplex.ofSimplex] using hs
    apply hNotAll
    ext k
    simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_univ, iff_true]
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr ⟨i, hs1⟩
  let top : (Λ[1, 0] : SSet.{u}) ⟶ E := inv ι₀ ≫ SSet.yonedaEquiv.symm x₀
  have hSq : CommSq top (Λ[1, 0].ι : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1]) p (SSet.yonedaEquiv.symm e.edge) := by
    refine ⟨?_⟩
    apply (cancel_epi ι₀).1
    rw [← Category.assoc, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp,
      ← Category.assoc, horn.ι_ι, SSet.yonedaEquiv_symm_comp]
    exact e.δ_one_yonedaEquiv_symm.symm
  obtain ⟨hl⟩ := (hHorn.sq_hasLift hSq).exists_lift
  let e' : E.Edge x₀ ((E.δ 0) (SSet.yonedaEquiv hl.l)) :=
    Edge.mk (SSet.yonedaEquiv hl.l)
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
          ← horn.ι_ι (n := 0) (i := 0) (1 : Fin 2) (by decide), Category.assoc, hl.fac_left,
          IsIso.hom_inv_id_assoc])
      rfl
  have hMapEdge : (e'.map p).edge = e.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv hl.l) ≫ p = SSet.yonedaEquiv.symm e.edge
    rw [Equiv.symm_apply_apply, hl.fac_right]
  have hTgt : p.app (op ⦋0⦌) ((E.δ 0) (SSet.yonedaEquiv hl.l)) = y₁ := by
    have hNat := ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ (0 : Fin 2)).op) e'.edge
    change p.app (op ⦋0⦌) ((E.δ 0) (SSet.yonedaEquiv hl.l)) = (B.δ 0) ((e'.map p).edge) at hNat
    exact hNat.trans ((congrArg (B.δ 0) hMapEdge).trans e.tgt_eq)
  exact ⟨(E.δ 0) (SSet.yonedaEquiv hl.l), e', hTgt, hMapEdge⟩

/-- For any Kan-fibration tower `F : NatTower.{u} ⥤ SSet.{u}` with Kan `0`-th stage and strict
limit cone `c`, every compatible sequence of path components `γ : ∀ m, π₀ (F (towerStage m))` lifts
to a vertex `v : c.pt _⦋0⦌` with `π₀.mk ((c.π.app (towerStage m)).app _ v) = γ m` for all `m`. -/
theorem exists_vertex_limit_of_compatible_π₀ (F : NatTower.{u} ⥤ SSet.{u})
    (h₀ : (F.obj (towerStage 0)).KanComplex)
    (hFib : ∀ n : ℕ, Fibration (F.map (natTowerStep n)))
    {c : Cone F} (hc : IsLimit c)
    (γ : ∀ m : ℕ, π₀ (F.obj (towerStage m)))
    (hγ : ∀ m : ℕ, mapπ₀ (F.map (natTowerStep m)) (γ (m + 1)) = γ m) :
    ∃ v : c.pt _⦋0⦌, ∀ m : ℕ, π₀.mk ((c.π.app (towerStage m)).app (op ⦋0⦌) v) = γ m := by
  have hKan : ∀ m : ℕ, (F.obj (towerStage m)).KanComplex := fun m ↦ by
    induction m with
    | zero => exact h₀
    | succ m ih =>
      let : (F.obj (towerStage m)).KanComplex := ih
      let : Fibration (F.map (natTowerStep m)) := hFib m
      exact isFibrant_of_fibration (F.map (natTowerStep m))
  choose x hx using fun m ↦ π₀.mk_surjective (γ m)
  have hStep : ∀ (m : ℕ) (y : (F.obj (towerStage m)) _⦋0⦌),
      π₀.mk y = γ m →
      ∃ y' : (F.obj (towerStage (m + 1))) _⦋0⦌,
        (F.map (natTowerStep m)).app (op ⦋0⦌) y' = y ∧ π₀.mk y' = γ (m + 1) := by
    intro m y hy
    let : (F.obj (towerStage m)).KanComplex := hKan m
    let : (F.obj (towerStage (m + 1))).KanComplex := hKan (m + 1)
    let : Fibration (F.map (natTowerStep m)) := hFib m
    have hEq : π₀.mk ((F.map (natTowerStep m)).app (op ⦋0⦌) (x (m + 1))) = π₀.mk y := by
      rw [hy, ← hγ m, ← hx (m + 1), mapπ₀_mk]
    obtain ⟨e⟩ := exists_edge_of_π₀_eq hEq
    obtain ⟨y', e', hy', -⟩ := exists_edge_lift_of_fibration (F.map (natTowerStep m)) (x (m + 1)) e
    refine ⟨y', hy', ?_⟩
    rw [← hx (m + 1)]
    exact ((π₀.mk_eq_mk_iff _ _).2 (Relation.EqvGen.rel _ _ ⟨e'⟩)).symm
  let P (m : ℕ) := { y : (F.obj (towerStage m)) _⦋0⦌ // π₀.mk y = γ m }
  let seq : ∀ m : ℕ, P m :=
    Nat.rec ⟨x 0, hx 0⟩ fun m prev ↦
      let h := hStep m prev.1 prev.2
      ⟨h.choose, h.choose_spec.2⟩
  have hSeqStep (m : ℕ) :
      (F.map (natTowerStep m)).app (op ⦋0⦌) (seq (m + 1)).1 = (seq m).1 :=
    (hStep m (seq m).1 (seq m).2).choose_spec.1
  let conePt : Cone F :=
    { pt := Δ[0]
      π :=
        { app j := SSet.yonedaEquiv.symm (seq j.unop.down).1
          naturality i j f := by
            obtain ⟨⟨a⟩⟩ := i
            obtain ⟨⟨b⟩⟩ := j
            have hle : b ≤ a := ULift.up_le.1 (leOfHom f.unop)
            change 𝟙 Δ[0] ≫ SSet.yonedaEquiv.symm (seq b).1 =
              SSet.yonedaEquiv.symm (seq a).1 ≫ F.map f
            rw [Category.id_comp]
            suffices h : ∀ (g : towerStage.{u} a ⟶ towerStage.{u} b),
                SSet.yonedaEquiv.symm (seq a).1 ≫ F.map g = SSet.yonedaEquiv.symm (seq b).1 from
              (h f).symm
            clear f
            induction hle with
            | refl =>
              intro g
              have hg : g = 𝟙 _ := Subsingleton.elim _ _
              rw [hg, F.map_id, Category.comp_id]
            | @step k hbk ih =>
              intro g
              let gPrev : towerStage.{u} k ⟶ towerStage.{u} b :=
                (homOfLE (X := ULift.{u} ℕ) (ULift.up_le.2 hbk)).op
              have hg : g = natTowerStep k ≫ gPrev := Subsingleton.elim _ _
              rw [hg, F.map_comp, ← Category.assoc, SSet.yonedaEquiv_symm_comp, hSeqStep k]
              exact ih gPrev } }
  let v : c.pt _⦋0⦌ := SSet.yonedaEquiv (hc.lift conePt)
  refine ⟨v, fun m ↦ ?_⟩
  have hApp : (c.π.app (towerStage m)).app (op ⦋0⦌) v = (seq m).1 := by
    have hFac := hc.fac conePt (towerStage m)
    have hY := congrArg SSet.yonedaEquiv hFac
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hY
    exact hY
  rw [hApp]
  exact (seq m).2

/-- Replace any strict Kan tower `G : NatTower.{u} ⥤ SSet.{u}` by a Kan-fibration tower `G'`
equipped with an objectwise weak homotopy equivalence `w : G ⟶ G'`. -/
private theorem exists_fibrationTower_replacement (G : NatTower.{u} ⥤ SSet.{u})
    (hG : ∀ m : ℕ, (G.obj (towerStage m)).KanComplex) :
    ∃ (G' : NatTower.{u} ⥤ SSet.{u})
      (_ : (G'.obj (towerStage 0)).KanComplex)
      (_ : ∀ m : ℕ, Fibration (G'.map (natTowerStep m)))
      (w : G ⟶ G'),
      ∀ m : ℕ, simplicialGeometricWeakEquivalences (w.app (towerStage m)) := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  -- Recursively construct `(G' m, w m, step' m)`.
  let StepData (m : ℕ) :=
    Σ' (X : SSet.{u}) (_ : X.KanComplex) (w : G.obj (towerStage m) ⟶ X),
      simplicialGeometricWeakEquivalences w
  let build : ∀ m : ℕ, StepData m :=
    Nat.rec ⟨G.obj (towerStage 0), hG 0, 𝟙 _, simplicialGeometricWeakEquivalences.id_mem _⟩
      fun m prev ↦
        let F := factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u})
          (G.map (natTowerStep m) ≫ prev.2.2.1)
        let : prev.1.KanComplex := prev.2.1
        let : Fibration F.p := (fibration_iff F.p).2 F.hp
        let hKanZ : F.Z.KanComplex := isFibrant_of_fibration F.p
        let hWeq : simplicialGeometricWeakEquivalences F.i := F.hi.2
        ⟨F.Z, hKanZ, F.i, hWeq⟩
  let stepMap (m : ℕ) : (build (m + 1)).1 ⟶ (build m).1 :=
    (factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u})
      (G.map (natTowerStep m) ≫ (build m).2.2.1)).p
  have hStepFib (m : ℕ) : Fibration (stepMap m) :=
    (fibration_iff _).2 (factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u})
      (G.map (natTowerStep m) ≫ (build m).2.2.1)).hp
  have hStepFac (m : ℕ) :
      (build (m + 1)).2.2.1 ≫ stepMap m = G.map (natTowerStep m) ≫ (build m).2.2.1 :=
    (factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u})
      (G.map (natTowerStep m) ≫ (build m).2.2.1)).fac
  let mapDiff : ∀ (b d : ℕ), ((build (b + d)).1 ⟶ (build b).1) := fun b d ↦
    Nat.rec (𝟙 (build b).1) (fun d ih ↦ stepMap (b + d) ≫ ih) d
  let mapLE : ∀ {b a : ℕ}, b ≤ a → ((build a).1 ⟶ (build b).1) := fun {b a} hba ↦
    eqToHom (congrArg (fun k ↦ (build k).1) (Nat.add_sub_of_le hba).symm) ≫ mapDiff b (a - b)
  have hMapLE_refl (b : ℕ) : mapLE (le_refl b) = 𝟙 (build b).1 := by
    dsimp only [mapLE]
    have h0 : b - b = 0 := Nat.sub_self b
    have hCast : ∀ (n : ℕ) (hn : n = 0) (heq : b + n = b),
        eqToHom (congrArg (fun k ↦ (build k).1) heq.symm) ≫ mapDiff b n = 𝟙 (build b).1 := by
      rintro _ rfl heq; simp [mapDiff]
    exact hCast (b - b) h0 (Nat.add_sub_of_le (le_refl b))
  have hMapLE_step {b k : ℕ} (hbk : b ≤ k) :
      mapLE (Nat.le_succ_of_le hbk) = stepMap k ≫ mapLE hbk := by
    dsimp only [mapLE]
    have hAux : ∀ {d n1 n2 : ℕ} (hd : b + d = k) (h1 : n1 = d + 1) (h2 : n2 = d)
        (he1 : b + n1 = k + 1) (he2 : b + n2 = k),
        eqToHom (congrArg (fun m ↦ (build m).1) he1.symm) ≫ mapDiff b n1 =
        stepMap k ≫ eqToHom (congrArg (fun m ↦ (build m).1) he2.symm) ≫ mapDiff b n2 := by
      rintro d _ _ rfl rfl rfl he1 he2
      simp [mapDiff]
    exact hAux (Nat.add_sub_of_le hbk) (Nat.succ_sub hbk) rfl
      (Nat.add_sub_of_le (Nat.le_succ_of_le hbk)) (Nat.add_sub_of_le hbk)
  have hMapLE_comp : ∀ {c b a : ℕ} (hcb : c ≤ b) (hba : b ≤ a),
      mapLE hba ≫ mapLE hcb = mapLE (hcb.trans hba) := by
    intro c b a hcb hba
    induction hba with
    | refl => rw [hMapLE_refl, Category.id_comp]
    | @step k hbk ih =>
      rw [hMapLE_step hbk, Category.assoc, ih, ← hMapLE_step (hcb.trans hbk)]
  let G' : NatTower.{u} ⥤ SSet.{u} :=
    { obj j := (build j.unop.down).1
      map {i j} f := mapLE (ULift.up_le.1 (leOfHom f.unop))
      map_id i := hMapLE_refl i.unop.down
      map_comp f g :=
        (hMapLE_comp (ULift.up_le.1 (leOfHom g.unop)) (ULift.up_le.1 (leOfHom f.unop))).symm }
  have hG'Step (m : ℕ) : G'.map (natTowerStep m) = stepMap m := by
    change mapLE (Nat.le_succ m) = stepMap m
    rw [hMapLE_step (le_refl m), hMapLE_refl, Category.comp_id]
  let w : G ⟶ G' :=
    { app j := (build j.unop.down).2.2.1
      naturality i j f := by
        obtain ⟨⟨a⟩⟩ := i
        obtain ⟨⟨b⟩⟩ := j
        have hba : b ≤ a := ULift.up_le.1 (leOfHom f.unop)
        suffices h : ∀ (g : towerStage.{u} a ⟶ towerStage.{u} b),
            G.map g ≫ (build b).2.2.1 = (build a).2.2.1 ≫ G'.map g from h f
        clear f
        induction hba with
        | refl =>
          intro g
          have hg : g = 𝟙 _ := Subsingleton.elim _ _
          rw [hg, G.map_id, G'.map_id, Category.id_comp, Category.comp_id]
        | @step k hbk ih =>
          intro g
          let gPrev : towerStage.{u} k ⟶ towerStage.{u} b :=
            (homOfLE (X := ULift.{u} ℕ) (ULift.up_le.2 hbk)).op
          have hg : g = natTowerStep k ≫ gPrev := Subsingleton.elim _ _
          rw [hg, G.map_comp, G'.map_comp, Category.assoc, ih gPrev, ← Category.assoc,
            hG'Step k, ← Category.assoc, ← hStepFac k, Category.assoc]
          rfl }
  refine ⟨G', (build 0).2.1, fun m ↦ ?_, w, fun m ↦ (build m).2.2.2⟩
  rw [hG'Step m]
  exact hStepFib m

/-- Reindexing isomorphism `SSet.uliftFunctor.obj (nerve NatTower.{u}) ≅ nerve NatTower.{u + 1}`. -/
private def nerveULiftNatTowerIso :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u}) ≅ nerve NatTower.{u + 1} :=
  let upF : NatTower.{u} ⥤ NatTower.{u + 1} :=
    { obj j := towerStage j.unop.down
      map f := (homOfLE (X := ULift.{u + 1} ℕ) (ULift.up_le.2 (ULift.up_le.1 (leOfHom f.unop)))).op }
  let dnF : NatTower.{u + 1} ⥤ NatTower.{u} :=
    { obj j := towerStage j.unop.down
      map f := (homOfLE (X := ULift.{u} ℕ) (ULift.up_le.2 (ULift.up_le.1 (leOfHom f.unop)))).op }
  { hom :=
      { app _ := TypeCat.ofHom fun x ↦ x.down ⋙ upF
        naturality _ _ _ := by
          apply ConcreteCategory.hom_ext; rintro ⟨x⟩
          exact nerve.ext_of_isThin (funext fun _ ↦ rfl) }
    inv :=
      { app _ := TypeCat.ofHom fun y ↦ ULift.up (y ⋙ dnF)
        naturality _ _ _ := by
          apply ConcreteCategory.hom_ext; intro y
          apply congrArg ULift.up
          exact nerve.ext_of_isThin (funext fun _ ↦ rfl) }
    hom_inv_id := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x⟩
      apply congrArg ULift.up
      exact nerve.ext_of_isThin (funext fun _ ↦ rfl)
    inv_hom_id := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y
      exact nerve.ext_of_isThin (funext fun _ ↦ rfl) }

/-- A natural objectwise weak equivalence between strict Kan towers induces homotopic diagrams
in `spaces.{u}`. -/
private theorem areHomotopic_strictKanDiagramNerve_of_weakEquivalence
    {G G' : NatTower.{u} ⥤ SSet.{u}}
    (hG : ∀ j : NatTower.{u}, (G.obj j).KanComplex)
    (hG' : ∀ j : NatTower.{u}, (G'.obj j).KanComplex)
    (w : G ⟶ G')
    (hw : ∀ m : ℕ, simplicialGeometricWeakEquivalences (w.app (towerStage m))) :
    AreHomotopic (strictKanDiagramNerve G hG) (strictKanDiagramNerve G' hG') := by
  -- Build the arrow functor `W : NatTower.{u} × ULift.{u} (Fin 2) ⥤ SSet.{u}` from `w : G ⟶ G'`.
  let W : NatTower.{u} × ULift.{u} (Fin 2) ⥤ SSet.{u} :=
    { obj p :=
        match p.2.down.1 with
        | 0 => G.obj p.1
        | _ => G'.obj p.1
      map {p q} f :=
        match p, q, f with
        | (a, ⟨⟨0, _⟩⟩), (b, ⟨⟨0, _⟩⟩), f => G.map f.1
        | (a, ⟨⟨0, _⟩⟩), (b, ⟨⟨_ + 1, _⟩⟩), f => G.map f.1 ≫ w.app b
        | (_, ⟨⟨_ + 1, _⟩⟩), (_, ⟨⟨0, _⟩⟩), f =>
          absurd (ULift.up_le.1 (leOfHom (X := ULift.{u} (Fin 2)) f.2)) (Nat.not_succ_le_zero _)
        | (a, ⟨⟨_ + 1, _⟩⟩), (b, ⟨⟨_ + 1, _⟩⟩), f => G'.map f.1
      map_id p := by
        rcases p with ⟨a, ⟨⟨i, hi⟩⟩⟩
        match i, hi with
        | 0, _ => exact G.map_id a
        | 1, _ => exact G'.map_id a
      map_comp {p q r} f g := by
        rcases p with ⟨a, ⟨⟨i, hi⟩⟩⟩
        rcases q with ⟨b, ⟨⟨j, hj⟩⟩⟩
        rcases r with ⟨c, ⟨⟨k, hk⟩⟩⟩
        match i, hi, j, hj, k, hk with
        | 0, _, 0, _, 0, _ => exact G.map_comp f.1 g.1
        | 0, _, 0, _, 1, _ => simp [G.map_comp, Category.assoc]
        | 0, _, 1, _, 0, _ =>
          exact absurd (ULift.up_le.1 (leOfHom (X := ULift.{u} (Fin 2)) g.2)) (Nat.not_succ_le_zero _)
        | 1, _, 1, _, 0, _ =>
          exact absurd (ULift.up_le.1 (leOfHom (X := ULift.{u} (Fin 2)) g.2)) (Nat.not_succ_le_zero _)
        | 1, _, 0, _, 0, _ =>
          exact absurd (ULift.up_le.1 (leOfHom (X := ULift.{u} (Fin 2)) f.2)) (Nat.not_succ_le_zero _)
        | 1, _, 0, _, 1, _ =>
          exact absurd (ULift.up_le.1 (leOfHom (X := ULift.{u} (Fin 2)) f.2)) (Nat.not_succ_le_zero _)
        | 0, _, 1, _, 1, _ =>
          change G.map (f.1 ≫ g.1) ≫ w.app c = (G.map f.1 ≫ w.app b) ≫ G'.map g.1
          rw [G.map_comp, Category.assoc, w.naturality, ← Category.assoc]
        | 1, _, 1, _, 1, _ => exact G'.map_comp f.1 g.1 }
  have hW : ∀ p : NatTower.{u} × ULift.{u} (Fin 2), (W.obj p).KanComplex := by
    rintro ⟨a, ⟨⟨i, hi⟩⟩⟩
    match i, hi with
    | 0, _ => exact hG a
    | 1, _ => exact hG' a
  -- Map `(ulift (nerve NatTower)) ⊗ Δ[1]` into `ulift (nerve (NatTower × ULift (Fin 2)))`.
  let toProd : (SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (NatTower.{u} × ULift.{u} (Fin 2))) :=
    { app d := TypeCat.ofHom fun p ↦ ULift.up
        { obj k := (p.1.down.obj k, ULift.up (p.2.down.toOrderHom k))
          map {k₁ k₂} h := (p.1.down.map h,
            homOfLE (ULift.up_le.2 (p.2.down.toOrderHom.monotone (leOfHom h))))
          map_id k := Prod.ext (p.1.down.map_id k) (Subsingleton.elim _ _)
          map_comp h₁ h₂ := Prod.ext (p.1.down.map_comp h₁ h₂) (Subsingleton.elim _ _) }
      naturality d₁ d₂ f := by
        apply ConcreteCategory.hom_ext; intro p
        apply congrArg ULift.up
        exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Prod.ext rfl (Subsingleton.elim _ _)) }
  let cyl : (SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      spaces.{u} :=
    toProd ≫ strictKanDiagramNerve W hW
  have h0 : SSet.ι₀ ≫ cyl = strictKanDiagramNerve G hG := by
    apply SSet.hom_ext
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with | _ d
    apply ConcreteCategory.hom_ext; rintro ⟨x⟩
    change ((strictKanDiagramNerve W hW).app (op ⦋d⦌)) (ULift.up _) =
      ((strictKanDiagramNerve G hG).app (op ⦋d⦌)) (ULift.up x)
    unfold strictKanDiagramNerve
    change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋d⦌) _ =
      (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋d⦌) _
    congr 1
  have h1 : SSet.ι₁ ≫ cyl = strictKanDiagramNerve G' hG' := by
    apply SSet.hom_ext
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with | _ d
    apply ConcreteCategory.hom_ext; rintro ⟨x⟩
    change ((strictKanDiagramNerve W hW).app (op ⦋d⦌)) (ULift.up _) =
      ((strictKanDiagramNerve G' hG').app (op ⦋d⦌)) (ULift.up x)
    unfold strictKanDiagramNerve
    change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋d⦌) _ =
      (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋d⦌) _
    congr 1
  rw [← h0, ← h1, areHomotopic_iff_functionSpaceIsoClass_eq]
  refine functionSpaceIsoClass_eq_of_cylinder cyl fun v ↦ ?_
  obtain ⟨v⟩ := v
  let j : NatTower.{u} := v.obj 0
  have hEdge : cylinderEdge cyl (ULift.up v) =
      (spacesEdgeOfHom (X := ⟨G.obj j, hG j⟩) (Y := ⟨G'.obj j, hG' j⟩)
        (ObjectProperty.homMk (w.app j))).edge := by
    change ((strictKanDiagramNerve W hW).app (op ⦋1⦌)) _ = _
    unfold strictKanDiagramNerve spacesEdgeOfHom
    change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _ =
      (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _
    congr 1
    refine ComposableArrows.ext₁ rfl rfl ?_
    change (ObjectProperty.homMk (G.map (𝟙 j) ≫ w.app j) :
        (⟨G.obj j, hG j⟩ : KanCat.{u}) ⟶ ⟨G'.obj j, hG' j⟩) =
      ObjectProperty.homMk (w.app j)
    apply ObjectProperty.hom_ext
    simp only [G.map_id, Category.id_comp]
  have hIso : IsIso (homMk (spacesEdgeOfHom (X := ⟨G.obj j, hG j⟩) (Y := ⟨G'.obj j, hG' j⟩)
      (ObjectProperty.homMk (w.app j)))) :=
    isIso_homMk_spacesEdgeOfHom_of_weakEquivalence _ (hw j.unop.down)
  exact (isIso_homMk_iff_nonempty_invStruct _).1
    (isIso_homMk_of_edge_eq _ (Edge.mk' (cylinderEdge cyl (ULift.up v))) hEdge.symm hIso)

/-- The `k`-th cone leg of a left cone `c : simplicialLeftCone K ⟶ C` as a `C.Edge`. -/
@[expose] def leftConeLegEdge {K C : SSet.{v}} (c : simplicialLeftCone K ⟶ C) (k : K _⦋0⦌) :
    Edge (c.app (op ⦋0⦌) (simplicialLeftConeVertex K))
      (c.app (op ⦋0⦌) (leftConeBaseVertex k)) :=
  Edge.mk (SSet.yonedaEquiv (leftConeEdge c k))
    (by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
      dsimp only [leftConeEdge]
      rw [← Category.assoc, ← Category.assoc]
      have h1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] := by
        rw [Iso.comp_inv_eq]; exact simplicialJoinStdIso_zero_zero_inl.symm
      rw [h1, joinInl_map, Category.id_comp]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      rfl)
    (by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
      dsimp only [leftConeEdge]
      rw [← Category.assoc, ← Category.assoc]
      have h0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] := by
        rw [Iso.comp_inv_eq]; exact simplicialJoinStdIso_zero_zero_inr.symm
      rw [h0, joinInr_map, Category.assoc]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl)

/-- Restricting a limit cone along a map whose opposite is cofinal preserves and reflects
`IsLimitDiagram`. -/
private theorem isLimitDiagram_restrict_of_cofinal_op {L K C : SSet.{v}} [C.Quasicategory]
    {f : L ⟶ K} (hf : IsCofinal (opFunctor.map f)) (c : simplicialLeftCone K ⟶ C) :
    IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ f) ≫ c) ↔
      IsLimitDiagram c := by
  let : C.op.Quasicategory := quasicategory_op
  rw [isLimitDiagram_iff_isColimitDiagram_opposite, isLimitDiagram_iff_isColimitDiagram_opposite]
  have hOp : oppositeLimitConeDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ f) ≫ c) =
      simplicialJoinBifunctor.map (opFunctor.map f ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
        oppositeLimitConeDiagram c := by
    unfold oppositeLimitConeDiagram simplicialLeftConeOpIso
    simp only [Iso.trans_inv, Category.assoc, Functor.map_comp]
    rw [← Category.assoc _ (simplicialJoinOpIso _ _).inv, ← Category.assoc _ (opFunctor.map _)]
    have hNat : (simplicialJoinOpIso (Δ[0] : SSet.{v}) L).inv ≫
          opFunctor.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ f)) =
        simplicialJoinBifunctor.map (opFunctor.map f ×ₘ opFunctor.map (𝟙 (Δ[0] : SSet.{v}))) ≫
          (simplicialJoinOpIso (Δ[0] : SSet.{v}) K).inv := by
      have hS := simplicialJoinOpIso_naturality (𝟙 (Δ[0] : SSet.{v})) f
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact hS
    change ((simplicialJoinBifunctor.mapIso ((Iso.refl L.op).prod (stdSimplex.opIso ⦋0⦌))).inv ≫
        ((simplicialJoinOpIso (Δ[0] : SSet.{v}) L).inv ≫
          opFunctor.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ f)))) ≫
        opFunctor.map c = _
    rw [hNat]
    simp only [← Category.assoc]
    congr 2
    change simplicialJoinBifunctor.map (𝟙 L.op ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
        simplicialJoinBifunctor.map (opFunctor.map f ×ₘ opFunctor.map (𝟙 (Δ[0] : SSet.{v}))) =
      simplicialJoinBifunctor.map (opFunctor.map f ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
        simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).inv)
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg simplicialJoinBifunctor.map
    apply Prod.ext
    · change 𝟙 L.op ≫ opFunctor.map f = opFunctor.map f ≫ 𝟙 K.op
      rw [Category.id_comp, Category.comp_id]
    · change (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (𝟙 (Δ[0] : SSet.{v})) =
        𝟙 (Δ[0] : SSet.{v}) ≫ (stdSimplex.opIso ⦋0⦌).inv
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  rw [hOp]
  exact (isColimitDiagram_restrict_iff hf (oppositeLimitConeDiagram c)).symm

/-- The `m`-th step edge `stage (m + 1) → stage m` of a tower cone `c`. -/
@[expose] def natTowerStepEdge {C : SSet.{v}}
    (c : simplicialLeftCone (nerve NatTower.{v}) ⟶ C) (m : ℕ) :
    Edge (c.app (op ⦋0⦌) (leftConeBaseVertex (nerveEquiv.symm (towerStage (m + 1)))))
      (c.app (op ⦋0⦌) (leftConeBaseVertex (nerveEquiv.symm (towerStage m)))) :=
  (Edge.mk (x₀ := nerveEquiv.symm (towerStage.{v} (m + 1)))
    (x₁ := nerveEquiv.symm (towerStage.{v} m))
    (ComposableArrows.mk₁ (natTowerStep.{v} m))
    (nerve.ext_of_isThin (funext fun k ↦ by fin_cases k; rfl))
    (nerve.ext_of_isThin (funext fun k ↦ by fin_cases k; rfl))).map
    (simplicialLeftConeDiagram.app (nerve NatTower.{v}) ≫ c)

/-- The `m`-th cone leg of `strictKanConeNerve (limit.cone G')` is the `spaces` edge of
`limit.π G' (towerStage m)`. -/
private theorem strictKanConeNerve_leg_edge {G' : NatTower.{u} ⥤ SSet.{u}}
    (hG' : ∀ j : NatTower.{u}, (G'.obj j).KanComplex)
    (hLimKan : (limit G').KanComplex) (m : ℕ) :
    let tmU : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u})) _⦋0⦌ :=
      ULift.up (nerveEquiv.symm (towerStage.{u} m) : (nerve NatTower.{u}) _⦋0⦌)
    let eLeg := leftConeLegEdge (K := (SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u}))
      (𝟙 _) tmU
    (eLeg.map (strictKanConeNerve (limit.cone G') hG' hLimKan)).edge =
      (spacesEdgeOfHom (X := ⟨limit G', hLimKan⟩)
        (Y := ⟨G'.obj (towerStage m), hG' _⟩)
        (ObjectProperty.homMk (limit.π G' (towerStage m)))).edge := by
  intro tmU eLeg
  let vApex := simplicialLeftConeVertex ((SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u}))
  let vStage := leftConeBaseVertex tmU
  change ((strictKanConeNerve (limit.cone G') hG' hLimKan).app (op ⦋1⦌)) eLeg.edge = _
  have hApexMap : ∀ (φ : simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u})) ⟶
        (SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryLeftCone NatTower.{u}))),
      φ.app (op ⦋0⦌) vApex = ULift.up (nerveEquiv.symm (OrdinaryLeftCone.apex NatTower.{u})) →
      φ.app (op ⦋0⦌) vStage = ULift.up (nerveEquiv.symm (Join.right (towerStage.{u} m))) →
      φ.app (op ⦋1⦌) eLeg.edge = ULift.up (ComposableArrows.mk₁
        (show OrdinaryLeftCone.apex NatTower.{u} ⟶ Join.right (towerStage m) from PUnit.unit)) := by
    intro φ h0 h1
    have hsrc := (eLeg.map φ).src_eq.trans h0
    have htgt := (eLeg.map φ).tgt_eq.trans h1
    rcases h_eφ : φ.app (op ⦋1⦌) eLeg.edge with ⟨eφ⟩
    rw [Edge.map_edge, h_eφ] at hsrc htgt
    apply congrArg ULift.up
    have hs0 : eφ.obj 0 = OrdinaryLeftCone.apex NatTower.{u} :=
      congrArg (fun z : (nerve (OrdinaryLeftCone NatTower.{u})) _⦋0⦌ ↦ z.obj 0)
        (congrArg ULift.down hsrc)
    have ht1 : eφ.obj 1 = Join.right (towerStage.{u} m) :=
      congrArg (fun z : (nerve (OrdinaryLeftCone NatTower.{u})) _⦋0⦌ ↦ z.obj 0)
        (congrArg ULift.down htgt)
    exact ComposableArrows.ext₁ hs0 ht1 (by
      have hSub : Subsingleton (eφ.obj 0 ⟶ eφ.obj 1) := by
        rw [hs0, ht1]
        exact inferInstanceAs (Subsingleton PUnit.{u + 1})
      exact hSub.elim _ _)
  have h0 : ((strictKanConeNerve (limit.cone G') hG' hLimKan).app (op ⦋1⦌)) eLeg.edge =
      (strictKanDiagramNerve (coneExtendToLeftCone (limit.cone G'))
        (coneExtendToLeftCone_kanComplex (limit.cone G') hG' hLimKan)).app (op ⦋1⦌)
        (ULift.up (ComposableArrows.mk₁
          (show OrdinaryLeftCone.apex NatTower.{u} ⟶ Join.right (towerStage m) from PUnit.unit))) := by
    unfold strictKanConeNerve strictKanCone
    simp only [CategoryTheory.NatTrans.comp_app, types_comp_apply]
    congr 1
    let φ : simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u})) ⟶
        (SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryLeftCone NatTower.{u})) :=
      (liftLeftConeIso.{u, u + 1} (nerve NatTower.{u})).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveLeftCone (OrdinaryLeftCone.cone NatTower.{u}))
    refine hApexMap φ ?_ ?_
    · have hpt : simplicialLeftConePoint.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u})) ≫ φ =
          SSet.yonedaEquiv.symm (ULift.up (nerveEquiv.symm (OrdinaryLeftCone.apex NatTower.{u}))) := by
        dsimp only [φ]
        have hInl : (SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConePoint.app (nerve NatTower.{u})) ≫
            (liftLeftConeIso.{u, u + 1} (nerve NatTower.{u})).hom =
            (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫
              simplicialLeftConePoint.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u})) :=
          uliftStdJoinIso_inl.{u, u + 1} ⦋0⦌ (nerve NatTower.{u})
        rw [← Category.assoc]
        have hInv : simplicialLeftConePoint.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u})) ≫
            (liftLeftConeIso.{u, u + 1} (nerve NatTower.{u})).inv =
            (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
              (SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConePoint.app (nerve NatTower.{u})) := by
          rw [Iso.comp_inv_eq, Category.assoc, hInl, Iso.inv_hom_id_assoc]
        rw [hInv, Category.assoc, ← Functor.map_comp, simplicialLeftConePoint_nerveLeftCone]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact congrArg ULift.up (ComposableArrows.ext₀ rfl)
      exact congrArg SSet.yonedaEquiv hpt
    · have hInc : simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u})) ≫ φ =
          (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (OrdinaryLeftCone.incl NatTower.{u})) := by
        dsimp only [φ]
        rw [← liftLeftConeIso_inclusion.{u, u + 1} (nerve NatTower.{u}), Category.assoc,
          Iso.hom_inv_id_assoc, ← Functor.map_comp, simplicialLeftConeDiagram_nerveLeftCone]
      have hV := congrArg (fun f : (SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u}) ⟶
          (SSet.uliftFunctor.{u + 1, u}).obj (nerve (OrdinaryLeftCone NatTower.{u})) ↦
        f.app (op ⦋0⦌) tmU) hInc
      change (simplicialLeftConeDiagram.app _ ≫ φ).app (op ⦋0⦌) tmU = _
      exact hV.trans (congrArg ULift.up (ComposableArrows.ext₀ rfl))
  rw [h0]
  unfold strictKanDiagramNerve spacesEdgeOfHom
  change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _ =
    (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _
  congr 1
  exact ComposableArrows.ext₁ rfl rfl (by apply ObjectProperty.hom_ext; rfl)

set_option maxHeartbeats 600000 in
/-- **Tower `π₀`-surjectivity in `spaces.{u}`.** For any limit diagram
`c : simplicialLeftCone (nerve NatTower.{u + 1}) ⟶ spaces.{u}` of a tower of spaces, every
compatible sequence of path components `γ m ∈ π₀ (c (stage m))` lifts to a vertex of the cone
apex `c (apex)`. -/
theorem exists_vertex_of_isLimitDiagram_natTower_spaces
    (c : simplicialLeftCone (nerve NatTower.{u + 1}) ⟶ spaces.{u})
    (hc : IsLimitDiagram c)
    (γ : ∀ m : ℕ, π₀ ((spaces.vertexEquiv
      (c.app (op ⦋0⦌) (leftConeBaseVertex (nerveEquiv.symm (towerStage m))))).obj))
    (hγ : ∀ m : ℕ, spacesπ₀.map (homMk (natTowerStepEdge c m)) (γ (m + 1)) = γ m) :
    ∃ v : (spaces.vertexEquiv
        (c.app (op ⦋0⦌) (simplicialLeftConeVertex (nerve NatTower.{u + 1})))).obj _⦋0⦌,
      ∀ m : ℕ,
        spacesπ₀.map (homMk (leftConeLegEdge c (nerveEquiv.symm (towerStage m)))) (π₀.mk v) = γ m := by
  let eIdx := nerveULiftNatTowerIso.{u}
  let c' : simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u})) ⟶
      spaces.{u} :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eIdx.hom) ≫ c
  have hc' : IsLimitDiagram c' :=
    (isLimitDiagram_restrict_of_cofinal_op (isCofinal_of_isIso (opFunctor.map eIdx.hom)) c).2 hc
  have hBaseEq : simplicialLeftConeDiagram.app _ ≫ c' =
      eIdx.hom ≫ simplicialLeftConeDiagram.app _ ≫ c := by
    dsimp only [c']
    rw [← Category.assoc]
    exact congrArg (· ≫ c) (joinInr_map (𝟙 (Δ[0] : SSet.{u + 1})) eIdx.hom)
  obtain ⟨G, hG, hHomG⟩ := exists_strictKanDiagramNerve_areHomotopic
    (simplicialLeftConeDiagram.app _ ≫ c')
  obtain ⟨G', hG'0, hG'Fib, w, hw⟩ := exists_fibrationTower_replacement G (fun m ↦ hG (towerStage m))
  have hG' : ∀ j : NatTower.{u}, (G'.obj j).KanComplex := fun j ↦ by
    obtain ⟨⟨m⟩⟩ := j
    induction m with
    | zero => exact hG'0
    | succ m ih =>
      let : (G'.obj (towerStage m)).KanComplex := ih
      let : Fibration (G'.map (natTowerStep m)) := hG'Fib m
      exact isFibrant_of_fibration (G'.map (natTowerStep m))
  have hLimKan : (limit G').KanComplex :=
    kanComplex_of_isLimit_fibrationTower G' hG'0 hG'Fib (limit.isLimit G')
  let cLim : simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u})) ⟶
      spaces.{u} :=
    strictKanConeNerve (limit.cone G') hG' hLimKan
  have hcLim : IsLimitDiagram cLim :=
    isLimitDiagram_strictKanConeNerve_of_fibrationTower G' hG'0 hG'Fib (limit.isLimit G')
  have hBaseHom : AreHomotopic (simplicialLeftConeDiagram.app _ ≫ c')
      (simplicialLeftConeDiagram.app _ ≫ cLim) := by
    rw [strictKanConeNerve_base]
    exact hHomG.trans (areHomotopic_strictKanDiagramNerve_of_weakEquivalence hG hG' w hw)
  have hConeHom : AreHomotopic c' cLim :=
    areHomotopic_of_isLimitDiagram_of_areHomotopic_base hc' hcLim hBaseHom
  obtain ⟨β, hβ⟩ := hConeHom.exists_homotopy
  have hβNat : ∀ {a b : (simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u}))) _⦋0⦌}
      (e : Edge a b),
      homMk (e.map c') ≫ homMk (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy b) =
        homMk (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy a) ≫ homMk (e.map cLim) := by
    intro a b e
    exact SliceClassification.homEdge_naturality β e
  let vStage (m : ℕ) :
      (simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u}))) _⦋0⦌ :=
    leftConeBaseVertex (ULift.up (nerveEquiv.symm (towerStage m)))
  let vApex :
      (simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u}))) _⦋0⦌ :=
    simplicialLeftConeVertex _
  have hc'Stage (m : ℕ) :
      c'.app (op ⦋0⦌) (vStage m) =
        c.app (op ⦋0⦌) (leftConeBaseVertex (nerveEquiv.symm (towerStage m))) := by
    change (simplicialLeftConeDiagram.app _ ≫ c').app (op ⦋0⦌)
      (ULift.up (nerveEquiv.symm (towerStage m))) = _
    rw [hBaseEq]
    have hE : eIdx.hom.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm (towerStage m))) =
        nerveEquiv.symm (towerStage m) := ComposableArrows.ext₀ rfl
    change c.app (op ⦋0⦌) (leftConeBaseVertex (eIdx.hom.app (op ⦋0⦌) _)) = _
    rw [hE]
  have hc'Apex :
      c'.app (op ⦋0⦌) vApex =
        c.app (op ⦋0⦌) (simplicialLeftConeVertex (nerve NatTower.{u + 1})) := by
    have hPt : simplicialLeftConePoint.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u})) ≫ c' =
        simplicialLeftConePoint.app (nerve NatTower.{u + 1}) ≫ c := by
      dsimp only [c']
      rw [← Category.assoc]
      exact congrArg (· ≫ c) ((joinInl_map (𝟙 (Δ[0] : SSet.{u + 1})) eIdx.hom).trans (Category.id_comp _))
    exact congrArg SSet.yonedaEquiv hPt
  have hcLimStage (m : ℕ) :
      cLim.app (op ⦋0⦌) (vStage m) = spaces.ofKan ⟨G'.obj (towerStage m), hG' _⟩ := by
    change (simplicialLeftConeDiagram.app _ ≫ cLim).app (op ⦋0⦌)
      (ULift.up (nerveEquiv.symm (towerStage m))) = _
    rw [strictKanConeNerve_base]
    exact strictKanDiagramNerve_vertex G' hG' (towerStage m)
  have hcLimApex :
      cLim.app (op ⦋0⦌) vApex = spaces.ofKan ⟨limit G', hLimKan⟩ := by
    have h := congrArg SSet.yonedaEquiv (strictKanConeNerve_point (limit.cone G') hG' hLimKan)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact h
  have hβIso (v : (simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u}))) _⦋0⦌) :
      IsIso (homMk (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy v)) := hβ v
  let βStageIso (m : ℕ) :
      HomotopyCategory.mk (c.app (op ⦋0⦌) (leftConeBaseVertex (nerveEquiv.symm (towerStage m)))) ≅
        HomotopyCategory.mk (spaces.ofKan ⟨G'.obj (towerStage m), hG' _⟩) :=
    have := hβIso (vStage m)
    eqToIso (congrArg HomotopyCategory.mk (hc'Stage m).symm) ≪≫
      asIso (homMk (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy (vStage m))) ≪≫
      eqToIso (congrArg HomotopyCategory.mk (hcLimStage m))
  let βApexIso :
      HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialLeftConeVertex (nerve NatTower.{u + 1}))) ≅
        HomotopyCategory.mk (spaces.ofKan ⟨limit G', hLimKan⟩) :=
    have := hβIso vApex
    eqToIso (congrArg HomotopyCategory.mk hc'Apex.symm) ≪≫
      asIso (homMk (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy vApex)) ≪≫
      eqToIso (congrArg HomotopyCategory.mk hcLimApex)
  have hEdgeEq : ∀ {a b a' b' : spaces.{u} _⦋0⦌} (ha : a = a') (hb : b = b')
      (e₁ : Edge a b) (e₂ : Edge a' b'), e₁.edge = e₂.edge →
      homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ ≫
        eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
    rintro _ _ _ _ rfl rfl e₁ e₂ he; obtain rfl := Edge.ext he; simp
  let γ' (m : ℕ) : π₀ (G'.obj (towerStage m)) :=
    spacesπ₀.map (βStageIso m).hom (γ m)
  have hγ' (m : ℕ) : mapπ₀ (G'.map (natTowerStep m)) (γ' (m + 1)) = γ' m := by
    let eStep : Edge (vStage (m + 1)) (vStage m) :=
      (Edge.mk (x₀ := ULift.up (nerveEquiv.symm (towerStage.{u} (m + 1))))
        (x₁ := ULift.up (nerveEquiv.symm (towerStage.{u} m)))
        (ULift.up (ComposableArrows.mk₁ (natTowerStep.{u} m)))
        (congrArg ULift.up (nerve.ext_of_isThin (funext fun k ↦ by fin_cases k; rfl)))
        (congrArg ULift.up (nerve.ext_of_isThin (funext fun k ↦ by fin_cases k; rfl)))).map
        (simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u})))
    have hNat := hβNat eStep
    have hLeftEdge : (eStep.map c').edge = (natTowerStepEdge c m).edge := by
      change (simplicialLeftConeDiagram.app _ ≫ c').app (op ⦋1⦌)
        (ULift.up (ComposableArrows.mk₁ (natTowerStep m))) = _
      rw [hBaseEq]
      have hE1 : eIdx.hom.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ (natTowerStep.{u} m))) =
          ComposableArrows.mk₁ (natTowerStep.{u + 1} m) :=
        nerve.ext_of_isThin (funext fun k ↦ by fin_cases k <;> rfl)
      change (simplicialLeftConeDiagram.app (nerve NatTower.{u + 1}) ≫ c).app (op ⦋1⦌)
        (eIdx.hom.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ (natTowerStep.{u} m)))) = _
      rw [hE1]
      rfl
    have hLeft : homMk (eStep.map c') =
        eqToHom (congrArg HomotopyCategory.mk (hc'Stage (m + 1))) ≫
          homMk (natTowerStepEdge c m) ≫
          eqToHom (congrArg HomotopyCategory.mk (hc'Stage m).symm) :=
      hEdgeEq (hc'Stage (m + 1)) (hc'Stage m) _ _ hLeftEdge
    have hRightEdge : (eStep.map cLim).edge =
        (spacesEdgeOfHom (X := ⟨G'.obj (towerStage (m + 1)), hG' _⟩)
          (Y := ⟨G'.obj (towerStage m), hG' _⟩)
          (ObjectProperty.homMk (G'.map (natTowerStep m)))).edge := by
      change (simplicialLeftConeDiagram.app _ ≫ cLim).app (op ⦋1⦌)
        (ULift.up (ComposableArrows.mk₁ (natTowerStep m))) = _
      rw [strictKanConeNerve_base]
      unfold strictKanDiagramNerve spacesEdgeOfHom
      change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _ =
        (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _
      congr 1
      exact ComposableArrows.ext₁ rfl rfl rfl
    have hRight : homMk (eStep.map cLim) =
        eqToHom (congrArg HomotopyCategory.mk (hcLimStage (m + 1))) ≫
          homMk (spacesEdgeOfHom (X := ⟨G'.obj (towerStage (m + 1)), hG' _⟩)
            (Y := ⟨G'.obj (towerStage m), hG' _⟩)
            (ObjectProperty.homMk (G'.map (natTowerStep m)))) ≫
          eqToHom (congrArg HomotopyCategory.mk (hcLimStage m).symm) :=
      hEdgeEq (hcLimStage (m + 1)) (hcLimStage m) _ _ hRightEdge
    have hSq : homMk (natTowerStepEdge c m) ≫ (βStageIso m).hom =
        (βStageIso (m + 1)).hom ≫
          homMk (spacesEdgeOfHom (X := ⟨G'.obj (towerStage (m + 1)), hG' _⟩)
            (Y := ⟨G'.obj (towerStage m), hG' _⟩)
            (ObjectProperty.homMk (G'.map (natTowerStep m)))) := by
      dsimp only [βStageIso]
      rw [hLeft, hRight] at hNat
      have hNat' := congrArg (fun φ ↦ eqToHom (congrArg HomotopyCategory.mk (hc'Stage (m + 1)).symm) ≫
        φ ≫ eqToHom (congrArg HomotopyCategory.mk (hcLimStage m))) hNat
      simpa only [Category.assoc, Iso.trans_hom, eqToIso.hom, asIso_hom, eqToHom_trans_assoc,
        eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] using hNat'
    have hMap := congrArg (fun φ : HomotopyCategory.mk
        (c.app (op ⦋0⦌) (leftConeBaseVertex (nerveEquiv.symm (towerStage (m + 1))))) ⟶
        HomotopyCategory.mk (spaces.ofKan ⟨G'.obj (towerStage m), hG' _⟩) ↦
        spacesπ₀.map φ (γ (m + 1))) hSq
    simp only [Functor.map_comp, ConcreteCategory.comp_apply] at hMap
    rw [hγ m] at hMap
    change mapπ₀ (G'.map (natTowerStep m)) (γ' (m + 1)) = γ' m
    have hStepPi : spacesπ₀.map (homMk (spacesEdgeOfHom (X := ⟨G'.obj (towerStage (m + 1)), hG' _⟩)
        (Y := ⟨G'.obj (towerStage m), hG' _⟩)
        (ObjectProperty.homMk (G'.map (natTowerStep m))))) (γ' (m + 1)) =
        mapπ₀ (G'.map (natTowerStep m)) (γ' (m + 1)) :=
      (spacesπ₀_map_homMk _ _).trans
        (congrArg (fun g : (⟨G'.obj (towerStage (m + 1)), hG' _⟩ : KanCat.{u}) ⟶ _ ↦
          mapπ₀ g.hom (γ' (m + 1))) (spacesHom_spacesEdgeOfHom _))
    exact hStepPi.symm.trans hMap.symm
  obtain ⟨v', hv'⟩ := exists_vertex_limit_of_compatible_π₀ G' hG'0 hG'Fib (limit.isLimit G') γ' hγ'
  obtain ⟨v, hv⟩ := π₀.mk_surjective (spacesπ₀.map βApexIso.inv (π₀.mk v'))
  refine ⟨v, fun m ↦ ?_⟩
  let eLeg : Edge vApex (vStage m) :=
    leftConeLegEdge (K := (SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u}))
      (𝟙 _) (ULift.up (nerveEquiv.symm (towerStage.{u} m)))
  have hNat := hβNat eLeg
  let tmU : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u})) _⦋0⦌ :=
    ULift.up (nerveEquiv.symm (towerStage.{u} m) : (nerve NatTower.{u}) _⦋0⦌)
  have hLegLeftEdge : (eLeg.map c').edge =
      (leftConeLegEdge c (nerveEquiv.symm (towerStage m))).edge := by
    change (c'.app (op ⦋1⦌)) (SSet.yonedaEquiv (leftConeEdge
      (𝟙 (simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u})))) tmU)) =
      SSet.yonedaEquiv (leftConeEdge c (nerveEquiv.symm (towerStage m)))
    rw [← SSet.yonedaEquiv_comp]
    apply congrArg SSet.yonedaEquiv
    have hid : 𝟙 (simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve NatTower.{u}))) ≫
        c' = c' := Category.id_comp c'
    dsimp only [leftConeEdge]
    rw [Category.assoc, Category.assoc, hid]
    dsimp only [c']
    rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp]
    apply congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·)
    apply congrArg (· ≫ c)
    apply congrArg simplicialJoinBifunctor.map
    refine Prod.ext (Category.id_comp _) ?_
    change SSet.yonedaEquiv.symm tmU ≫ eIdx.hom =
      SSet.yonedaEquiv.symm (nerveEquiv.symm (towerStage m) : (nerve NatTower.{u + 1}) _⦋0⦌)
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact nerve.ext_of_isThin (funext fun _ ↦ rfl)
  have hLegRightEdge : (eLeg.map cLim).edge =
      (spacesEdgeOfHom (X := ⟨limit G', hLimKan⟩)
        (Y := ⟨G'.obj (towerStage m), hG' _⟩)
        (ObjectProperty.homMk (limit.π G' (towerStage m)))).edge :=
    strictKanConeNerve_leg_edge hG' hLimKan m
  have hLeftLeg : homMk (eLeg.map c') =
      eqToHom (congrArg HomotopyCategory.mk hc'Apex) ≫
        homMk (leftConeLegEdge c (nerveEquiv.symm (towerStage m))) ≫
        eqToHom (congrArg HomotopyCategory.mk (hc'Stage m).symm) :=
    hEdgeEq hc'Apex (hc'Stage m) _ _ hLegLeftEdge
  have hRightLeg : homMk (eLeg.map cLim) =
      eqToHom (congrArg HomotopyCategory.mk hcLimApex) ≫
        homMk (spacesEdgeOfHom (X := ⟨limit G', hLimKan⟩)
          (Y := ⟨G'.obj (towerStage m), hG' _⟩)
          (ObjectProperty.homMk (limit.π G' (towerStage m)))) ≫
        eqToHom (congrArg HomotopyCategory.mk (hcLimStage m).symm) :=
    hEdgeEq hcLimApex (hcLimStage m) _ _ hLegRightEdge
  have hSqLeg : homMk (leftConeLegEdge c (nerveEquiv.symm (towerStage m))) ≫ (βStageIso m).hom =
      βApexIso.hom ≫ homMk (spacesEdgeOfHom (X := ⟨limit G', hLimKan⟩)
        (Y := ⟨G'.obj (towerStage m), hG' _⟩) (ObjectProperty.homMk (limit.π G' (towerStage m)))) := by
    dsimp only [βStageIso, βApexIso]
    rw [hLeftLeg, hRightLeg] at hNat
    have hNat' := congrArg (fun φ ↦ eqToHom (congrArg HomotopyCategory.mk hc'Apex.symm) ≫
      φ ≫ eqToHom (congrArg HomotopyCategory.mk (hcLimStage m))) hNat
    simpa only [Category.assoc, Iso.trans_hom, eqToIso.hom, asIso_hom, eqToHom_trans_assoc,
      eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] using hNat'
  have hAct := congrArg (fun φ ↦ spacesπ₀.map φ (π₀.mk v)) hSqLeg
  simp only [Functor.map_comp, ConcreteCategory.comp_apply] at hAct
  have hInv : spacesπ₀.map βApexIso.hom (π₀.mk v) = π₀.mk v' := by
    rw [hv]
    change (spacesπ₀.map βApexIso.inv ≫ spacesπ₀.map βApexIso.hom) (π₀.mk v') = π₀.mk v'
    rw [← Functor.map_comp, Iso.inv_hom_id, spacesπ₀.map_id]
    rfl
  have hPi : spacesπ₀.map (homMk (spacesEdgeOfHom (X := ⟨limit G', hLimKan⟩)
      (Y := ⟨G'.obj (towerStage m), hG' _⟩) (ObjectProperty.homMk (limit.π G' (towerStage m)))))
      (π₀.mk v') = γ' m := by
    rw [spacesπ₀_map_homMk, spacesHom_spacesEdgeOfHom]
    exact (mapπ₀_mk _ _).trans (hv' m)
  have hEq : spacesπ₀.map (βStageIso m).hom
      (spacesπ₀.map (homMk (leftConeLegEdge c (nerveEquiv.symm (towerStage m)))) (π₀.mk v)) =
      spacesπ₀.map (βStageIso m).hom (γ m) := by
    rw [hAct, hInv, hPi]
  have hCancel := congrArg (spacesπ₀.map (βStageIso m).inv) hEq
  change (spacesπ₀.map (βStageIso m).hom ≫ spacesπ₀.map (βStageIso m).inv) _ =
    (spacesπ₀.map (βStageIso m).hom ≫ spacesπ₀.map (βStageIso m).inv) _ at hCancel
  rw [← Functor.map_comp, Iso.hom_inv_id, spacesπ₀.map_id] at hCancel
  exact hCancel

end TowerPiZeroSurjectivity

/-! ### Section 3a: Cone-morphism equivalences, open base-change universality, and closed direct-image fully faithfulness -/

section ClosedCounitFoundations

theorem isIso_of_eq {C : Type*} [Category C] {a b : C} {f g : a ⟶ b}
    (h : f = g) (hg : IsIso g) : IsIso f := by
  subst h; exact hg

theorem isIso_homMk_of_edge_eq' {C : SSet.{v}} {a b a' b' : C _⦋0⦌}
    (e : Edge a b) (e' : Edge a' b') (h : e.edge = e'.edge)
    (he : IsIso (homMk e)) : IsIso (homMk e') := by
  have ha : a = a' := e.src_eq.symm.trans ((congrArg (C.δ 1) h).trans e'.src_eq)
  have hb : b = b' := e.tgt_eq.symm.trans ((congrArg (C.δ 0) h).trans e'.tgt_eq)
  subst ha hb
  obtain rfl := Edge.ext h
  exact he

private theorem eq_of_functor_eq {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    {F₁ F₂ : 𝒞 ⥤ 𝒟} (hEq : F₁ = F₂) {a b : 𝒞} (m : a ⟶ b) :
    F₁.map m = eqToHom (by rw [hEq]) ≫ F₂.map m ≫ eqToHom (by rw [hEq]) := by
  subst hEq; simp

set_option maxHeartbeats 600000 in
/-- Helper for `isIso_homMk_homEdge_apex_of_isLimitDiagram`: if `H : K ⊗ Δ[1] ⟶ E` is a homotopy
whose restriction to every vertex of `K` is an equivalence in `E`, then the curried constant-identity
functor `K ⟶ Fun(Δ[1], E)` is homotopic to the curried homotopy `K ⟶ Fun(Δ[1], E)`. -/
private theorem areHomotopic_constId_to_curry_homotopy {K E : SSet.{v}} [E.Quasicategory]
    {c₀ c₁ : K ⟶ E} (H : SSet.Homotopy c₀ c₁)
    (hbase : ∀ k : K _⦋0⦌, IsIso (homMk (SliceClassification.homEdge H k))) :
    AreHomotopic
      (curry ((β_ (Δ[1] : SSet.{v}) K).hom ≫
        CartesianMonoidalCategory.fst K (Δ[1] : SSet.{v}) ≫ c₀))
      (curry ((β_ (Δ[1] : SSet.{v}) K).hom ≫ H.h)) := by
  let : ((ihom (Δ[1] : SSet.{v})).obj E).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj E).Quasicategory := functorSimplicialSet_quasicategory _ _
  let v0 : ((ihom K).obj E) _⦋0⦌ := functionSpaceVertexEquiv K E c₀
  let v1 : ((ihom K).obj E) _⦋0⦌ := functionSpaceVertexEquiv K E c₁
  let eBase : Edge v0 v1 :=
    Edge.mk (SSet.yonedaEquiv (curry H.h))
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, uncurry_functionSpaceVertex]
        have hδ1_eq : (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) =
            SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :=
          SSet.yonedaEquiv.injective (by
            rw [SSet.yonedaEquiv_const]
            exact SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
        have hι : (K ◁ stdSimplex.δ (1 : Fin 2)) =
            CartesianMonoidalCategory.fst K (Δ[0] : SSet.{v}) ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [whiskerLeft_fst, Category.assoc, SSet.ι₀, lift_fst, Category.comp_id]
          · rw [whiskerLeft_snd, Category.assoc, SSet.ι₀, lift_snd, hδ1_eq,
              SSet.comp_const, SSet.comp_const]
        rw [hι, Category.assoc, H.h₀])
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, uncurry_functionSpaceVertex]
        have hδ0_eq : (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) =
            SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
          SSet.yonedaEquiv.injective (by
            rw [SSet.yonedaEquiv_const]
            exact SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
        have hι : (K ◁ stdSimplex.δ (0 : Fin 2)) =
            CartesianMonoidalCategory.fst K (Δ[0] : SSet.{v}) ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [whiskerLeft_fst, Category.assoc, SSet.ι₁, lift_fst, Category.comp_id]
          · rw [whiskerLeft_snd, Category.assoc, SSet.ι₁, lift_snd, hδ0_eq,
              SSet.comp_const, SSet.comp_const]
        rw [hι, Category.assoc, H.h₁])
  have hBaseUnc : uncurry (SSet.yonedaEquiv.symm eBase.edge : (Δ[1] : SSet.{v}) ⟶ (ihom K).obj E) =
      H.h :=
    (congrArg uncurry (Equiv.symm_apply_apply SSet.yonedaEquiv (curry H.h))).trans
      (uncurry_curry H.h)
  have heBase_iso : IsIso (homMk eBase) := by
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff
      (P := K) (Q := E) (homMk eBase)).2 fun k ↦ ?_
    have he : (eBase.map (evalAtVertex k E)).edge = (SliceClassification.homEdge H k).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [SliceClassification.homEdge_yoneda, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
        comp_evalAtVertex]
      exact congrArg (lift (SSet.const k) (𝟙 _) ≫ ·) hBaseUnc
    exact isIso_homMk_of_edge_eq' _ _ he.symm (hbase k)
  let idBase : Edge v0 v0 := Edge.id v0
  have hEdgeHom : AreHomotopic (SSet.yonedaEquiv.symm idBase.edge : (Δ[1] : SSet.{v}) ⟶ (ihom K).obj E)
      (SSet.yonedaEquiv.symm eBase.edge) :=
    areHomotopic_of_commSq (Iso.refl _) (asIso (homMk eBase)) (by
      rw [HomotopyCategory.homMk_id, Category.id_comp, Iso.refl_hom, Category.id_comp]; rfl)
  obtain ⟨Θ, hΘ⟩ := hEdgeHom.exists_homotopy
  let perm : (Δ[1] : SSet.{v}) ⊗ (K ⊗ (Δ[1] : SSet.{v})) ⟶
      K ⊗ ((Δ[1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v})) :=
    lift (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.fst _ _)
      (lift (CartesianMonoidalCategory.fst _ _)
        (CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _))
  let Θ_fun : K ⊗ (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj E :=
    curry (perm ≫ uncurry Θ.h)
  have hSwap (pt : (Δ[1] : SSet.{v}) _⦋0⦌) :
      ((Δ[1] : SSet.{v}) ◁ lift (𝟙 K) (SSet.const pt)) ≫ perm =
      (β_ (Δ[1] : SSet.{v}) K).hom ≫ (K ◁ lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const pt)) := by
    dsimp only [perm]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, whiskerLeft_snd_assoc, Category.comp_id,
        whiskerLeft_fst, braiding_hom_fst]
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_snd_assoc, lift_fst, whiskerLeft_fst, whiskerLeft_snd_assoc,
          Category.comp_id, braiding_hom_snd]
      · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, SSet.comp_const]
  have hΘ₀ : SSet.ι₀ ≫ Θ_fun =
      curry ((β_ (Δ[1] : SSet.{v}) K).hom ≫
        CartesianMonoidalCategory.fst K (Δ[1] : SSet.{v}) ≫ c₀) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
    have h0eq := hSwap (stdSimplex.obj₀Equiv.symm 0)
    change ((Δ[1] : SSet.{v}) ◁ SSet.ι₀) ≫ perm = (β_ (Δ[1] : SSet.{v}) K).hom ≫ (K ◁ SSet.ι₀) at h0eq
    rw [h0eq, Category.assoc, ← uncurry_natural_left, Θ.h₀]
    have hIdUnc : uncurry (SSet.yonedaEquiv.symm idBase.edge : (Δ[1] : SSet.{v}) ⟶ (ihom K).obj E) =
        CartesianMonoidalCategory.fst K (Δ[1] : SSet.{v}) ≫ c₀ := by
      have hIdConst : (SSet.yonedaEquiv.symm idBase.edge : (Δ[1] : SSet.{v}) ⟶ (ihom K).obj E) =
          stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm v0 := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
        have hσ : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
          ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
        have hFrom : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{v}) =
            SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        have hYon : SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{v})) =
            stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) := by
          rw [hFrom]; rfl
        rw [hYon]
        change ((ihom K).obj E).map (SimplexCategory.σ (0 : Fin 1)).op v0 =
          ((ihom K).obj E).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v0
        rw [hσ]
      rw [hIdConst, uncurry_natural_left, uncurry_functionSpaceVertex, ← Category.assoc,
        whiskerLeft_fst]
    rw [hIdUnc, uncurry_curry]
  have hΘ₁ : SSet.ι₁ ≫ Θ_fun = curry ((β_ (Δ[1] : SSet.{v}) K).hom ≫ H.h) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
    have h1eq := hSwap (stdSimplex.obj₀Equiv.symm 1)
    change ((Δ[1] : SSet.{v}) ◁ SSet.ι₁) ≫ perm = (β_ (Δ[1] : SSet.{v}) K).hom ≫ (K ◁ SSet.ι₁) at h1eq
    rw [h1eq, Category.assoc, ← uncurry_natural_left, Θ.h₁, hBaseUnc, uncurry_curry]
  refine SliceClassification.areHomotopic_of_homotopy
    (simplicialHomotopyOfCylinder Θ_fun hΘ₀ hΘ₁) fun k ↦ ?_
  have hComp (t : (Δ[1] : SSet.{v}) _⦋0⦌) :
      ((SliceClassification.homEdge (simplicialHomotopyOfCylinder Θ_fun hΘ₀ hΘ₁) k).map
        (evalAtVertex t E)).edge =
      ((SliceClassification.homEdge Θ t).map (evalAtVertex k E)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
      SliceClassification.homEdge_yoneda, SliceClassification.homEdge_yoneda, Category.assoc,
      Category.assoc, comp_evalAtVertex, comp_evalAtVertex]
    change lift (SSet.const t) (𝟙 _) ≫ uncurry (lift (SSet.const k) (𝟙 _) ≫ Θ_fun) =
      lift (SSet.const k) (𝟙 _) ≫ uncurry (lift (SSet.const t) (𝟙 _) ≫ Θ.h)
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, ← Category.assoc,
      ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ uncurry Θ.h) ?_
    dsimp only [perm]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, whiskerLeft_snd_assoc, lift_snd_assoc, Category.id_comp,
        whiskerLeft_fst]
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_snd_assoc, lift_fst, whiskerLeft_fst,
          whiskerLeft_snd_assoc, Category.id_comp]
      · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, Category.comp_id]
  refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff
    (P := (Δ[1] : SSet.{v})) (Q := E)
    (homMk (SliceClassification.homEdge (simplicialHomotopyOfCylinder Θ_fun hΘ₀ hΘ₁) k))).2 fun t ↦ ?_
  have htIso : IsIso (homMk ((SliceClassification.homEdge Θ t).map (evalAtVertex k E))) := by
    have := hΘ t
    exact (mapHomotopyCategory (evalAtVertex k E)).map_isIso
      (homMk (SliceClassification.homEdge Θ t))
  exact isIso_homMk_of_edge_eq' _ _ (hComp t).symm htIso

private theorem yonedaEquiv_const_one {X : SSet.{v}} (x : X _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{v}) ⟶ X) = (Edge.id x).edge := by
  have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
    ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = X.map (SimplexCategory.σ (0 : Fin 1)).op x
  rw [hσ]

private theorem functionSpaceVertexEquiv_symm_constId {K E : SSet.{v}}
    (c₀ : K ⟶ E) (x : K _⦋0⦌) :
    (functionSpaceVertexEquiv (Δ[1] : SSet.{v}) E).symm
      ((curry ((β_ (Δ[1] : SSet.{v}) K).hom ≫
        CartesianMonoidalCategory.fst K (Δ[1] : SSet.{v}) ≫ c₀)).app (op ⦋0⦌) x) =
      SSet.yonedaEquiv.symm (Edge.id (c₀.app (op ⦋0⦌) x)).edge := by
  let G_id : K ⟶ (ihom (Δ[1] : SSet.{v})).obj E :=
    curry ((β_ (Δ[1] : SSet.{v}) K).hom ≫ CartesianMonoidalCategory.fst K (Δ[1] : SSet.{v}) ≫ c₀)
  have h1 := uncurry_functionSpaceVertex
    ((functionSpaceVertexEquiv (Δ[1] : SSet.{v}) E).symm (G_id.app (op ⦋0⦌) x))
  rw [Equiv.apply_symm_apply] at h1
  have h2 : SSet.yonedaEquiv.symm (G_id.app (op ⦋0⦌) x) = SSet.const x ≫ G_id := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have h3 : uncurry (SSet.const x ≫ G_id) =
      CartesianMonoidalCategory.fst (Δ[1] : SSet.{v}) (Δ[0] : SSet.{v}) ≫
        SSet.const (c₀.app (op ⦋0⦌) x) := by
    dsimp only [G_id]
    rw [← curry_natural_left, uncurry_curry, ← Category.assoc _ _ c₀, braiding_hom_fst,
      ← Category.assoc, whiskerLeft_snd, Category.assoc, SSet.const_comp, SSet.comp_const,
      SSet.comp_const]
  have h4 : CartesianMonoidalCategory.fst (Δ[1] : SSet.{v}) (Δ[0] : SSet.{v}) ≫
      (functionSpaceVertexEquiv (Δ[1] : SSet.{v}) E).symm (G_id.app (op ⦋0⦌) x) =
      CartesianMonoidalCategory.fst (Δ[1] : SSet.{v}) (Δ[0] : SSet.{v}) ≫
        SSet.const (c₀.app (op ⦋0⦌) x) := h1.symm.trans ((congrArg uncurry h2).trans h3)
  have h5 := congrArg (lift (𝟙 (Δ[1] : SSet.{v})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ ·) h4
  rw [← Category.assoc, lift_fst, Category.id_comp, ← Category.assoc, lift_fst, Category.id_comp] at h5
  rw [h5]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact yonedaEquiv_const_one (c₀.app (op ⦋0⦌) x)

private theorem functionSpaceVertexEquiv_symm_curryHomotopy {K E : SSet.{v}}
    {c₀ c₁ : K ⟶ E} (H : SSet.Homotopy c₀ c₁) (x : K _⦋0⦌) :
    (functionSpaceVertexEquiv (Δ[1] : SSet.{v}) E).symm
      ((curry ((β_ (Δ[1] : SSet.{v}) K).hom ≫ H.h)).app (op ⦋0⦌) x) =
      SSet.yonedaEquiv.symm (SliceClassification.homEdge H x).edge := by
  let F_H : K ⟶ (ihom (Δ[1] : SSet.{v})).obj E := curry ((β_ (Δ[1] : SSet.{v}) K).hom ≫ H.h)
  have h1 := uncurry_functionSpaceVertex
    ((functionSpaceVertexEquiv (Δ[1] : SSet.{v}) E).symm (F_H.app (op ⦋0⦌) x))
  rw [Equiv.apply_symm_apply] at h1
  have h2 : SSet.yonedaEquiv.symm (F_H.app (op ⦋0⦌) x) = SSet.const x ≫ F_H := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have h3 : uncurry (SSet.const x ≫ F_H) =
      CartesianMonoidalCategory.fst (Δ[1] : SSet.{v}) (Δ[0] : SSet.{v}) ≫
        SSet.yonedaEquiv.symm (SliceClassification.homEdge H x).edge := by
    rw [SliceClassification.homEdge_yoneda]
    dsimp only [F_H]
    rw [← curry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ H.h) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, braiding_hom_fst, whiskerLeft_snd, Category.assoc, lift_fst,
        SSet.comp_const]; exact (SSet.comp_const _ _).symm
    · rw [Category.assoc, braiding_hom_snd, whiskerLeft_fst, Category.assoc, lift_snd,
        Category.comp_id]
  have h4 : CartesianMonoidalCategory.fst (Δ[1] : SSet.{v}) (Δ[0] : SSet.{v}) ≫
      (functionSpaceVertexEquiv (Δ[1] : SSet.{v}) E).symm (F_H.app (op ⦋0⦌) x) =
      CartesianMonoidalCategory.fst (Δ[1] : SSet.{v}) (Δ[0] : SSet.{v}) ≫
        SSet.yonedaEquiv.symm (SliceClassification.homEdge H x).edge :=
    h1.symm.trans ((congrArg uncurry h2).trans h3)
  have h5 := congrArg (lift (𝟙 (Δ[1] : SSet.{v})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ ·) h4
  rw [← Category.assoc, lift_fst, Category.id_comp, ← Category.assoc, lift_fst, Category.id_comp] at h5
  exact h5

private theorem nonempty_iso_of_areHomotopic_app {K X : SSet.{v}} [X.Quasicategory]
    {f g : K ⟶ X} (h : AreHomotopic f g) (x : K _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (g.app (op ⦋0⦌) x)) :=
  let ⟨Φ⟩ := h.nonempty_mapHomotopyCategory_iso
  ⟨Φ.app (HomotopyCategory.mk x)⟩

private theorem areHomotopic_of_functionSpaceVertex_iso {A E : SSet.{v}}
    {f g : A ⟶ E} {vf vg : ((ihom A).obj E) _⦋0⦌}
    (hf : (functionSpaceVertexEquiv A E).symm vf = f)
    (hg : (functionSpaceVertexEquiv A E).symm vg = g)
    (hIso : Nonempty (HomotopyCategory.mk vf ≅ HomotopyCategory.mk vg)) :
    AreHomotopic f g := by
  subst hf hg
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact hIso

theorem exists_commSq_of_areHomotopic_edge_poly {C : SSet.{v}} [C.Quasicategory]
    {x y x' y' : C _⦋0⦌} {f : Edge x y} {g : Edge x' y'}
    (h : AreHomotopic (SSet.yonedaEquiv.symm f.edge) (SSet.yonedaEquiv.symm g.edge)) :
    ∃ (e₀ : HomotopyCategory.mk x ≅ HomotopyCategory.mk x')
      (e₁ : HomotopyCategory.mk y ≅ HomotopyCategory.mk y'),
      homMk f ≫ e₁.hom = e₀.hom ≫ homMk g := by
  obtain ⟨θ⟩ := h.nonempty_mapHomotopyCategory_iso
  have h0 {a b : C _⦋0⦌} (e : Edge a b) :
      (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a := by
    have := congrArg SSet.yonedaEquiv e.δ_one_yonedaEquiv_symm
    rwa [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at this
  have h1 {a b : C _⦋0⦌} (e : Edge a b) :
      (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b := by
    have := congrArg SSet.yonedaEquiv e.δ_zero_yonedaEquiv_symm
    rwa [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at this
  let e₀ : HomotopyCategory.mk x ≅ HomotopyCategory.mk x' :=
    eqToIso (congrArg HomotopyCategory.mk (h0 f).symm) ≪≫
      θ.app (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0)) ≪≫
      eqToIso (congrArg HomotopyCategory.mk (h0 g))
  let e₁ : HomotopyCategory.mk y ≅ HomotopyCategory.mk y' :=
    eqToIso (congrArg HomotopyCategory.mk (h1 f).symm) ≪≫
      θ.app (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 1)) ≪≫
      eqToIso (congrArg HomotopyCategory.mk (h1 g))
  refine ⟨e₀, e₁, ?_⟩
  let d1 : Edge (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
    Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{v})))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_one_eq_const,
            SSet.yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_zero_eq_const,
            SSet.yonedaEquiv_const])
  have hMap {a b : C _⦋0⦌} (e : Edge a b) :
      (mapHomotopyCategory (SSet.yonedaEquiv.symm e.edge)).map (homMk d1) =
        eqToHom (congrArg HomotopyCategory.mk (h0 e)) ≫ homMk e ≫
          eqToHom (congrArg HomotopyCategory.mk (h1 e).symm) := by
    rw [mapHomotopyCategory_map_homMk]
    have hEdge : (d1.map (SSet.yonedaEquiv.symm e.edge)).edge = e.edge := by
      change (SSet.yonedaEquiv.symm e.edge).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])) = e.edge
      rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
    have hLift : ∀ {a₁ a₂ b₁ b₂ : C _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (u : Edge a₁ b₁) (v : Edge a₂ b₂), u.edge = v.edge →
        homMk u = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk v ≫
          eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
      rintro _ _ _ _ rfl rfl u v huv; obtain rfl := Edge.ext huv; simp
    exact hLift (h0 e) (h1 e) _ _ hEdge
  have hNat := θ.hom.naturality (homMk d1)
  have hApp (a : (Δ[1] : SSet.{v}).HomotopyCategory) : (θ.app a).hom = θ.hom.app a := rfl
  dsimp only [e₀, e₁]
  simp only [Iso.trans_hom, eqToIso.hom, hApp, Category.assoc]
  rw [hMap f, hMap g] at hNat
  have hC := congrArg (fun φ ↦ eqToHom (congrArg HomotopyCategory.mk (h0 f).symm) ≫ φ ≫
    eqToHom (congrArg HomotopyCategory.mk (h1 g))) hNat
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using hC

/-- Helper for `isIso_homMk_homEdge_apex_of_isLimitDiagram`: extract `IsIso (homMk (homEdge H x))`
from `AreHomotopic G_id F_H`. -/
private theorem isIso_homEdge_of_areHomotopic_curried {K E : SSet.{v}} [E.Quasicategory]
    [((ihom (Δ[1] : SSet.{v})).obj E).Quasicategory]
    {c₀ c₁ : K ⟶ E} (H : SSet.Homotopy c₀ c₁) (x : K _⦋0⦌)
    (hConeHom : AreHomotopic
      (curry ((β_ (Δ[1] : SSet.{v}) K).hom ≫
        CartesianMonoidalCategory.fst K (Δ[1] : SSet.{v}) ≫ c₀))
      (curry ((β_ (Δ[1] : SSet.{v}) K).hom ≫ H.h))) :
    IsIso (homMk (SliceClassification.homEdge H x)) := by
  have hArrHom : AreHomotopic
      (SSet.yonedaEquiv.symm (Edge.id (c₀.app (op ⦋0⦌) x)).edge)
      (SSet.yonedaEquiv.symm (SliceClassification.homEdge H x).edge) :=
    areHomotopic_of_functionSpaceVertex_iso
      (functionSpaceVertexEquiv_symm_constId c₀ x)
      (functionSpaceVertexEquiv_symm_curryHomotopy H x)
      (nonempty_iso_of_areHomotopic_app hConeHom x)
  obtain ⟨e₀, e₁, hsq⟩ := exists_commSq_of_areHomotopic_edge_poly hArrHom
  rw [HomotopyCategory.homMk_id, Category.id_comp] at hsq
  have hEq : homMk (SliceClassification.homEdge H x) = e₀.inv ≫ e₁.hom := by
    rw [Iso.eq_inv_comp]; exact hsq.symm
  exact isIso_of_eq hEq inferInstance

/-- **Equivalence detection for natural transformations between limit cones.**
Let `H : simplicialLeftCone K ⊗ Δ[1] ⟶ E` be a homotopy between two limit cones in a quasicategory
`E` whose restriction to every vertex of `K` is an equivalence in `E`. Then the component of `H` at
the cone apex is an equivalence in `E`. -/
private theorem isIso_homMk_homEdge_apex_of_isLimitDiagram {K E : SSet.{v}} [E.Quasicategory]
    {c₀ c₁ : simplicialLeftCone K ⟶ E}
    (H : SSet.Homotopy c₀ c₁)
    (h0 : IsLimitDiagram c₀)
    (h1 : IsLimitDiagram c₁)
    (hbase : ∀ k : K _⦋0⦌, IsIso (homMk (SliceClassification.homEdge H (leftConeBaseVertex k)))) :
    IsIso (homMk (SliceClassification.homEdge H (simplicialLeftConeVertex K))) := by
  let : ((ihom (Δ[1] : SSet.{v})).obj E).Quasicategory := functorSimplicialSet_quasicategory _ _
  let F_H : simplicialLeftCone K ⟶ (ihom (Δ[1] : SSet.{v})).obj E :=
    curry ((β_ (Δ[1] : SSet.{v}) (simplicialLeftCone K)).hom ≫ H.h)
  let G_id : simplicialLeftCone K ⟶ (ihom (Δ[1] : SSet.{v})).obj E :=
    curry ((β_ (Δ[1] : SSet.{v}) (simplicialLeftCone K)).hom ≫
      CartesianMonoidalCategory.fst (simplicialLeftCone K) (Δ[1] : SSet.{v}) ≫ c₀)
  have hF_ep (i : Fin 2) :
      F_H ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) E =
        lift (𝟙 (simplicialLeftCone K)) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H.h := by
    rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc, lift_braiding_hom]
  have hG_ep (i : Fin 2) :
      G_id ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) E = c₀ := by
    rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc, lift_braiding_hom,
      ← Category.assoc, lift_fst, Category.id_comp]
  have hF_lim : IsLimitDiagram F_H := by
    refine isLimitDiagram_functor_of_pointwise F_H fun t ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    rw [hF_ep i]
    fin_cases i
    · change IsLimitDiagram (SSet.ι₀ ≫ H.h); rw [H.h₀]; exact h0
    · change IsLimitDiagram (SSet.ι₁ ≫ H.h); rw [H.h₁]; exact h1
  have hG_lim : IsLimitDiagram G_id := by
    refine isLimitDiagram_functor_of_pointwise G_id fun t ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    rw [hG_ep i]
    exact h0
  let H_base : SSet.Homotopy (simplicialLeftConeDiagram.app K ≫ c₀)
      (simplicialLeftConeDiagram.app K ≫ c₁) :=
    SliceClassification.homotopyPrecomp (simplicialLeftConeDiagram.app K) H
  have hBaseG : simplicialLeftConeDiagram.app K ≫ G_id =
      curry ((β_ (Δ[1] : SSet.{v}) K).hom ≫
        CartesianMonoidalCategory.fst K (Δ[1] : SSet.{v}) ≫
          simplicialLeftConeDiagram.app K ≫ c₀) := by
    apply uncurry_injective
    dsimp only [G_id]
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, braiding_hom_fst, Category.assoc ((Δ[1] : SSet.{v}) ◁ _),
      braiding_hom_fst, whiskerLeft_snd, Category.assoc]
    rfl
  have hBaseF : simplicialLeftConeDiagram.app K ≫ F_H =
      curry ((β_ (Δ[1] : SSet.{v}) K).hom ≫ H_base.h) := by
    apply uncurry_injective
    dsimp only [F_H, H_base, SliceClassification.homotopyPrecomp]
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc, ← Category.assoc,
      BraidedCategory.braiding_naturality_right]
    rfl
  have hBaseHom : AreHomotopic (simplicialLeftConeDiagram.app K ≫ G_id)
      (simplicialLeftConeDiagram.app K ≫ F_H) := by
    rw [hBaseG, hBaseF]
    refine areHomotopic_constId_to_curry_homotopy H_base fun k ↦ ?_
    have hPre := SliceClassification.homEdge_homotopyPrecomp (simplicialLeftConeDiagram.app K) H k
    exact isIso_homMk_of_edge_eq' _ _ (congrArg Edge.edge hPre).symm (hbase k)
  have hConeHom : AreHomotopic G_id F_H :=
    areHomotopic_of_isLimitDiagram_of_areHomotopic_base hG_lim hF_lim hBaseHom
  exact isIso_homEdge_of_areHomotopic_curried H (simplicialLeftConeVertex K) hConeHom

set_option backward.isDefEq.respectTransparency false in
private theorem horn22LeftConeIsoSquare_apex :
    horn22LeftConeIsoSquare.{v}.hom.app (op ⦋0⦌)
      (simplicialLeftConeVertex (Λ[2, 2] : SSet.{v})) = squareTensorVertex 0 0 := by
  have h1 := congrArg SSet.yonedaEquiv bookCospanApexInSquare.{v}
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp] at h1
  exact h1

set_option backward.isDefEq.respectTransparency false in
private theorem horn22LeftConeIsoSquare_v0 :
    horn22LeftConeIsoSquare.{v}.hom.app (op ⦋0⦌)
      (leftConeBaseVertex (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) =
      squareTensorVertex 1 0 :=
  congrArg (fun f : (Δ[1] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1] ↦
    f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) bookCospanInSquare_first.{v}

set_option backward.isDefEq.respectTransparency false in
private theorem horn22LeftConeIsoSquare_v1 :
    horn22LeftConeIsoSquare.{v}.hom.app (op ⦋0⦌)
      (leftConeBaseVertex (SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) =
      squareTensorVertex 0 1 :=
  congrArg (fun f : (Δ[1] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1] ↦
    f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) bookCospanInSquare_second.{v}

set_option backward.isDefEq.respectTransparency false in
private theorem horn22LeftConeIsoSquare_v2 :
    horn22LeftConeIsoSquare.{v}.hom.app (op ⦋0⦌)
      (leftConeBaseVertex (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) =
      squareTensorVertex 1 1 :=
  congrArg (fun f : (Δ[1] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1] ↦
    f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) bookCospanInSquare_first.{v}

set_option maxHeartbeats 600000 in
/-- **Pullback-cube equivalence detection.** Given a cube `C : (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ E` whose
`0`-face and `1`-face are pullback squares in a quasicategory `E` and whose edges at `(1, 0)`,
`(0, 1)`, `(1, 1)` are equivalences, its apex edge at `(0, 0)` is an equivalence. -/
private theorem isIso_homMk_of_pullbackCube {E : SSet.{v}} [E.Quasicategory]
    (C : ((Δ[1] : SSet.{v}) ⊗ Δ[1]) ⊗ (Δ[1] : SSet.{v}) ⟶ E)
    (h0 : IsPullbackSquare (SSet.ι₀ ≫ C)) (h1 : IsPullbackSquare (SSet.ι₁ ≫ C))
    (h10 : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (squareTensorVertex 1 0)) (𝟙 (Δ[1] : SSet.{v})) ≫ C)))))
    (h01 : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (squareTensorVertex 0 1)) (𝟙 (Δ[1] : SSet.{v})) ≫ C)))))
    (h11 : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (squareTensorVertex 1 1)) (𝟙 (Δ[1] : SSet.{v})) ≫ C))))) :
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (squareTensorVertex 0 0)) (𝟙 (Δ[1] : SSet.{v})) ≫ C)))) := by
  let H_cyl : simplicialLeftCone (Λ[2, 2] : SSet.{v}) ⊗ (Δ[1] : SSet.{v}) ⟶ E :=
    (horn22LeftConeIsoSquare.hom ▷ (Δ[1] : SSet.{v})) ≫ C
  let H : SSet.Homotopy (SSet.ι₀ ≫ H_cyl) (SSet.ι₁ ≫ H_cyl) :=
    simplicialHomotopyOfCylinder H_cyl rfl rfl
  have hH0 : IsLimitDiagram (SSet.ι₀ ≫ H.h) := by
    change IsLimitDiagram (SSet.ι₀ ≫ (horn22LeftConeIsoSquare.hom ▷ Δ[1]) ≫ C)
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc]
    exact h0
  have hH1 : IsLimitDiagram (SSet.ι₁ ≫ H.h) := by
    change IsLimitDiagram (SSet.ι₁ ≫ (horn22LeftConeIsoSquare.hom ▷ Δ[1]) ≫ C)
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc]
    exact h1
  have hVtx (x : (simplicialLeftCone (Λ[2, 2] : SSet.{v})) _⦋0⦌) :
      (SliceClassification.homEdge H x).edge = SSet.yonedaEquiv
        (lift (SSet.const (horn22LeftConeIsoSquare.hom.app (op ⦋0⦌) x)) (𝟙 (Δ[1] : SSet.{v})) ≫ C) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply, SliceClassification.homEdge_yoneda]
    change lift (SSet.const x) (𝟙 (Δ[1] : SSet.{v})) ≫
      (horn22LeftConeIsoSquare.hom ▷ (Δ[1] : SSet.{v})) ≫ C = _
    rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
    rfl
  have hBase : ∀ k : (Λ[2, 2] : SSet.{v}) _⦋0⦌,
      IsIso (homMk (SliceClassification.homEdge H (leftConeBaseVertex k))) := by
    intro k
    have hk : k = SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ∨
        k = SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ∨
        k = SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
      rcases k with ⟨k, hk⟩
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
      fin_cases j
      · left; apply Subtype.ext; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
      · right; left; apply Subtype.ext; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
      · right; right; apply Subtype.ext; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
    rcases hk with rfl | rfl | rfl
    · exact isIso_homMk_of_edge_eq'
        (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const (squareTensorVertex 1 0)) (𝟙 (Δ[1] : SSet.{v})) ≫ C)))
        (SliceClassification.homEdge H (leftConeBaseVertex (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))
        ((hVtx _).trans (congrArg (fun p ↦ SSet.yonedaEquiv
          (lift (SSet.const p) (𝟙 (Δ[1] : SSet.{v})) ≫ C)) horn22LeftConeIsoSquare_v0.{v})).symm h10
    · exact isIso_homMk_of_edge_eq'
        (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const (squareTensorVertex 0 1)) (𝟙 (Δ[1] : SSet.{v})) ≫ C)))
        (SliceClassification.homEdge H (leftConeBaseVertex (SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))
        ((hVtx _).trans (congrArg (fun p ↦ SSet.yonedaEquiv
          (lift (SSet.const p) (𝟙 (Δ[1] : SSet.{v})) ≫ C)) horn22LeftConeIsoSquare_v1.{v})).symm h01
    · exact isIso_homMk_of_edge_eq'
        (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const (squareTensorVertex 1 1)) (𝟙 (Δ[1] : SSet.{v})) ≫ C)))
        (SliceClassification.homEdge H (leftConeBaseVertex (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))))
        ((hVtx _).trans (congrArg (fun p ↦ SSet.yonedaEquiv
          (lift (SSet.const p) (𝟙 (Δ[1] : SSet.{v})) ≫ C)) horn22LeftConeIsoSquare_v2.{v})).symm h11
  have hApexIso := isIso_homMk_homEdge_apex_of_isLimitDiagram H hH0 hH1 hBase
  exact isIso_homMk_of_edge_eq'
    (SliceClassification.homEdge H (simplicialLeftConeVertex (Λ[2, 2] : SSet.{v})))
    (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (squareTensorVertex 0 0)) (𝟙 (Δ[1] : SSet.{v})) ≫ C)))
    ((hVtx (simplicialLeftConeVertex (Λ[2, 2] : SSet.{v}))).trans
      (congrArg (fun p ↦ SSet.yonedaEquiv
        (lift (SSet.const p) (𝟙 (Δ[1] : SSet.{v})) ≫ C)) horn22LeftConeIsoSquare_apex.{v}))
    hApexIso

@[expose] def uliftSubtypeIncl {X : Type u} [TopologicalSpace X] (S : Set X) :
    C(ULift.{u + 1} S, ULift.{u + 1} X) :=
  uliftContinuousMap.{u, u + 1} ⟨Subtype.val, continuous_subtype_val⟩

private theorem isOpenEmbedding_uliftSubtypeIncl {X : Type u} [TopologicalSpace X]
    {W : Set X} (hW : IsOpen W) :
    IsOpenEmbedding (uliftSubtypeIncl W) :=
  Homeomorph.ulift.symm.isOpenEmbedding.comp
    (hW.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding)

private def uliftOpenSubsetIncl {X : Type u} [TopologicalSpace X] (Y W : Set X) :
    C(ULift.{u + 1} ((Subtype.val : W → X) ⁻¹' Y), ULift.{u + 1} Y) :=
  uliftContinuousMap.{u, u + 1} ⟨fun y ↦ ⟨y.1.1, y.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

private theorem isOpenEmbedding_uliftOpenSubsetIncl {X : Type u} [TopologicalSpace X]
    (Y : Set X) {W : Set X} (hW : IsOpen W) :
    IsOpenEmbedding (uliftOpenSubsetIncl Y W) := by
  have hEmb : IsOpenEmbedding (⟨fun y : (Subtype.val : W → X) ⁻¹' Y ↦ (⟨y.1.1, y.2⟩ : Y),
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩ :
      C((Subtype.val : W → X) ⁻¹' Y, Y)) := by
    refine ⟨⟨IsInducing.of_comp
        (continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _)
        continuous_subtype_val
        (IsInducing.subtypeVal.comp (f := (Subtype.val : ((Subtype.val : W → X) ⁻¹' Y) → W))
          IsInducing.subtypeVal),
      fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : Y → X) h))⟩, ?_⟩
    have hRange : Set.range (fun y : (Subtype.val : W → X) ⁻¹' Y ↦ (⟨y.1.1, y.2⟩ : Y)) =
        (Subtype.val : Y → X) ⁻¹' W := by
      ext ⟨x, hxY⟩
      simp only [Set.mem_range, Set.mem_preimage]
      exact ⟨by rintro ⟨⟨⟨z, hzW⟩, hzY⟩, hEq⟩; cases hEq; exact hzW,
        fun hxW ↦ ⟨⟨⟨x, hxW⟩, hxY⟩, rfl⟩⟩
    change IsOpen (Set.range (fun y : (Subtype.val : W → X) ⁻¹' Y ↦ (⟨y.1.1, y.2⟩ : Y)))
    rw [hRange]
    exact hW.preimage continuous_subtype_val
  exact Homeomorph.ulift.symm.isOpenEmbedding.comp
    (hEmb.comp Homeomorph.ulift.isOpenEmbedding)

private theorem sheafDirectImage_openRestriction_baseChange_subset {X : Type u} [TopologicalSpace X]
    (Y : Set X) {W : Set X} (hW : IsOpen W) :
    sheafDirectImage (uliftSubtypeIncl Y) spaces.{u} ≫
      sheafOpenRestriction (isOpenEmbedding_uliftSubtypeIncl hW) spaces.{u} =
    sheafOpenRestriction (isOpenEmbedding_uliftOpenSubsetIncl Y hW) spaces.{u} ≫
      sheafDirectImage (uliftSubtypeIncl ((Subtype.val : W → X) ⁻¹' Y)) spaces.{u} :=
  sheafDirectImage_sheafOpenRestriction_baseChange spaces.{u}
    (isOpenEmbedding_uliftSubtypeIncl hW) (isOpenEmbedding_uliftOpenSubsetIncl Y hW) (fun _ ↦ rfl)
    fun x v hx ↦ by
      have hx' : x.down.1 = v.down.1 := congrArg ULift.down hx
      exact ⟨ULift.up ⟨⟨v.down.1, v.down.2⟩, show v.down.1 ∈ Y from hx' ▸ x.down.2⟩,
        by cases x; cases v; exact congrArg ULift.up (Subtype.ext hx'.symm),
        by cases v; rfl⟩

set_option maxHeartbeats 600000 in
/-- **General open restriction of a universal arrow** `u : F ⟶ i_* G` along **any** open subset
`W ⊆ X` (without assuming `Y ⊆ W`): `j^* u : j^* F ⟶ (i_W)_* (j_Y^* G)` is universal for
`(i_W)_*` in `Ho(Shv(ULift W))`. -/
private theorem isUniversal_openRestriction_general {X : Type u} [TopologicalSpace X]
    {Y W : Set X} (hW : IsOpen W)
    {F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {G : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (u : Edge F ((sheafDirectImage (uliftSubtypeIncl Y) spaces.{u}).app (op ⦋0⦌) G))
    (hu : ∀ H : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      Function.Bijective (fun g : HomotopyCategory.mk G ⟶ HomotopyCategory.mk H ↦
        homMk u ≫ (mapHomotopyCategory (sheafDirectImage (uliftSubtypeIncl Y) spaces.{u})).map g))
    (u_W : Edge ((sheafOpenRestriction (isOpenEmbedding_uliftSubtypeIncl hW) spaces.{u}).app (op ⦋0⦌) F)
      ((sheafDirectImage (uliftSubtypeIncl ((Subtype.val : W → X) ⁻¹' Y)) spaces.{u}).app (op ⦋0⦌)
        ((sheafOpenRestriction (isOpenEmbedding_uliftOpenSubsetIncl Y hW) spaces.{u}).app (op ⦋0⦌) G)))
    (hu_W : u_W.edge = (u.map (sheafOpenRestriction (isOpenEmbedding_uliftSubtypeIncl hW) spaces.{u})).edge)
    (H : (sheavesOfSpace (ULift.{u + 1} ((Subtype.val : W → X) ⁻¹' Y)) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    Function.Bijective (fun g : HomotopyCategory.mk
        ((sheafOpenRestriction (isOpenEmbedding_uliftOpenSubsetIncl Y hW) spaces.{u}).app (op ⦋0⦌) G) ⟶
        HomotopyCategory.mk H ↦
      homMk u_W ≫ (mapHomotopyCategory
        (sheafDirectImage (uliftSubtypeIncl ((Subtype.val : W → X) ⁻¹' Y)) spaces.{u})).map g) := by
  let j := uliftSubtypeIncl W
  let hj := isOpenEmbedding_uliftSubtypeIncl hW
  let Y_W : Set W := (Subtype.val : W → X) ⁻¹' Y
  let i_W := uliftSubtypeIncl Y_W
  let j_Y := uliftOpenSubsetIncl Y W
  let hj_Y := isOpenEmbedding_uliftOpenSubsetIncl Y hW
  let G_W := (sheafOpenRestriction hj_Y spaces.{u}).app (op ⦋0⦌) G
  have hbc : sheafDirectImage (uliftSubtypeIncl Y) spaces.{u} ≫ sheafOpenRestriction hj spaces.{u} =
      sheafOpenRestriction hj_Y spaces.{u} ≫ sheafDirectImage i_W spaces.{u} :=
    sheafDirectImage_openRestriction_baseChange_subset Y hW
  let i := uliftSubtypeIncl Y
  let L_j := sheafOpenRestriction hj spaces.{u}
  let R_j := sheafDirectImage j spaces.{u}
  let L_jY := sheafOpenRestriction hj_Y spaces.{u}
  let R_jY := sheafDirectImage j_Y spaces.{u}
  let R_i := sheafDirectImage i spaces.{u}
  let R_iW := sheafDirectImage i_W spaces.{u}
  obtain ⟨adj_j⟩ := (sheafOpenRestriction_isLeftAdjoint hj spaces.{u}).nonempty_adjunction
  obtain ⟨adj_jY⟩ := (sheafOpenRestriction_isLeftAdjoint hj_Y spaces.{u}).nonempty_adjunction
  have hRL_j : mapHomotopyCategory R_j ⋙ mapHomotopyCategory L_j = 𝟭 _ :=
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp R_j L_j)).symm.trans
      ((congrArg mapHomotopyCategory (sheafDirectImage_sheafOpenRestriction hj spaces.{u})).trans
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)))
  have hRL_jY : mapHomotopyCategory R_jY ⋙ mapHomotopyCategory L_jY = 𝟭 _ :=
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp R_jY L_jY)).symm.trans
      ((congrArg mapHomotopyCategory (sheafDirectImage_sheafOpenRestriction hj_Y spaces.{u})).trans
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)))
  have : IsIso adj_j.counit := adj_j.isIso_counit_of_iso (eqToIso hRL_j)
  have : IsIso adj_jY.counit := adj_jY.isIso_counit_of_iso (eqToIso hRL_jY)
  have hdir_comp : R_iW ≫ R_j = R_jY ≫ R_i :=
    (sheafDirectImage_comp i_W spaces.{u} j).symm.trans
      ((congrArg (fun p ↦ sheafDirectImage p spaces.{u}) (ContinuousMap.ext fun _ ↦ rfl)).trans
        (sheafDirectImage_comp j_Y spaces.{u} i))
  have hLj_Rj (Z : (sheavesOfSpace (ULift.{u + 1} W) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
      L_j.app (op ⦋0⦌) (R_j.app (op ⦋0⦌) Z) = Z := by
    change (R_j ≫ L_j).app (op ⦋0⦌) Z = Z
    rw [sheafDirectImage_sheafOpenRestriction hj spaces.{u}]; rfl
  have hLjY_RjY (Z : (sheavesOfSpace (ULift.{u + 1} Y_W) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
      L_jY.app (op ⦋0⦌) (R_jY.app (op ⦋0⦌) Z) = Z := by
    change (R_jY ≫ L_jY).app (op ⦋0⦌) Z = Z
    rw [sheafDirectImage_sheafOpenRestriction hj_Y spaces.{u}]; rfl
  -- Natural automorphism `c_j(Z) : Z ≅ Z` on `Ho(Shv(ULift W))` from `adj_j.counit`.
  let c_j (Z : (sheavesOfSpace (ULift.{u + 1} W) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
      HomotopyCategory.mk Z ≅ HomotopyCategory.mk Z :=
    eqToIso (congrArg HomotopyCategory.mk (hLj_Rj Z).symm) ≪≫
      asIso (adj_j.counit.app (HomotopyCategory.mk Z))
  have hc_j_nat {A B : (sheavesOfSpace (ULift.{u + 1} W) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
      (φ : HomotopyCategory.mk A ⟶ HomotopyCategory.mk B) :
      φ ≫ (c_j B).hom = (c_j A).hom ≫ φ := by
    have hNat := adj_j.counit.naturality φ
    have hMap : (mapHomotopyCategory (sheafDirectImage j spaces.{u}) ⋙
          mapHomotopyCategory (sheafOpenRestriction hj spaces.{u})).map φ =
        eqToHom (congrArg HomotopyCategory.mk (hLj_Rj A)) ≫ φ ≫
          eqToHom (congrArg HomotopyCategory.mk (hLj_Rj B).symm) :=
      eq_of_functor_eq hRL_j φ
    dsimp only [c_j]
    simp only [Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc]
    have hNat' := congrArg (eqToHom (congrArg HomotopyCategory.mk (hLj_Rj A).symm) ≫ ·) hNat
    rw [← Category.assoc, hMap] at hNat'
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Functor.id_map] using hNat'
  -- Invertible automorphism `α : G_W ≅ G_W` from `L_jY(adj_jY.unit.app G)`.
  let c_jY_GW : HomotopyCategory.mk G_W ≅ HomotopyCategory.mk G_W :=
    eqToIso (congrArg HomotopyCategory.mk (hLjY_RjY G_W).symm) ≪≫
      asIso (adj_jY.counit.app (HomotopyCategory.mk G_W))
  let α : HomotopyCategory.mk G_W ≅ HomotopyCategory.mk G_W := c_jY_GW.symm
  have hα_eq : (mapHomotopyCategory L_jY).map (adj_jY.unit.app (HomotopyCategory.mk G)) =
      α.hom ≫ eqToHom (congrArg HomotopyCategory.mk (hLjY_RjY G_W).symm) := by
    have hTri := adj_jY.left_triangle_components (HomotopyCategory.mk G)
    have hEq : (mapHomotopyCategory (sheafOpenRestriction hj_Y spaces.{u})).map
          (adj_jY.unit.app (HomotopyCategory.mk G)) =
        inv (adj_jY.counit.app (HomotopyCategory.mk G_W)) := by
      have h1 : (mapHomotopyCategory (sheafOpenRestriction hj_Y spaces.{u})).map
            (adj_jY.unit.app (HomotopyCategory.mk G)) ≫
          (adj_jY.counit.app ((mapHomotopyCategory (sheafOpenRestriction hj_Y spaces.{u})).obj
              (HomotopyCategory.mk G)) ≫
            inv (adj_jY.counit.app ((mapHomotopyCategory (sheafOpenRestriction hj_Y spaces.{u})).obj
              (HomotopyCategory.mk G)))) =
          inv (adj_jY.counit.app ((mapHomotopyCategory (sheafOpenRestriction hj_Y spaces.{u})).obj
            (HomotopyCategory.mk G))) := by
        rw [← Category.assoc, hTri]
        exact Category.id_comp _
      rw [IsIso.hom_inv_id, Category.comp_id] at h1
      exact h1
    change (mapHomotopyCategory (sheafOpenRestriction hj_Y spaces.{u})).map
        (adj_jY.unit.app (HomotopyCategory.mk G)) = _
    rw [hEq]
    dsimp only [α, c_jY_GW]
    simp only [Iso.symm_hom, Iso.trans_inv, asIso_inv, eqToIso.inv, Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
  -- Compare `Ψ(g) := adj_j.homEquiv.symm ((homMk u ≫ R_i.map (adj_jY.homEquiv g)) ≫ eqToHom ...)` with `Φ`.
  have hRjH : R_j.app (op ⦋0⦌) (R_iW.app (op ⦋0⦌) H) =
      R_i.app (op ⦋0⦌) (R_jY.app (op ⦋0⦌) H) :=
    congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} Y_W) spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
      f.app (op ⦋0⦌) H) hdir_comp
  let Ψ : (HomotopyCategory.mk G_W ⟶ HomotopyCategory.mk H) →
      (HomotopyCategory.mk (L_j.app (op ⦋0⦌) F) ⟶ HomotopyCategory.mk (R_iW.app (op ⦋0⦌) H)) :=
    fun g ↦ (adj_j.homEquiv (HomotopyCategory.mk F) (HomotopyCategory.mk (R_iW.app (op ⦋0⦌) H))).symm
      ((homMk u ≫ (mapHomotopyCategory R_i).map
        (adj_jY.homEquiv (HomotopyCategory.mk G) (HomotopyCategory.mk H) g)) ≫
        eqToHom (congrArg HomotopyCategory.mk hRjH.symm))
  have hΨ_bij : Function.Bijective Ψ := by
    have h1 := (adj_jY.homEquiv (HomotopyCategory.mk G) (HomotopyCategory.mk H)).bijective
    have h2 := hu (R_jY.app (op ⦋0⦌) H)
    have h3 : Function.Bijective (fun φ : HomotopyCategory.mk F ⟶
        HomotopyCategory.mk (R_i.app (op ⦋0⦌) (R_jY.app (op ⦋0⦌) H)) ↦
        φ ≫ eqToHom (congrArg HomotopyCategory.mk hRjH.symm)) :=
      ⟨fun _ _ h ↦ (cancel_mono (eqToHom _)).1 h,
        fun ψ ↦ ⟨ψ ≫ eqToHom (congrArg HomotopyCategory.mk hRjH), by
          dsimp only; rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]⟩⟩
    have h4 := (adj_j.homEquiv (HomotopyCategory.mk F)
      (HomotopyCategory.mk (R_iW.app (op ⦋0⦌) H))).symm.bijective
    exact h4.comp (h3.comp (h2.comp h1))
  have hΨ_eq (g : HomotopyCategory.mk G_W ⟶ HomotopyCategory.mk H) :
      Ψ g = (c_j (L_j.app (op ⦋0⦌) F)).hom ≫ homMk u_W ≫
        (mapHomotopyCategory R_iW).map (α.hom ≫ g) := by
    have hbc_map : ∀ {A B : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
        (φ : HomotopyCategory.mk A ⟶ HomotopyCategory.mk B),
        (mapHomotopyCategory L_j).map ((mapHomotopyCategory R_i).map φ) =
          eqToHom (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) ⟶
            (sheavesOfSpace (ULift.{u + 1} W) spaces.{u} : SSet.{u + 1}) ↦
            HomotopyCategory.mk (f.app (op ⦋0⦌) A)) hbc) ≫
          (mapHomotopyCategory R_iW).map ((mapHomotopyCategory L_jY).map φ) ≫
          eqToHom (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) ⟶
            (sheavesOfSpace (ULift.{u + 1} W) spaces.{u} : SSet.{u + 1}) ↦
            HomotopyCategory.mk (f.app (op ⦋0⦌) B)) hbc.symm) := by
      intro A B φ
      have hFunEq : mapHomotopyCategory R_i ⋙ mapHomotopyCategory L_j =
          mapHomotopyCategory L_jY ⋙ mapHomotopyCategory R_iW := by
        have h1 := congrArg Cat.Hom.toFunctor (hoFunctor.map_comp R_i L_j)
        have h2 := congrArg Cat.Hom.toFunctor (hoFunctor.map_comp L_jY R_iW)
        exact h1.symm.trans ((congrArg mapHomotopyCategory hbc).trans h2)
      exact eq_of_functor_eq hFunEq φ
    have hLjY_RjY_map (φ : HomotopyCategory.mk G_W ⟶ HomotopyCategory.mk H) :
        (mapHomotopyCategory L_jY).map ((mapHomotopyCategory R_jY).map φ) =
          eqToHom (congrArg HomotopyCategory.mk (hLjY_RjY G_W)) ≫ φ ≫
          eqToHom (congrArg HomotopyCategory.mk (hLjY_RjY H).symm) :=
      eq_of_functor_eq hRL_jY φ
    have huW_eq : (mapHomotopyCategory L_j).map (homMk u) ≫
        eqToHom (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) ⟶
          (sheavesOfSpace (ULift.{u + 1} W) spaces.{u} : SSet.{u + 1}) ↦
          HomotopyCategory.mk (f.app (op ⦋0⦌) G)) hbc) =
        homMk u_W := by
      have hk : ∀ {a b b' : (sheavesOfSpace (ULift.{u + 1} W) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
          (hb : b = b') (e₁ : Edge a b) (e₂ : Edge a b'), e₁.edge = e₂.edge →
          homMk e₁ ≫ eqToHom (congrArg HomotopyCategory.mk hb) = homMk e₂ := by
        rintro _ _ _ rfl e₁ e₂ he; obtain rfl := Edge.ext he; simp
      exact hk (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) ⟶
          (sheavesOfSpace (ULift.{u + 1} W) spaces.{u} : SSet.{u + 1}) ↦ f.app (op ⦋0⦌) G) hbc)
        (u.map L_j) u_W hu_W.symm
    have huW_comp : ∀ {Z : (sheavesOfSpace (ULift.{u + 1} W) spaces.{u} : SSet.{u + 1}).HomotopyCategory}
        (φ : HomotopyCategory.mk (R_iW.app (op ⦋0⦌) G_W) ⟶ Z),
        (mapHomotopyCategory L_j).map (homMk u) ≫
          (eqToHom (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) ⟶
            (sheavesOfSpace (ULift.{u + 1} W) spaces.{u} : SSet.{u + 1}) ↦
            HomotopyCategory.mk (f.app (op ⦋0⦌) G)) hbc) ≫ φ) =
        homMk u_W ≫ φ := by
      intro Z φ
      rw [← Category.assoc]
      exact congrArg (· ≫ φ) huW_eq
    dsimp only [Ψ]
    rw [adj_j.homEquiv_symm_apply, adj_jY.homEquiv_apply]
    simp only [Functor.map_comp, Category.assoc]
    change (mapHomotopyCategory L_j).map (homMk u) ≫
        (mapHomotopyCategory L_j).map ((mapHomotopyCategory R_i).map (adj_jY.unit.app (HomotopyCategory.mk G))) ≫
        (mapHomotopyCategory L_j).map ((mapHomotopyCategory R_i).map ((mapHomotopyCategory R_jY).map g)) ≫
        (mapHomotopyCategory L_j).map (eqToHom _) ≫
        adj_j.counit.app (HomotopyCategory.mk (R_iW.app (op ⦋0⦌) H)) = _
    rw [hbc_map (adj_jY.unit.app (HomotopyCategory.mk G)),
      hbc_map ((mapHomotopyCategory R_jY).map g)]
    simp only [Category.assoc]
    rw [huW_comp, hα_eq, hLjY_RjY_map]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Functor.map_comp]
    have hEnd : eqToHom (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) ⟶
            (sheavesOfSpace (ULift.{u + 1} W) spaces.{u} : SSet.{u + 1}) ↦ HomotopyCategory.mk (f.app (op ⦋0⦌)
            (R_jY.app (op ⦋0⦌) H))) hbc.symm) ≫
          (mapHomotopyCategory L_j).map (eqToHom (congrArg HomotopyCategory.mk hRjH.symm)) ≫
          adj_j.counit.app (HomotopyCategory.mk (R_iW.app (op ⦋0⦌) H)) =
        (mapHomotopyCategory R_iW).map (eqToHom (congrArg HomotopyCategory.mk (hLjY_RjY H))) ≫
          (c_j (R_iW.app (op ⦋0⦌) H)).hom := by
      dsimp only [c_j]
      simp only [Iso.trans_hom, eqToIso.hom, asIso_hom, eqToHom_map, eqToHom_trans_assoc]
    have hEnd' : (mapHomotopyCategory R_iW).map
          (eqToHom (congrArg HomotopyCategory.mk (hLjY_RjY H).symm)) ≫
        eqToHom (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) ⟶
            (sheavesOfSpace (ULift.{u + 1} W) spaces.{u} : SSet.{u + 1}) ↦ HomotopyCategory.mk (f.app (op ⦋0⦌)
            (R_jY.app (op ⦋0⦌) H))) hbc.symm) ≫
        (mapHomotopyCategory L_j).map (eqToHom (congrArg HomotopyCategory.mk hRjH.symm)) ≫
        adj_j.counit.app (HomotopyCategory.mk (R_iW.app (op ⦋0⦌) H)) =
        (c_j (R_iW.app (op ⦋0⦌) H)).hom := by
      rw [hEnd, ← Category.assoc, ← (mapHomotopyCategory R_iW).map_comp, eqToHom_trans,
        eqToHom_refl, (mapHomotopyCategory R_iW).map_id, Category.id_comp]
    rw [← Category.assoc ((mapHomotopyCategory R_iW).map (eqToHom _)),
      ← (mapHomotopyCategory R_iW).map_comp, eqToHom_trans, eqToHom_refl,
      (mapHomotopyCategory R_iW).map_id, Category.id_comp]
    rw [hEnd', ← Category.assoc (homMk u_W), ← Category.assoc (homMk u_W ≫ _)]
    exact (hc_j_nat ((homMk u_W ≫ (mapHomotopyCategory R_iW).map α.hom) ≫
      (mapHomotopyCategory R_iW).map g)).trans (by simp only [Category.assoc]; rfl)
  -- Cancel the two bijections `(c_j (L_j F)).hom ≫ ·` and `α.hom ≫ ·`!
  let preα : (HomotopyCategory.mk G_W ⟶ HomotopyCategory.mk H) ≃
      (HomotopyCategory.mk G_W ⟶ HomotopyCategory.mk H) :=
    Iso.homCongr α.symm (Iso.refl _)
  let postC : (HomotopyCategory.mk (L_j.app (op ⦋0⦌) F) ⟶ HomotopyCategory.mk (R_iW.app (op ⦋0⦌) H)) ≃
      (HomotopyCategory.mk (L_j.app (op ⦋0⦌) F) ⟶ HomotopyCategory.mk (R_iW.app (op ⦋0⦌) H)) :=
    Iso.homCongr (c_j (L_j.app (op ⦋0⦌) F)).symm (Iso.refl _)
  have hFactor : (fun g : HomotopyCategory.mk G_W ⟶ HomotopyCategory.mk H ↦
      homMk u_W ≫ (mapHomotopyCategory R_iW).map g) =
      fun g ↦ postC.symm (Ψ (preα.symm g)) := by
    funext g
    dsimp only [postC, preα, Iso.homCongr, Equiv.coe_fn_symm_mk]
    rw [hΨ_eq]
    simp only [Iso.symm_hom, Iso.refl_inv, Category.comp_id, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id_assoc]
  rw [hFactor]
  exact postC.symm.bijective.comp (hΨ_bij.comp preα.symm.bijective)

set_option maxHeartbeats 600000 in
/-- On any direct image `i_* G` along a subset inclusion `i : ULift Y ↪ ULift X`, the canonical map
`topToGerm` from global sections `(i_* G)(⊤) = G(⊤)` to germs `colim_{Y ⊆ V} (i_* G)(V)` is an
equivalence in `spaces.{u}`. -/
private theorem isIso_homMk_topToGerm_sheafDirectImage {X : Type u} [TopologicalSpace X]
    (Y : Set X) (G : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    let i : C(ULift.{u + 1} Y, ULift.{u + 1} X) :=
      uliftContinuousMap.{u, u + 1} ⟨Subtype.val, continuous_subtype_val⟩
    IsIso (homMk (SliceClassification.homEdge (topToGerm (ULift.down ⁻¹' Y))
      ((sheafDirectImage i spaces.{u}).app (op ⦋0⦌) G))) := by
  intro i
  let liftedY : Set (ULift.{u + 1} X) := ULift.down ⁻¹' Y
  have := openNbhdsNerve_small liftedY
  let I := nerve {V : Opens (ULift.{u + 1} X) // liftedY ⊆ V}ᵒᵖ
  let iG := (sheafDirectImage i spaces.{u}).app (op ⦋0⦌) G
  let c₁ : simplicialRightCone I ⟶ spaces.{u} :=
    SSet.ι₀ ≫ germConeOfEdge (Edge.id iG) liftedY
  let A : spaces.{u} _⦋0⦌ := sheafValue G ⊤
  let c₂ : simplicialRightCone I ⟶ spaces.{u} := SSet.const A
  have hc₁ : IsColimitDiagram c₁ :=
    (isGermTransformation_germConeOfEdge (Edge.id iG) liftedY).isColimitDiagram_zero
  have hc₂ : IsColimitDiagram c₂ :=
    isColimitDiagram_const_of_isWeaklyContractible (isFiltered_openNbhdsNerve liftedY).isWeaklyContractible A
  have hBaseEq : simplicialRightConeDiagram.app I ≫ c₁ = simplicialRightConeDiagram.app I ≫ c₂ := by
    have h1 : simplicialRightConeDiagram.app I ≫ c₁ =
        openNbhdsNerve liftedY ≫ sheafDiagram iG :=
      (isGermTransformation_germConeOfEdge (Edge.id iG) liftedY).base_zero
    rw [h1, sheafDiagram_sheafDirectImage, ← Category.assoc]
    have hPreConst : openNbhdsNerve liftedY ≫ nerveMap (preimageOpens i).monotone.functor.op =
        SSet.const (posetOpVertex (⊤ : Opens (ULift.{u + 1} Y))) := by
      apply SSet.hom_ext
      rintro ⟨d⟩
      induction d using SimplexCategory.rec with | _ d
      apply ConcreteCategory.hom_ext; intro x
      refine nerve.ext_of_isThin (funext fun k ↦ ?_)
      apply congrArg op
      ext ⟨y⟩
      exact ⟨fun _ ↦ trivial, fun _ ↦ (x.obj k).unop.2 (show y.1 ∈ Y from y.2)⟩
    rw [hPreConst, SSet.const_comp, SSet.comp_const]
    rfl
  have hHom : AreHomotopic c₁ c₂ := hc₁.areHomotopic hc₂ (hBaseEq ▸ AreHomotopic.refl _)
  obtain ⟨Φ⟩ := hHom.nonempty_mapHomotopyCategory_iso
  let topV := topNbhdVertex liftedY
  let rcTop : Edge ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) topV)
      (simplicialRightConeVertex I) :=
    Edge.mk (SSet.yonedaEquiv (rightConeEdgeMap topV))
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
          δ_one_rightConeEdgeMap, SSet.yonedaEquiv_symm_comp]; rfl)
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, δ_zero_rightConeEdgeMap]
        have hpt : simplicialRightConePoint.app I = SSet.const (simplicialRightConeVertex I) :=
          SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
        rw [hpt, SSet.yonedaEquiv_symm_zero])
  have hNat := Φ.hom.naturality (homMk rcTop)
  have hId2 : IsIso (homMk (rcTop.map c₂)) := by
    have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      ext t; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    have hEq : (rcTop.map c₂).edge = (Edge.id A).edge := by
      rw [Edge.map_edge]
      change spaces.{u}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op A =
        spaces.{u}.map (SimplexCategory.σ (0 : Fin 1)).op A
      rw [hσ]
    exact isIso_homMk_of_edge_eq (Edge.id A) (rcTop.map c₂) hEq.symm
      (by rw [HomotopyCategory.homMk_id]; infer_instance)
  have hIso1 : IsIso (homMk (rcTop.map c₁)) := by
    let srcV : (simplicialRightCone I).HomotopyCategory :=
      HomotopyCategory.mk ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) topV)
    let tgtV : (simplicialRightCone I).HomotopyCategory :=
      HomotopyCategory.mk (simplicialRightConeVertex I)
    have hEq : homMk (rcTop.map c₁) =
        Φ.hom.app srcV ≫ homMk (rcTop.map c₂) ≫ Φ.inv.app tgtV := by
      have hNat' : homMk (rcTop.map c₁) ≫ Φ.hom.app tgtV =
          Φ.hom.app srcV ≫ homMk (rcTop.map c₂) := hNat
      rw [← Category.assoc, ← hNat', Category.assoc, Iso.hom_inv_id_app]
      exact (Category.comp_id _).symm
    have hIso2 : IsIso (Φ.hom.app srcV ≫ homMk (rcTop.map c₂) ≫ Φ.inv.app tgtV) :=
      inferInstance
    exact isIso_of_eq hEq hIso2
  have hEdgeEq : (SliceClassification.homEdge (topToGerm liftedY) iG).edge = (rcTop.map c₁).edge := by
    apply SSet.yonedaEquiv.symm.injective
    refine (topToGerm_homEdge_yoneda iG liftedY).trans ?_
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change rightConeEdgeMap (topNbhdVertex liftedY) ≫ SSet.ι₀ ≫ germConeOfEdge (Edge.id iG) liftedY =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv (rightConeEdgeMap topV)) ≫ c₁
    rw [Equiv.symm_apply_apply]
  change IsIso (homMk (SliceClassification.homEdge (topToGerm liftedY) iG))
  exact isIso_homMk_of_edge_eq' (rcTop.map c₁)
    (SliceClassification.homEdge (topToGerm liftedY) iG) hEdgeEq.symm hIso1

private theorem isIso_homMk_germFunctor_of_isGermEquivalence {X : Type u} [TopologicalSpace X]
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {Y : Set (ULift.{u + 1} X)} (e : Edge F G) (he : IsGermEquivalence e Y) :
    IsIso (homMk (e.map (germFunctor Y))) := by
  have h1 : IsIso (homMk (germEdge e Y)) := (isGermEquivalence_iff_isIso_germEdge e Y).1 he
  obtain ⟨e₀, e₁, hsq⟩ := exists_commSq_of_areHomotopic_edge (areHomotopic_germFunctor_germEdge e Y)
  have hEq : homMk (e.map (germFunctor Y)) = e₀.hom ≫ homMk (germEdge e Y) ≫ e₁.inv := by
    rw [← Category.assoc, ← hsq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact isIso_of_eq hEq inferInstance

set_option maxHeartbeats 1200000 in
/-- **Master germ-to-sheaf equivalence criterion along a closed subset `Y ⊆ X`.**
Let `X` be paracompact Hausdorff, `Y ⊆ X` closed with inclusion `i : ULift Y ↪ ULift X`,
`u : Edge F (i_* G)`, and `c : Edge (i^* F) G` its adjoint mate
(`homMk (sheafPullbackUnitEdge i F) ≫ i_* (homMk c) = homMk u`). If for every open `Fσ` subset
`W ∈ paracompactOpenBasis X`, the open restriction of `u` to `W` is a germ equivalence along
`W ∩ Y`, then `c : i^* F ⟶ G` is an equivalence in `Shv(ULift Y)`. -/
private theorem isIso_homMk_mate_of_forall_germEquivalence {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {Y : Set X} (hY : IsClosed Y)
    {F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {G : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (u : Edge F ((sheafDirectImage
      (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, X)))
      spaces.{u}).app (op ⦋0⦌) G))
    (c : Edge ((sheafPullback
      (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, X)))).app
        (op ⦋0⦌) F) G)
    (hc : homMk (sheafPullbackUnitEdge
        (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, X))) F) ≫
        (mapHomotopyCategory (sheafDirectImage
          (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, X)))
          spaces.{u})).map (homMk c) = homMk u)
    (hGerm : ∀ (W : Set X) (hW : W ∈ paracompactOpenBasis X),
      let j_W : C(ULift.{u + 1} W, ULift.{u + 1} X) :=
        uliftContinuousMap.{u, u + 1} ⟨Subtype.val, continuous_subtype_val⟩
      let hj_W : IsOpenEmbedding j_W :=
        Homeomorph.ulift.symm.isOpenEmbedding.comp
          (hW.1.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding)
      IsGermEquivalence (u.map (sheafOpenRestriction hj_W spaces.{u}))
        (ULift.down ⁻¹' ((Subtype.val : W → X) ⁻¹' Y))) :
    IsIso (homMk c) := by
  have : ParacompactSpace Y := hY.isClosedEmbedding_subtypeVal.paracompactSpace
  let i := uliftSubtypeIncl Y
  refine isIso_homMk_of_forall_mem_basis (isBasis_liftedParacompactOpenBasis Y)
    (fun _ hV _ hW ↦ inter_mem_paracompactOpenBasis hV hW) fun V hV ↦ ?_
  let φY := (Homeomorph.ulift.{u + 1, u} (X := Y)).opensCongr
  obtain ⟨W, hW_mem, hWY⟩ := exists_paracompactOpenBasis_preimage_eq hY hV
  have : ParacompactSpace W := paracompactSpace_of_mem_paracompactOpenBasis hW_mem
  let j_W := uliftSubtypeIncl W
  let hj_W := isOpenEmbedding_uliftSubtypeIncl hW_mem.1
  let Y_W : Set W := (Subtype.val : W → X) ⁻¹' Y
  have hYW_closed : IsClosed Y_W := hY.preimage continuous_subtype_val
  let i_W := uliftSubtypeIncl Y_W
  let j_Y := uliftOpenSubsetIncl Y W
  let hj_Y := isOpenEmbedding_uliftOpenSubsetIncl Y hW_mem.1
  have hbc : sheafDirectImage i spaces.{u} ≫ sheafOpenRestriction hj_W spaces.{u} =
      sheafOpenRestriction hj_Y spaces.{u} ≫ sheafDirectImage i_W spaces.{u} :=
    sheafDirectImage_openRestriction_baseChange_subset Y hW_mem.1
  let liftedYW : Set (ULift.{u + 1} W) := ULift.down ⁻¹' Y_W
  -- Universal restriction of `sheafPullbackUnitEdge i F` to `W` is a germ equivalence by HTT 7.1.5.6!
  have hu_univ : ∀ H : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      Function.Bijective (fun g : HomotopyCategory.mk ((sheafPullback i).app (op ⦋0⦌) F) ⟶
          HomotopyCategory.mk H ↦
        homMk (sheafPullbackUnitEdge i F) ≫
          (mapHomotopyCategory (sheafDirectImage i spaces.{u})).map g) := fun H ↦ by
    let adj := (sheafPullback_isLeftAdjoint i).nonempty_adjunction.some
    have hEq : (fun g : HomotopyCategory.mk ((sheafPullback i).app (op ⦋0⦌) F) ⟶
        HomotopyCategory.mk H ↦
        homMk (sheafPullbackUnitEdge i F) ≫
          (mapHomotopyCategory (sheafDirectImage i spaces.{u})).map g) =
        adj.homEquiv (HomotopyCategory.mk F) (HomotopyCategory.mk H) := by
      funext g
      rw [adj.homEquiv_apply, homMk_sheafPullbackUnitEdge i F]
    rw [hEq]
    exact (adj.homEquiv (HomotopyCategory.mk F) (HomotopyCategory.mk H)).bijective
  let eUnitCast : Edge ((sheafOpenRestriction hj_W spaces.{u}).app (op ⦋0⦌) F)
      ((sheafDirectImage i_W spaces.{u}).app (op ⦋0⦌)
        ((sheafOpenRestriction hj_Y spaces.{u}).app (op ⦋0⦌) ((sheafPullback i).app (op ⦋0⦌) F))) :=
    ((sheafPullbackUnitEdge i F).map (sheafOpenRestriction hj_W spaces.{u})).ofEq rfl
      (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
        f.app (op ⦋0⦌) ((sheafPullback i).app (op ⦋0⦌) F)) hbc)
  have hUnitGerm_cast : IsGermEquivalence eUnitCast liftedYW :=
    isGermEquivalence_of_universal hYW_closed _ _ eUnitCast
      (isUniversal_openRestriction_general hW_mem.1 (sheafPullbackUnitEdge i F) hu_univ eUnitCast rfl)
  have hUnitGermIso : IsIso (homMk (((sheafPullbackUnitEdge i F).map
      (sheafOpenRestriction hj_W spaces.{u})).map (germFunctor liftedYW))) :=
    isIso_homMk_of_edge_eq' (eUnitCast.map (germFunctor liftedYW))
      (((sheafPullbackUnitEdge i F).map (sheafOpenRestriction hj_W spaces.{u})).map
        (germFunctor liftedYW)) rfl
      (isIso_homMk_germFunctor_of_isGermEquivalence eUnitCast hUnitGerm_cast)
  have hUGermIso : IsIso (homMk ((u.map (sheafOpenRestriction hj_W spaces.{u})).map
      (germFunctor liftedYW))) :=
    isIso_homMk_germFunctor_of_isGermEquivalence
      (u.map (sheafOpenRestriction hj_W spaces.{u})) (hGerm W hW_mem)
  -- Apply `sheafOpenRestriction hj_W` then `germFunctor liftedYW` to `hc`!
  let G_c : Edge ((sheafOpenRestriction hj_W spaces.{u}).app (op ⦋0⦌)
        ((sheafDirectImage i spaces.{u}).app (op ⦋0⦌) ((sheafPullback i).app (op ⦋0⦌) F)))
      ((sheafOpenRestriction hj_W spaces.{u}).app (op ⦋0⦌)
        ((sheafDirectImage i spaces.{u}).app (op ⦋0⦌) G)) :=
    (c.map (sheafDirectImage i spaces.{u})).map (sheafOpenRestriction hj_W spaces.{u})
  have hComp : homMk (((sheafPullbackUnitEdge i F).map (sheafOpenRestriction hj_W spaces.{u})).map
        (germFunctor liftedYW)) ≫ homMk (G_c.map (germFunctor liftedYW)) =
      homMk ((u.map (sheafOpenRestriction hj_W spaces.{u})).map (germFunctor liftedYW)) := by
    have h1 := congrArg (mapHomotopyCategory (sheafOpenRestriction hj_W spaces.{u})).map hc
    have h2 := congrArg (mapHomotopyCategory (germFunctor liftedYW)).map h1
    simp only [Functor.map_comp, mapHomotopyCategory_map_homMk] at h2
    exact h2
  have hGc_germ_iso : IsIso (homMk (G_c.map (germFunctor liftedYW))) := by
    have : IsIso (homMk (((sheafPullbackUnitEdge i F).map (sheafOpenRestriction hj_W spaces.{u})).map
        (germFunctor liftedYW)) ≫ homMk (G_c.map (germFunctor liftedYW))) :=
      isIso_of_eq hComp hUGermIso
    exact IsIso.of_isIso_comp_left (homMk (((sheafPullbackUnitEdge i F).map
      (sheafOpenRestriction hj_W spaces.{u})).map (germFunctor liftedYW))) _
  -- Identify `G_c` with `(c.map (sheafOpenRestriction hj_Y)).map (sheafDirectImage i_W)` via `hbc`!
  let G_c' := (c.map (sheafOpenRestriction hj_Y spaces.{u})).map (sheafDirectImage i_W spaces.{u})
  have hGc_eq : G_c.edge = G_c'.edge := by
    change ((sheafDirectImage i spaces.{u} ≫ sheafOpenRestriction hj_W spaces.{u}).app (op ⦋1⦌)) c.edge =
      ((sheafOpenRestriction hj_Y spaces.{u} ≫ sheafDirectImage i_W spaces.{u}).app (op ⦋1⦌)) c.edge
    rw [hbc]
  have hGc'_germ_iso : IsIso (homMk (G_c'.map (germFunctor liftedYW))) :=
    isIso_homMk_of_edge_eq' (G_c.map (germFunctor liftedYW)) (G_c'.map (germFunctor liftedYW))
      (congrArg ((germFunctor liftedYW).app (op ⦋1⦌)) hGc_eq) hGc_germ_iso
  -- Use naturality of `topToGerm liftedYW` + `isIso_homMk_topToGerm_sheafDirectImage`!
  let srcObj := (sheafDirectImage i_W spaces.{u}).app (op ⦋0⦌)
    ((sheafOpenRestriction hj_Y spaces.{u}).app (op ⦋0⦌) ((sheafPullback i).app (op ⦋0⦌) F))
  let tgtObj := (sheafDirectImage i_W spaces.{u}).app (op ⦋0⦌)
    ((sheafOpenRestriction hj_Y spaces.{u}).app (op ⦋0⦌) G)
  have hNat : homMk (G_c'.map (sheafGlobalSections (ULift.{u + 1} W) spaces.{u})) ≫
      homMk (SliceClassification.homEdge (topToGerm liftedYW) tgtObj) =
      homMk (SliceClassification.homEdge (topToGerm liftedYW) srcObj) ≫
        homMk (G_c'.map (germFunctor liftedYW)) :=
    SliceClassification.homEdge_naturality (topToGerm liftedYW) G_c'
  have hTopSrc : IsIso (homMk (SliceClassification.homEdge (topToGerm liftedYW) srcObj)) :=
    isIso_homMk_topToGerm_sheafDirectImage Y_W
      ((sheafOpenRestriction hj_Y spaces.{u}).app (op ⦋0⦌) ((sheafPullback i).app (op ⦋0⦌) F))
  have hTopTgt : IsIso (homMk (SliceClassification.homEdge (topToGerm liftedYW) tgtObj)) :=
    isIso_homMk_topToGerm_sheafDirectImage Y_W
      ((sheafOpenRestriction hj_Y spaces.{u}).app (op ⦋0⦌) G)
  have hGlobIso : IsIso (homMk (G_c'.map (sheafGlobalSections (ULift.{u + 1} W) spaces.{u}))) := by
    have hEq : homMk (G_c'.map (sheafGlobalSections (ULift.{u + 1} W) spaces.{u})) =
        homMk (SliceClassification.homEdge (topToGerm liftedYW) srcObj) ≫
          homMk (G_c'.map (germFunctor liftedYW)) ≫
          inv (homMk (SliceClassification.homEdge (topToGerm liftedYW) tgtObj)) := by
      rw [← Category.assoc, ← hNat, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    exact isIso_of_eq hEq inferInstance
  -- `G_c'.map sheafGlobalSections` has the exact same edge as `sheafValueMap c V`!
  have hImgV : imageOpens hj_Y ⊤ = V := by
    ext ⟨⟨y, hyY⟩⟩
    constructor
    · rintro ⟨⟨⟨⟨z, hzW⟩, hzY⟩⟩, -, hEq⟩
      have hyz : z = y := congrArg (fun p : ULift.{u + 1} Y ↦ p.down.1) hEq
      have hyW : (⟨y, hyY⟩ : Y) ∈ (Subtype.val : Y → X) ⁻¹' W := hyz ▸ hzW
      rw [hWY] at hyW
      exact hyW
    · intro hyV
      have hyW : (⟨y, hyY⟩ : Y) ∈ (Subtype.val : Y → X) ⁻¹' W := by rw [hWY]; exact hyV
      exact ⟨ULift.up ⟨⟨y, hyW⟩, hyY⟩, trivial, rfl⟩
  have hEdgeV : (G_c'.map (sheafGlobalSections (ULift.{u + 1} W) spaces.{u})).edge =
      (sheafValueMap c V).edge := by
    unfold G_c' sheafValueMap
    change ((sheafOpenRestriction hj_Y spaces.{u} ≫ sheafDirectImage i_W spaces.{u} ≫
      sheafGlobalSections (ULift.{u + 1} W) spaces.{u}).app (op ⦋1⦌)) c.edge = _
    rw [sheafDirectImage_sheafGlobalSections, sheafGlobalSections,
      sheafOpenRestriction_sheafEvaluation, hImgV]
    rfl
  exact isIso_homMk_of_edge_eq' (G_c'.map (sheafGlobalSections (ULift.{u + 1} W) spaces.{u}))
    (sheafValueMap c V) hEdgeV hGlobIso

/-- **Fully faithfulness of direct image along a closed subset of a paracompact Hausdorff space**:
for every `G ∈ Shv(ULift Y)`, the counit `i^* (i_* G) ⟶ G` is an isomorphism in `Ho(Shv(ULift Y))`. -/
theorem isIso_homMk_counit_sheafPullback_closed {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {Y : Set X} (hY : IsClosed Y)
    (G : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    let i : C(ULift.{u + 1} Y, ULift.{u + 1} X) :=
      uliftContinuousMap.{u, u + 1} ⟨Subtype.val, continuous_subtype_val⟩
    let adj := (sheafPullback_isLeftAdjoint i).nonempty_adjunction.some
    IsIso (adj.counit.app (HomotopyCategory.mk G)) := by
  intro i adj
  obtain ⟨c, hc⟩ := exists_edge_of_homotopyCategory_hom (adj.counit.app (HomotopyCategory.mk G))
  rw [← hc]
  refine isIso_homMk_mate_of_forall_germEquivalence hY (Edge.id _) c ?_ fun W hW ↦ ?_
  · rw [homMk_sheafPullbackUnitEdge, hc, HomotopyCategory.homMk_id]
    exact adj.right_triangle_components (HomotopyCategory.mk G)
  · exact (isGermEquivalence_iff_isIso_germEdge _ _).2 (by
      let j_W : C(ULift.{u + 1} W, ULift.{u + 1} X) :=
        uliftContinuousMap.{u, u + 1} ⟨Subtype.val, continuous_subtype_val⟩
      let hj_W : IsOpenEmbedding j_W :=
        Homeomorph.ulift.symm.isOpenEmbedding.comp
          (hW.1.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding)
      let eW := (Edge.id ((sheafDirectImage i spaces.{u}).app (op ⦋0⦌) G)).map
        (sheafOpenRestriction hj_W spaces.{u})
      obtain ⟨e₀, e₁, hsq⟩ := exists_commSq_of_areHomotopic_edge
        (areHomotopic_germFunctor_germEdge eW (ULift.down ⁻¹' ((Subtype.val : W → X) ⁻¹' Y)))
      have heW_id : eW.map (germFunctor (ULift.down ⁻¹' ((Subtype.val : W → X) ⁻¹' Y))) = Edge.id _ := by
        dsimp only [eW]; rw [Edge.map_id, Edge.map_id]
      rw [heW_id, HomotopyCategory.homMk_id, Category.id_comp] at hsq
      have hEq : homMk (germEdge eW (ULift.down ⁻¹' ((Subtype.val : W → X) ⁻¹' Y))) =
          e₀.inv ≫ e₁.hom := by
        rw [Iso.eq_inv_comp]; exact hsq.symm
      exact isIso_of_eq hEq inferInstance)

/-- **Unit on the essential image of a closed direct image**: for a closed subset `Y ⊆ X` of a
paracompact Hausdorff space and any `G ∈ Shv(ULift Y)`, the unit
`sheafPullbackUnitEdge i (i_* G) : i_* G ⟶ i_* (i^* (i_* G))` is an equivalence. -/
private theorem isIso_homMk_sheafPullbackUnitEdge_sheafDirectImage_closed {X : Type u}
    [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {Y : Set X} (hY : IsClosed Y)
    (G : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    let i : C(ULift.{u + 1} Y, ULift.{u + 1} X) :=
      uliftContinuousMap.{u, u + 1} ⟨Subtype.val, continuous_subtype_val⟩
    IsIso (homMk (sheafPullbackUnitEdge i ((sheafDirectImage i spaces.{u}).app (op ⦋0⦌) G))) := by
  intro i
  let adj := (sheafPullback_isLeftAdjoint i).nonempty_adjunction.some
  have : IsIso (adj.counit.app (HomotopyCategory.mk G)) :=
    isIso_homMk_counit_sheafPullback_closed hY G
  have hTri := adj.right_triangle_components (HomotopyCategory.mk G)
  rw [homMk_sheafPullbackUnitEdge]
  have : IsIso (adj.unit.app ((mapHomotopyCategory (sheafDirectImage i spaces.{u})).obj
        (HomotopyCategory.mk G)) ≫
      (mapHomotopyCategory (sheafDirectImage i spaces.{u})).map
        (adj.counit.app (HomotopyCategory.mk G))) :=
    isIso_of_eq hTri (inferInstance : IsIso (𝟙 _))
  exact IsIso.of_isIso_comp_right
    (adj.unit.app ((mapHomotopyCategory (sheafDirectImage i spaces.{u})).obj (HomotopyCategory.mk G)))
    ((mapHomotopyCategory (sheafDirectImage i spaces.{u})).map
      (adj.counit.app (HomotopyCategory.mk G)))

/-- If `F ≅ i_* G` in `Ho(Shv(ULift X))` for a closed subset `Y ⊆ X` of a paracompact Hausdorff
space, then `sheafPullbackUnitEdge i F` is an isomorphism in `Ho(Shv(ULift X))`. -/
private theorem isIso_homMk_sheafPullbackUnitEdge_of_iso_directImage {X : Type u}
    [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {Y : Set X} (hY : IsClosed Y)
    {F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {G : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (e : HomotopyCategory.mk F ≅ HomotopyCategory.mk
      ((sheafDirectImage
        (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, X)))
        spaces.{u}).app (op ⦋0⦌) G)) :
    IsIso (homMk (sheafPullbackUnitEdge
      (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, X))) F)) := by
  let i := uliftSubtypeIncl Y
  let adj := (sheafPullback_isLeftAdjoint i).nonempty_adjunction.some
  have hNat : e.hom ≫ adj.unit.app (HomotopyCategory.mk ((sheafDirectImage i spaces.{u}).app (op ⦋0⦌) G)) =
      adj.unit.app (HomotopyCategory.mk F) ≫
        (mapHomotopyCategory (sheafPullback i) ⋙
          mapHomotopyCategory (sheafDirectImage i spaces.{u})).map e.hom :=
    adj.unit.naturality e.hom
  have hIsoG : IsIso (adj.unit.app (HomotopyCategory.mk
      ((sheafDirectImage i spaces.{u}).app (op ⦋0⦌) G))) := by
    rw [← homMk_sheafPullbackUnitEdge i]
    exact isIso_homMk_sheafPullbackUnitEdge_sheafDirectImage_closed hY G
  rw [homMk_sheafPullbackUnitEdge]
  have hEq : adj.unit.app (HomotopyCategory.mk F) =
      e.hom ≫ adj.unit.app (HomotopyCategory.mk ((sheafDirectImage i spaces.{u}).app (op ⦋0⦌) G)) ≫
        (mapHomotopyCategory (sheafPullback i) ⋙
          mapHomotopyCategory (sheafDirectImage i spaces.{u})).map e.inv := by
    rw [← Category.assoc, hNat, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have hIso2 : IsIso (e.hom ≫ adj.unit.app (HomotopyCategory.mk ((sheafDirectImage i spaces.{u}).app (op ⦋0⦌) G)) ≫
      (mapHomotopyCategory (sheafPullback i) ⋙
        mapHomotopyCategory (sheafDirectImage i spaces.{u})).map e.inv) := inferInstance
  exact hEq.symm ▸ hIso2

end ClosedCounitFoundations

/-! ### Section 3b: Unconditional counit equivalence for weak closed exhaustions -/

section ClosedTowerCounit

private instance small_nerve_natTower :
    FunctorToTypes.Small.{u} (nerve NatTower.{u + 1}) := by
  intro d
  exact small_of_injective
    (f := fun x : (nerve NatTower.{u + 1}).obj d ↦
      ((nerveULiftNatTowerIso.{u}).inv.app d x).down)
    fun a b h ↦ by
      have h1 : (nerveULiftNatTowerIso.{u}).inv.app d a = (nerveULiftNatTowerIso.{u}).inv.app d b :=
        ULift.ext h
      have h2 := congrArg ((nerveULiftNatTowerIso.{u}).hom.app d) h1
      have ha := ConcreteCategory.congr_hom (NatTrans.congr_app (nerveULiftNatTowerIso.{u}).inv_hom_id d) a
      have hb := ConcreteCategory.congr_hom (NatTrans.congr_app (nerveULiftNatTowerIso.{u}).inv_hom_id d) b
      exact ha.symm.trans (h2.trans hb)

private theorem mapHomotopyCategory_comp_nat {A B C : SSet.{v}} [A.Quasicategory]
    [B.Quasicategory] [C.Quasicategory]
    {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (hEq : f ≫ g = h)
    {x y : A _⦋0⦌} (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    (mapHomotopyCategory g).map ((mapHomotopyCategory f).map φ) ≫
        eqToHom (congrArg (fun k : A ⟶ C ↦ HomotopyCategory.mk (k.app (op ⦋0⦌) y)) hEq) =
      eqToHom (congrArg (fun k : A ⟶ C ↦ HomotopyCategory.mk (k.app (op ⦋0⦌) x)) hEq) ≫
        (mapHomotopyCategory h).map φ := by
  subst hEq
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

abbrev stageIncl {X : Type u} [TopologicalSpace X] (A : ℕ → Set X) (m : ℕ) :
    C(ULift.{u + 1} (A m), ULift.{u + 1} X) :=
  uliftSubtypeIncl (A m)

abbrev stageStepIncl {X : Type u} [TopologicalSpace X] {A : ℕ → Set X}
    (hMono : Monotone A) (m : ℕ) :
    C(ULift.{u + 1} (A m), ULift.{u + 1} (A (m + 1))) :=
  uliftContinuousMap.{u, u + 1}
    ⟨Set.inclusion (hMono (Nat.le_succ m)), continuous_inclusion (hMono (Nat.le_succ m))⟩

abbrev qStage {X : Type u} [TopologicalSpace X]
    (q : simplicialLeftCone (nerve NatTower.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})) (m : ℕ) :
    (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  q.app (op ⦋0⦌) (leftConeBaseVertex (nerveEquiv.symm (towerStage m)))

abbrev qApex {X : Type u} [TopologicalSpace X]
    (q : simplicialLeftCone (nerve NatTower.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})) :
    (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  q.app (op ⦋0⦌) (simplicialLeftConeVertex (nerve NatTower.{u + 1}))

abbrev qLegEdge {X : Type u} [TopologicalSpace X]
    (q : simplicialLeftCone (nerve NatTower.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})) (m : ℕ) :
    Edge (qApex q) (qStage q m) :=
  leftConeLegEdge q (nerveEquiv.symm (towerStage m))

abbrev qStepEdge {X : Type u} [TopologicalSpace X]
    (q : simplicialLeftCone (nerve NatTower.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})) (m : ℕ) :
    Edge (qStage q (m + 1)) (qStage q m) :=
  natTowerStepEdge q m

/-- Bundled tower-counit datum for the unconditional counit half of HTT Proposition 7.1.5.8:
a paracompact Hausdorff space `X` with a weak closed exhaustion `A`, a limit cone
`q : (N NatTower)◁ ⟶ Shv(ULift X)` whose `m`-th stage is supported on `A m` (its `j_m`-unit is
an equivalence) and whose step `q_{m+1} → q_m` becomes an equivalence after `j_m^*`, together with
a chosen stage index `n : ℕ`. -/
structure ClosedTowerCounitDatum where
  X : Type u
  [top : TopologicalSpace X]
  [t2 : T2Space X]
  [para : ParacompactSpace X]
  A : ℕ → Set X
  hSeq : IsSequentialDirectLimit A
  hClosed : ∀ m : ℕ, IsClosed (A m)
  n : ℕ
  q : simplicialLeftCone (nerve NatTower.{u + 1}) ⟶
    (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
  hLimit : IsLimitDiagram q
  hStageUnitIso : ∀ m : ℕ,
    IsIso (homMk (sheafPullbackUnitEdge (stageIncl A m) (qStage q m)))
  hStepPullbackIso : ∀ m : ℕ,
    IsIso (homMk ((qStepEdge q m).map (sheafPullback (stageIncl A m))))

attribute [instance] ClosedTowerCounitDatum.top ClosedTowerCounitDatum.t2
  ClosedTowerCounitDatum.para

namespace ClosedTowerCounitDatum

/-- The `m`-th pulled-back sheaf `G_m = j_m^* (q_m) ∈ Shv(ULift (A m))`. -/
private abbrev stageSheaf (d : ClosedTowerCounitDatum.{u}) (m : ℕ) :
    (sheavesOfSpace (ULift.{u + 1} (d.A m)) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  (sheafPullback (stageIncl d.A m)).app (op ⦋0⦌) (qStage d.q m)

/-- The canonical unit edge `q_m ⟶ (j_m)_* (G_m)` at stage `m` (an equivalence by `hStageUnitIso`). -/
private abbrev unitEdge (d : ClosedTowerCounitDatum.{u}) (m : ℕ) :
    Edge (qStage d.q m)
      ((sheafDirectImage (stageIncl d.A m) spaces.{u}).app (op ⦋0⦌) (d.stageSheaf m)) :=
  sheafPullbackUnitEdge (stageIncl d.A m) (qStage d.q m)

/-- The composite edge `q(apex) ⟶ q_m ⟶ (j_m)_* (G_m)` in `Shv(ULift X)`. -/
private def counitEdge (d : ClosedTowerCounitDatum.{u}) (m : ℕ) :
    Edge (qApex d.q)
      ((sheafDirectImage (stageIncl d.A m) spaces.{u}).app (op ⦋0⦌) (d.stageSheaf m)) :=
  (exists_edge_of_homotopyCategory_hom (homMk (qLegEdge d.q m) ≫ homMk (d.unitEdge m))).choose

private theorem homMk_counitEdge (d : ClosedTowerCounitDatum.{u}) (m : ℕ) :
    homMk (d.counitEdge m) = homMk (qLegEdge d.q m) ≫ homMk (d.unitEdge m) :=
  (exists_edge_of_homotopyCategory_hom (homMk (qLegEdge d.q m) ≫ homMk (d.unitEdge m))).choose_spec

/-- The underlying `ClosedGermDatum` at stage `d.n`. -/
private def toClosedGermDatum (d : ClosedTowerCounitDatum.{u}) : ClosedGermDatum.{u} where
  X := d.X
  Y := d.A d.n
  isClosed := d.hClosed d.n
  F := qApex d.q
  G := d.stageSheaf d.n
  u := d.counitEdge d.n

/-- Restricting a `ClosedTowerCounitDatum` to an open `Fσ` subset `W ∈ paracompactOpenBasis d.X`. -/
private def restrictOpen (d : ClosedTowerCounitDatum.{u}) {W : Set d.X}
    (hW : W ∈ paracompactOpenBasis d.X) : ClosedTowerCounitDatum.{u} where
  X := W
  top := inferInstance
  t2 := inferInstance
  para := paracompactSpace_of_mem_paracompactOpenBasis hW
  A := fun m ↦ (Subtype.val : W → d.X) ⁻¹' d.A m
  hSeq := isSequentialDirectLimit_restrict_open d.hSeq hW.1
  hClosed := fun m ↦ isClosed_restrict_open (d.hClosed m)
  n := d.n
  q := d.q ≫ sheafOpenRestriction (isOpenEmbedding_uliftSubtypeIncl hW.1) spaces.{u}
  hLimit := by
    let hj := isOpenEmbedding_uliftSubtypeIncl hW.1
    refine (isLimitDiagram_sheavesOfSpace_spaces_iff (d.q ≫ sheafOpenRestriction hj spaces.{u})).2 fun O ↦ ?_
    change IsLimitDiagram (d.q ≫ sheafOpenRestriction hj spaces.{u} ≫ sheafEvaluation spaces.{u} O)
    rw [sheafOpenRestriction_sheafEvaluation]
    exact (isLimitDiagram_sheavesOfSpace_spaces_iff d.q).1 d.hLimit (imageOpens hj O)
  hStageUnitIso := fun m ↦ by
    let : ParacompactSpace W := paracompactSpace_of_mem_paracompactOpenBasis hW
    let hj := isOpenEmbedding_uliftSubtypeIncl hW.1
    let A' : ℕ → Set W := fun m ↦ (Subtype.val : W → d.X) ⁻¹' d.A m
    let q' := d.q ≫ sheafOpenRestriction hj spaces.{u}
    have : IsIso (homMk (d.unitEdge m)) := d.hStageUnitIso m
    have hbc := sheafDirectImage_openRestriction_baseChange_subset (d.A m) hW.1
    let eRaw : HomotopyCategory.mk (qStage q' m) ≅
        HomotopyCategory.mk ((sheafOpenRestriction hj spaces.{u}).app (op ⦋0⦌)
          ((sheafDirectImage (stageIncl d.A m) spaces.{u}).app (op ⦋0⦌) (d.stageSheaf m))) :=
      (mapHomotopyCategory (sheafOpenRestriction hj spaces.{u})).mapIso (asIso (homMk (d.unitEdge m)))
    let e : HomotopyCategory.mk (qStage q' m) ≅
        HomotopyCategory.mk ((sheafDirectImage (stageIncl A' m) spaces.{u}).app (op ⦋0⦌)
          ((sheafOpenRestriction (isOpenEmbedding_uliftOpenSubsetIncl (d.A m) hW.1) spaces.{u}).app
            (op ⦋0⦌) (d.stageSheaf m))) :=
      eRaw ≪≫ eqToIso (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} (d.A m)) spaces.{u} :
          SSet.{u + 1}) ⟶ _ ↦ HomotopyCategory.mk (f.app (op ⦋0⦌) (d.stageSheaf m))) hbc)
    exact isIso_homMk_sheafPullbackUnitEdge_of_iso_directImage (isClosed_restrict_open (d.hClosed m)) e
  hStepPullbackIso := fun m ↦ by
    let hj := isOpenEmbedding_uliftSubtypeIncl hW.1
    let A' : ℕ → Set W := fun m ↦ (Subtype.val : W → d.X) ⁻¹' d.A m
    let q' := d.q ≫ sheafOpenRestriction hj spaces.{u}
    let j := uliftSubtypeIncl W
    let hj_Am := isOpenEmbedding_uliftOpenSubsetIncl (d.A m) hW.1
    let j_Am := uliftOpenSubsetIncl (d.A m) W
    let L₁ := sheafOpenRestriction hj spaces.{u} ≫ sheafPullback (stageIncl A' m)
    let R₁ := sheafDirectImage (stageIncl A' m) spaces.{u} ≫ sheafDirectImage j spaces.{u}
    let L₂ := sheafPullback (stageIncl d.A m) ≫ sheafOpenRestriction hj_Am spaces.{u}
    let R₂ := sheafDirectImage j_Am spaces.{u} ≫ sheafDirectImage (stageIncl d.A m) spaces.{u}
    have hR : R₁ = R₂ :=
      (sheafDirectImage_comp (stageIncl A' m) spaces.{u} j).symm.trans
        ((congrArg (fun p ↦ sheafDirectImage p spaces.{u}) (ContinuousMap.ext fun _ ↦ rfl)).trans
          (sheafDirectImage_comp j_Am spaces.{u} (stageIncl d.A m)))
    obtain ⟨adj₁⟩ := (isQuasicategoryLeftAdjoint_comp _ _ _ _
      (sheafOpenRestriction_isLeftAdjoint hj spaces.{u})
      (sheafPullback_isLeftAdjoint (stageIncl A' m))).nonempty_adjunction
    obtain ⟨adj₂⟩ := (isQuasicategoryLeftAdjoint_comp _ _ _ _
      (sheafPullback_isLeftAdjoint (stageIncl d.A m))
      (sheafOpenRestriction_isLeftAdjoint hj_Am spaces.{u})).nonempty_adjunction
    have hRfun : mapHomotopyCategory R₁ = mapHomotopyCategory R₂ :=
      congrArg mapHomotopyCategory hR
    let adj₂' : mapHomotopyCategory L₂ ⊣ mapHomotopyCategory R₁ :=
      adj₂.ofNatIsoRight (eqToIso hRfun.symm)
    let θ : mapHomotopyCategory L₁ ≅ mapHomotopyCategory L₂ :=
      Adjunction.leftAdjointUniq adj₁ adj₂'
    have hIso2 : IsIso ((mapHomotopyCategory L₂).map (homMk (qStepEdge d.q m))) := by
      have hComp2 : mapHomotopyCategory L₂ =
          mapHomotopyCategory (sheafPullback (stageIncl d.A m)) ⋙
            mapHomotopyCategory (sheafOpenRestriction hj_Am spaces.{u}) :=
        congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
      have : IsIso (homMk ((qStepEdge d.q m).map (sheafPullback (stageIncl d.A m)))) :=
        d.hStepPullbackIso m
      have hIsoComp : IsIso ((mapHomotopyCategory (sheafPullback (stageIncl d.A m)) ⋙
          mapHomotopyCategory (sheafOpenRestriction hj_Am spaces.{u})).map (homMk (qStepEdge d.q m))) :=
        (mapHomotopyCategory (sheafOpenRestriction hj_Am spaces.{u})).map_isIso
          (homMk ((qStepEdge d.q m).map (sheafPullback (stageIncl d.A m))))
      exact isIso_of_eq (eq_of_functor_eq hComp2 (homMk (qStepEdge d.q m))) inferInstance
    have hIso1 : IsIso ((mapHomotopyCategory L₁).map (homMk (qStepEdge d.q m))) := by
      have hNat := θ.hom.naturality (homMk (qStepEdge d.q m))
      have hEq : (mapHomotopyCategory L₁).map (homMk (qStepEdge d.q m)) =
          θ.hom.app _ ≫ (mapHomotopyCategory L₂).map (homMk (qStepEdge d.q m)) ≫ θ.inv.app _ := by
        rw [← Category.assoc, ← hNat, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
      exact isIso_of_eq hEq inferInstance
    exact isIso_homMk_of_edge_eq' ((qStepEdge d.q m).map L₁)
      ((qStepEdge q' m).map (sheafPullback (stageIncl A' m))) rfl hIso1

set_option maxHeartbeats 600000 in
/-- The universal step comparison edge `v_m : G_{m+1} ⟶ (k_m)_* (G_m)` on `A (m + 1)`. -/
private theorem exists_universal_stageStepEdge (d : ClosedTowerCounitDatum.{u}) (m : ℕ) :
    let k_m := stageStepIncl d.hSeq.mono m
    ∃ v : Edge (d.stageSheaf (m + 1))
        ((sheafDirectImage k_m spaces.{u}).app (op ⦋0⦌) (d.stageSheaf m)),
      (homMk (d.unitEdge (m + 1)) ≫
        (mapHomotopyCategory (sheafDirectImage (stageIncl d.A (m + 1)) spaces.{u})).map (homMk v) ≫
        eqToHom (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} (d.A m)) spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
          HomotopyCategory.mk (f.app (op ⦋0⦌) (d.stageSheaf m)))
          (sheafDirectImage_comp k_m spaces.{u} (stageIncl d.A (m + 1))).symm) =
        homMk (qStepEdge d.q m) ≫ homMk (d.unitEdge m)) ∧
      (∀ H : (sheavesOfSpace (ULift.{u + 1} (d.A m)) spaces.{u} : SSet.{u + 1}) _⦋0⦌,
        Function.Bijective (fun g : HomotopyCategory.mk (d.stageSheaf m) ⟶ HomotopyCategory.mk H ↦
          homMk v ≫ (mapHomotopyCategory (sheafDirectImage k_m spaces.{u})).map g)) := by
  intro k_m
  let j_m := stageIncl d.A m
  let j_s := stageIncl d.A (m + 1)
  have hDirEq : sheafDirectImage k_m spaces.{u} ≫ sheafDirectImage j_s spaces.{u} =
      sheafDirectImage j_m spaces.{u} :=
    (sheafDirectImage_comp k_m spaces.{u} j_s).symm
  let adj_m := (sheafPullback_isLeftAdjoint j_m).nonempty_adjunction.some
  let adj_s := (sheafPullback_isLeftAdjoint j_s).nonempty_adjunction.some
  let eDir (H : (sheavesOfSpace (ULift.{u + 1} (d.A m)) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
      HomotopyCategory.mk ((sheafDirectImage j_s spaces.{u}).app (op ⦋0⦌)
        ((sheafDirectImage k_m spaces.{u}).app (op ⦋0⦌) H)) ≅
      HomotopyCategory.mk ((sheafDirectImage j_m spaces.{u}).app (op ⦋0⦌) H) :=
    eqToIso (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} (d.A m)) spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
      HomotopyCategory.mk (f.app (op ⦋0⦌) H)) hDirEq)
  let rhs : HomotopyCategory.mk (qStage d.q (m + 1)) ⟶
      HomotopyCategory.mk ((sheafDirectImage j_s spaces.{u}).app (op ⦋0⦌)
        ((sheafDirectImage k_m spaces.{u}).app (op ⦋0⦌) (d.stageSheaf m))) :=
    homMk (qStepEdge d.q m) ≫ homMk (d.unitEdge m) ≫ (eDir (d.stageSheaf m)).inv
  let vHom : HomotopyCategory.mk (d.stageSheaf (m + 1)) ⟶
      HomotopyCategory.mk ((sheafDirectImage k_m spaces.{u}).app (op ⦋0⦌) (d.stageSheaf m)) :=
    (adj_s.homEquiv (HomotopyCategory.mk (qStage d.q (m + 1)))
      (HomotopyCategory.mk ((sheafDirectImage k_m spaces.{u}).app (op ⦋0⦌) (d.stageSheaf m)))).symm rhs
  obtain ⟨v, hv⟩ := exists_edge_of_homotopyCategory_hom vHom
  have hvEq : homMk (d.unitEdge (m + 1)) ≫
      (mapHomotopyCategory (sheafDirectImage j_s spaces.{u})).map (homMk v) = rhs := by
    rw [hv, homMk_sheafPullbackUnitEdge]
    change (adj_s.homEquiv (HomotopyCategory.mk (qStage d.q (m + 1)))
      (HomotopyCategory.mk ((sheafDirectImage k_m spaces.{u}).app (op ⦋0⦌) (d.stageSheaf m)))) vHom = rhs
    exact Equiv.apply_symm_apply _ rhs
  refine ⟨v, ?_, ?_⟩
  · rw [← Category.assoc, hvEq]
    dsimp only [rhs]
    rw [Category.assoc, Category.assoc]
    have hInv : (eDir (d.stageSheaf m)).inv ≫ (eDir (d.stageSheaf m)).hom = 𝟙 _ :=
      Iso.inv_hom_id _
    change homMk (qStepEdge d.q m) ≫ homMk (d.unitEdge m) ≫
        ((eDir (d.stageSheaf m)).inv ≫ (eDir (d.stageSheaf m)).hom) = _
    rw [hInv, Category.comp_id]
  · intro H
    -- Transport along the bijection `adj_s.homEquiv _ _` and `eDir H`!
    let postAdj : (HomotopyCategory.mk (d.stageSheaf (m + 1)) ⟶
          HomotopyCategory.mk ((sheafDirectImage k_m spaces.{u}).app (op ⦋0⦌) H)) ≃
        (HomotopyCategory.mk (qStage d.q (m + 1)) ⟶
          HomotopyCategory.mk ((sheafDirectImage j_m spaces.{u}).app (op ⦋0⦌) H)) :=
      (adj_s.homEquiv (HomotopyCategory.mk (qStage d.q (m + 1)))
        (HomotopyCategory.mk ((sheafDirectImage k_m spaces.{u}).app (op ⦋0⦌) H))).trans
        (Iso.homCongr (Iso.refl _) (eDir H))
    have hDirNat (g : HomotopyCategory.mk (d.stageSheaf m) ⟶ HomotopyCategory.mk H) :
        (mapHomotopyCategory (sheafDirectImage j_s spaces.{u})).map
            ((mapHomotopyCategory (sheafDirectImage k_m spaces.{u})).map g) ≫ (eDir H).hom =
          (eDir (d.stageSheaf m)).hom ≫
            (mapHomotopyCategory (sheafDirectImage j_m spaces.{u})).map g :=
      mapHomotopyCategory_comp_nat hDirEq g
    have hStepIso : IsIso (homMk ((qStepEdge d.q m).map (sheafPullback j_m))) :=
      d.hStepPullbackIso m
    let stepEquiv : (HomotopyCategory.mk (d.stageSheaf m) ⟶ HomotopyCategory.mk H) ≃
        (HomotopyCategory.mk (qStage d.q (m + 1)) ⟶
          HomotopyCategory.mk ((sheafDirectImage j_m spaces.{u}).app (op ⦋0⦌) H)) :=
      (Iso.homCongr (asIso (homMk ((qStepEdge d.q m).map (sheafPullback j_m)))).symm (Iso.refl _)).trans
        (adj_m.homEquiv (HomotopyCategory.mk (qStage d.q (m + 1))) (HomotopyCategory.mk H))
    have hPost (φ : HomotopyCategory.mk (d.stageSheaf (m + 1)) ⟶
        HomotopyCategory.mk ((sheafDirectImage k_m spaces.{u}).app (op ⦋0⦌) H)) :
        postAdj φ =
          (homMk (d.unitEdge (m + 1)) ≫
            (mapHomotopyCategory (sheafDirectImage j_s spaces.{u})).map φ) ≫ (eDir H).hom := by
      dsimp only [postAdj, Equiv.trans_apply, Iso.homCongr, Equiv.coe_fn_mk, Iso.refl_inv]
      rw [Category.id_comp, homMk_sheafPullbackUnitEdge]
      exact congrArg (· ≫ (eDir H).hom)
        (adj_s.homEquiv_unit (HomotopyCategory.mk (qStage d.q (m + 1)))
          (HomotopyCategory.mk ((sheafDirectImage k_m spaces.{u}).app (op ⦋0⦌) H)) φ)
    have hFactor : (fun g : HomotopyCategory.mk (d.stageSheaf m) ⟶ HomotopyCategory.mk H ↦
        postAdj (homMk v ≫ (mapHomotopyCategory (sheafDirectImage k_m spaces.{u})).map g)) =
        stepEquiv := by
      funext g
      rw [hPost, Functor.map_comp, ← Category.assoc, hvEq]
      dsimp only [rhs]
      rw [Category.assoc, Category.assoc, Category.assoc, hDirNat g,
        ← Category.assoc (eDir _).inv, Iso.inv_hom_id, Category.id_comp]
      have hStepVal : stepEquiv g =
          adj_m.unit.app (HomotopyCategory.mk (qStage d.q (m + 1))) ≫
            (mapHomotopyCategory (sheafDirectImage j_m spaces.{u})).map
              (homMk ((qStepEdge d.q m).map (sheafPullback j_m)) ≫ g) := by
        dsimp only [stepEquiv, Equiv.trans_apply, Iso.homCongr, Equiv.coe_fn_mk, Iso.refl_hom,
          Iso.symm_inv, asIso_hom]
        rw [Category.comp_id]
        exact adj_m.homEquiv_unit _ _ _
      rw [hStepVal, Functor.map_comp, ← Category.assoc]
      have hNatUnit := adj_m.unit.naturality (homMk (qStepEdge d.q m))
      have hLHS : homMk (qStepEdge d.q m) ≫ homMk (d.unitEdge m) =
          adj_m.unit.app (HomotopyCategory.mk (qStage d.q (m + 1))) ≫
            (mapHomotopyCategory (sheafDirectImage j_m spaces.{u})).map
              (homMk ((qStepEdge d.q m).map (sheafPullback j_m))) := by
        rw [homMk_sheafPullbackUnitEdge]
        exact hNatUnit
      rw [hLHS, Category.assoc]
    have hBij : Function.Bijective (fun g : HomotopyCategory.mk (d.stageSheaf m) ⟶ HomotopyCategory.mk H ↦
        postAdj (homMk v ≫ (mapHomotopyCategory (sheafDirectImage k_m spaces.{u})).map g)) := by
      rw [hFactor]; exact stepEquiv.bijective
    have hComp : (fun g : HomotopyCategory.mk (d.stageSheaf m) ⟶ HomotopyCategory.mk H ↦
        homMk v ≫ (mapHomotopyCategory (sheafDirectImage k_m spaces.{u})).map g) =
        postAdj.symm ∘ (fun g : HomotopyCategory.mk (d.stageSheaf m) ⟶ HomotopyCategory.mk H ↦
          postAdj (homMk v ≫ (mapHomotopyCategory (sheafDirectImage k_m spaces.{u})).map g)) := by
      funext g; exact (Equiv.symm_apply_apply postAdj _).symm
    rw [hComp]
    exact postAdj.symm.bijective.comp hBij

set_option maxHeartbeats 600000 in
private theorem isUniversal_directImage_homeo {X Y₁ Y₂ : Type (u + 1)} [TopologicalSpace X]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (e : Y₁ ≃ₜ Y₂) (i₂ : C(Y₂, X))
    {F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {G : (sheavesOfSpace Y₁ spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (u : Edge F ((sheafDirectImage (i₂.comp ⟨e, e.continuous⟩) spaces.{u}).app (op ⦋0⦌) G))
    (hu : ∀ H : (sheavesOfSpace Y₁ spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      Function.Bijective (fun g : HomotopyCategory.mk G ⟶ HomotopyCategory.mk H ↦
        homMk u ≫ (mapHomotopyCategory (sheafDirectImage (i₂.comp ⟨e, e.continuous⟩) spaces.{u})).map g))
    (u₂ : Edge F ((sheafDirectImage i₂ spaces.{u}).app (op ⦋0⦌)
      ((sheafDirectImage ⟨e, e.continuous⟩ spaces.{u}).app (op ⦋0⦌) G)))
    (hu₂ : u₂.edge = u.edge)
    (H : (sheavesOfSpace Y₂ spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    Function.Bijective (fun g : HomotopyCategory.mk
        ((sheafDirectImage ⟨e, e.continuous⟩ spaces.{u}).app (op ⦋0⦌) G) ⟶ HomotopyCategory.mk H ↦
      homMk u₂ ≫ (mapHomotopyCategory (sheafDirectImage i₂ spaces.{u})).map g) := by
  let R_e := sheafDirectImage (⟨e, e.continuous⟩ : C(Y₁, Y₂)) spaces.{u}
  let R_ei := sheafDirectImage (⟨e.symm, e.symm.continuous⟩ : C(Y₂, Y₁)) spaces.{u}
  let R_i2 := sheafDirectImage i₂ spaces.{u}
  let R_c := sheafDirectImage (i₂.comp ⟨e, e.continuous⟩) spaces.{u}
  have hDirY : R_c = R_e ≫ R_i2 := sheafDirectImage_comp _ spaces.{u} i₂
  have hDirE_inv : R_e ≫ R_ei = 𝟙 _ := by
    rw [← sheafDirectImage_comp]
    have hId : (⟨e.symm, e.symm.continuous⟩ : C(Y₂, Y₁)).comp ⟨e, e.continuous⟩ = ContinuousMap.id _ := by
      ext y; exact e.symm_apply_apply y
    rw [hId, sheafDirectImage_id]
  have hDirE_hom : R_ei ≫ R_e = 𝟙 _ := by
    rw [← sheafDirectImage_comp]
    have hId : (⟨e, e.continuous⟩ : C(Y₁, Y₂)).comp ⟨e.symm, e.symm.continuous⟩ = ContinuousMap.id _ := by
      ext y; exact e.apply_symm_apply y
    rw [hId, sheafDirectImage_id]
  let H' := R_ei.app (op ⦋0⦌) H
  let e_to : (HomotopyCategory.mk G ⟶ HomotopyCategory.mk H') →
      (HomotopyCategory.mk (R_e.app (op ⦋0⦌) G) ⟶ HomotopyCategory.mk H) := fun g ↦
    (mapHomotopyCategory R_e).map g ≫
      eqToHom (congrArg (fun f : (sheavesOfSpace Y₂ spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
        HomotopyCategory.mk (f.app (op ⦋0⦌) H)) hDirE_hom)
  let e_inv : (HomotopyCategory.mk (R_e.app (op ⦋0⦌) G) ⟶ HomotopyCategory.mk H) →
      (HomotopyCategory.mk G ⟶ HomotopyCategory.mk H') := fun g ↦
    eqToHom (congrArg (fun f : (sheavesOfSpace Y₁ spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
      HomotopyCategory.mk (f.app (op ⦋0⦌) G)) hDirE_inv.symm) ≫
      (mapHomotopyCategory R_ei).map g
  have hIdMap1 : ∀ {a b : (sheavesOfSpace Y₁ spaces.{u} : SSet.{u + 1}) _⦋0⦌}
      (g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b),
      (mapHomotopyCategory (𝟙 (sheavesOfSpace Y₁ spaces.{u} : SSet.{u + 1}))).map g = g := fun g ↦ by
    obtain ⟨edge, rfl⟩ := exists_edge_of_homotopyCategory_hom g; rfl
  have hIdMap2 : ∀ {a b : (sheavesOfSpace Y₂ spaces.{u} : SSet.{u + 1}) _⦋0⦌}
      (g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b),
      (mapHomotopyCategory (𝟙 (sheavesOfSpace Y₂ spaces.{u} : SSet.{u + 1}))).map g = g := fun g ↦ by
    obtain ⟨edge, rfl⟩ := exists_edge_of_homotopyCategory_hom g; rfl
  let eEqv : (HomotopyCategory.mk G ⟶ HomotopyCategory.mk H') ≃
      (HomotopyCategory.mk (R_e.app (op ⦋0⦌) G) ⟶ HomotopyCategory.mk H) :=
    { toFun := e_to
      invFun := e_inv
      left_inv := fun g ↦ by
        dsimp only [e_to, e_inv]
        rw [Functor.map_comp, eqToHom_map, ← Category.assoc]
        have hNat := mapHomotopyCategory_comp_nat hDirE_inv g
        rw [hIdMap1] at hNat
        have h1 : eqToHom (congrArg (fun f : (sheavesOfSpace Y₂ spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
            (mapHomotopyCategory R_ei).obj (HomotopyCategory.mk (f.app (op ⦋0⦌) H))) hDirE_hom) =
            eqToHom (congrArg (fun f : (sheavesOfSpace Y₁ spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
              HomotopyCategory.mk (f.app (op ⦋0⦌) H')) hDirE_inv) := rfl
        rw [Category.assoc, h1, hNat, ← Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp]
      right_inv := fun g ↦ by
        dsimp only [e_to, e_inv]
        rw [Functor.map_comp, eqToHom_map, Category.assoc]
        have hNat := mapHomotopyCategory_comp_nat hDirE_hom g
        rw [hIdMap2] at hNat
        rw [hNat, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] }
  let eTgt : HomotopyCategory.mk (R_c.app (op ⦋0⦌) H') ≅
      HomotopyCategory.mk (R_i2.app (op ⦋0⦌) H) :=
    eqToIso (congrArg (fun f : (sheavesOfSpace Y₁ spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
      HomotopyCategory.mk (f.app (op ⦋0⦌) H')) hDirY) ≪≫
    eqToIso (congrArg (fun f : (sheavesOfSpace Y₂ spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
      HomotopyCategory.mk (R_i2.app (op ⦋0⦌) (f.app (op ⦋0⦌) H))) hDirE_hom)
  have hu_eq : homMk u ≫ eqToHom (congrArg (fun f : (sheavesOfSpace Y₁ spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
        HomotopyCategory.mk (f.app (op ⦋0⦌) G)) hDirY) = homMk u₂ := by
    have hk : ∀ {a b b' : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
        (hb : b = b') (e₁ : Edge a b) (e₂ : Edge a b'), e₁.edge = e₂.edge →
        homMk e₁ ≫ eqToHom (congrArg HomotopyCategory.mk hb) = homMk e₂ := by
      rintro _ _ _ rfl e₁ e₂ he; obtain rfl := Edge.ext he; simp
    exact hk (congrArg (fun f : (sheavesOfSpace Y₁ spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
      f.app (op ⦋0⦌) G) hDirY) u u₂ hu₂.symm
  have hFactor : (fun g : HomotopyCategory.mk (R_e.app (op ⦋0⦌) G) ⟶ HomotopyCategory.mk H ↦
      homMk u₂ ≫ (mapHomotopyCategory R_i2).map g) =
      fun g ↦ (Iso.homCongr (Iso.refl (HomotopyCategory.mk F)) eTgt)
        (homMk u ≫ (mapHomotopyCategory R_c).map (eEqv.symm g)) := by
    funext g
    dsimp only [Iso.homCongr, Equiv.coe_fn_mk, Iso.refl_inv]
    rw [Category.id_comp]
    have hNat1 := mapHomotopyCategory_comp_nat hDirY.symm (eEqv.symm g)
    have hNat1' : eqToHom (congrArg (fun f : (sheavesOfSpace Y₁ spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
          HomotopyCategory.mk (f.app (op ⦋0⦌) G)) hDirY) ≫
        (mapHomotopyCategory R_i2).map ((mapHomotopyCategory R_e).map (eEqv.symm g)) =
        (mapHomotopyCategory R_c).map (eEqv.symm g) ≫
          eqToHom (congrArg (fun f : (sheavesOfSpace Y₁ spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
            HomotopyCategory.mk (f.app (op ⦋0⦌) H')) hDirY) := by
      have h1 := congrArg (fun φ ↦
        eqToHom (congrArg (fun f : (sheavesOfSpace Y₁ spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
          HomotopyCategory.mk (f.app (op ⦋0⦌) G)) hDirY) ≫ φ ≫
        eqToHom (congrArg (fun f : (sheavesOfSpace Y₁ spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
          HomotopyCategory.mk (f.app (op ⦋0⦌) H')) hDirY)) hNat1
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using h1
    have hNat2 : (mapHomotopyCategory R_i2).map ((mapHomotopyCategory R_e).map (eEqv.symm g)) ≫
        eqToHom (congrArg (fun f : (sheavesOfSpace Y₂ spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
          HomotopyCategory.mk (R_i2.app (op ⦋0⦌) (f.app (op ⦋0⦌) H))) hDirE_hom) =
        (mapHomotopyCategory R_i2).map g := by
      have hEq : (mapHomotopyCategory R_e).map (eEqv.symm g) ≫
          eqToHom (congrArg (fun f : (sheavesOfSpace Y₂ spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
            HomotopyCategory.mk (f.app (op ⦋0⦌) H)) hDirE_hom) = g :=
        eEqv.apply_symm_apply g
      have hMap := congrArg (mapHomotopyCategory R_i2).map hEq
      rw [Functor.map_comp, eqToHom_map] at hMap
      exact hMap
    dsimp only [eTgt]
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
    rw [← hu_eq, ← hNat2, Category.assoc, ← Category.assoc (eqToHom _), hNat1', Category.assoc]
  rw [hFactor]
  exact (Iso.homCongr (Iso.refl _) eTgt).bijective.comp ((hu H').comp eEqv.symm.bijective)

/-- Extending a continuous `[0, 1]`-valued function from a closed subset `Y ⊆ X` of a paracompact
Hausdorff space `X` (via Tietze extension and clamping to `[0, 1]`). -/
private theorem exists_continuous_Icc_restrict_eq {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {Y : Set X} (hY : IsClosed Y)
    (f : C(Y, Set.Icc (0 : ℝ) 1)) :
    ∃ f' : C(X, Set.Icc (0 : ℝ) 1), ∀ y : Y, f' y.1 = f y := by
  let fR : C(Y, ℝ) := ⟨fun y ↦ (f y : ℝ), continuous_subtype_val.comp f.continuous⟩
  obtain ⟨gR, hgR⟩ := fR.exists_restrict_eq hY
  let clamp (t : ℝ) : Set.Icc (0 : ℝ) 1 :=
    ⟨min 1 (max 0 t), ⟨le_min zero_le_one (le_max_left 0 t), min_le_left _ _⟩⟩
  have hClamp : Continuous clamp :=
    (continuous_const.min (continuous_const.max continuous_id)).subtype_mk _
  refine ⟨⟨fun x ↦ clamp (gR x), hClamp.comp gR.continuous⟩, fun y ↦ ?_⟩
  apply Subtype.ext
  have hyEq : gR y.1 = (f y : ℝ) := congrArg (fun h : C(Y, ℝ) ↦ h y) hgR
  change min 1 (max 0 (gR y.1)) = (f y : ℝ)
  rw [hyEq, max_eq_right (f y).2.1, min_eq_right (f y).2.2]

/-- Bundled inductive stage-extension data at step `r : ℕ` above stage `d.n`. -/
private structure StageExtStep (d : ClosedTowerCounitDatum.{u}) (r : ℕ) where
  U : Set (d.A (d.n + r))
  f : C(d.A (d.n + r), Set.Icc (0 : ℝ) 1)
  hf : U = Set.ofPred fun y : d.A (d.n + r) ↦ 0 < (f y : ℝ)
  hOpen : IsOpen U
  sec : (sheafSections (d.stageSheaf (d.n + r))
    ⟨ULift.down ⁻¹' U, hOpen.preimage continuous_uliftDown⟩) _⦋0⦌

private theorem sheafEvaluation_app_zero {Z : Type (u + 1)} [TopologicalSpace Z]
    (F : (sheavesOfSpace Z spaces.{u} : SSet.{u + 1}) _⦋0⦌) (U : Opens Z) :
    (sheafEvaluation spaces.{u} U).app (op ⦋0⦌) F = sheafValue F U := by
  change (evalAtVertex (posetOpVertex U) spaces.{u}).app (op ⦋0⦌) F.val = _
  have hF : F.val = functionSpaceVertexEquiv _ _ (sheafDiagram F) :=
    (Equiv.apply_symm_apply _ F.val).symm
  rw [hF, evalAtVertex_app_functionSpaceVertexEquiv]
  rfl

set_option maxHeartbeats 1200000 in
/-- One inductive extension step from `r` to `r + 1`: extend `(U_r, f_r, s_r)` on `A (n + r)`
to `(U_{r+1}, f_{r+1}, s_{r+1})` on `A (n + r + 1)` using HTT Corollary 7.1.5.5
(`nonempty_cellularClosedPullbackRepresentation_of_universal` +
`exists_open_section_samePathComponent_of_cellularRepresentation`) and
`exists_paracompactOpenBasis_shrink_step`. -/
private theorem exists_next_stageExtStep (d : ClosedTowerCounitDatum.{u}) (r : ℕ)
    (v : Edge (d.stageSheaf (d.n + r + 1))
      ((sheafDirectImage (stageStepIncl d.hSeq.mono (d.n + r)) spaces.{u}).app (op ⦋0⦌)
        (d.stageSheaf (d.n + r))))
    (hvUniv : ∀ H : (sheavesOfSpace (ULift.{u + 1} (d.A (d.n + r))) spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      Function.Bijective (fun g : HomotopyCategory.mk (d.stageSheaf (d.n + r)) ⟶
          HomotopyCategory.mk H ↦
        homMk v ≫ (mapHomotopyCategory
          (sheafDirectImage (stageStepIncl d.hSeq.mono (d.n + r)) spaces.{u})).map g))
    (cur : StageExtStep d r) :
    ∃ (nxt : StageExtStep d (r + 1))
      (hPre : (Set.inclusion (d.hSeq.mono (Nat.le_succ (d.n + r)))) ⁻¹' nxt.U = cur.U),
      let Ucur : Opens (ULift.{u + 1} (d.A (d.n + r))) :=
        ⟨ULift.down ⁻¹' cur.U, cur.hOpen.preimage continuous_uliftDown⟩
      let Unxt : Opens (ULift.{u + 1} (d.A (d.n + r + 1))) :=
        ⟨ULift.down ⁻¹' nxt.U, nxt.hOpen.preimage continuous_uliftDown⟩
      have hPreOpen : preimageOpens (stageStepIncl d.hSeq.mono (d.n + r)) Unxt = Ucur := by
        ext ⟨y⟩; change Set.inclusion (d.hSeq.mono (Nat.le_succ (d.n + r))) y ∈ nxt.U ↔ y ∈ cur.U
        rw [← hPre]; rfl
      π₀.mk ((eqToHom (by rw [sheafSections, sheafValue_sheafDirectImage, hPreOpen]) :
          sheafSections ((sheafDirectImage (stageStepIncl d.hSeq.mono (d.n + r)) spaces.{u}).app
            (op ⦋0⦌) (d.stageSheaf (d.n + r))) Unxt ⟶
          sheafSections (d.stageSheaf (d.n + r)) Ucur).app (op ⦋0⦌)
        ((spacesHom (sheafValueMap v Unxt)).hom.app (op ⦋0⦌) nxt.sec)) = π₀.mk cur.sec := by
  let m := d.n + r
  let Ysub : Set (d.A (m + 1)) := Set.range (Set.inclusion (d.hSeq.mono (Nat.le_succ m)))
  have hParaS : ParacompactSpace (d.A (m + 1)) :=
    (d.hClosed (m + 1)).isClosedEmbedding_subtypeVal.paracompactSpace
  have hYsubClosed : IsClosed Ysub := by
    have hEq : Ysub = (Subtype.val : d.A (m + 1) → d.X) ⁻¹' d.A m := by
      ext ⟨x, hxs⟩
      simp only [Ysub, Set.mem_range, Set.mem_preimage]
      exact ⟨by rintro ⟨⟨y, hym⟩, hEq⟩; cases hEq; exact hym,
        fun hxm ↦ ⟨⟨x, hxm⟩, rfl⟩⟩
    rw [hEq]
    exact (d.hClosed m).preimage continuous_subtype_val
  -- Identify `d.A m` homeomorphically with `Ysub : Set (d.A (m + 1))`.
  let eY : d.A m ≃ₜ Ysub :=
    { toFun := fun y ↦ ⟨Set.inclusion (d.hSeq.mono (Nat.le_succ m)) y, ⟨y, rfl⟩⟩
      invFun := fun z ↦ ⟨z.1.1, by obtain ⟨y, hy⟩ := z.2; rw [← hy]; exact y.2⟩
      left_inv := fun y ↦ Subtype.ext rfl
      right_inv := fun z ↦ Subtype.ext (Subtype.ext rfl)
      continuous_toFun := (continuous_inclusion _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        fun z ↦ by obtain ⟨y, hy⟩ := z.2; change z.1.1 ∈ d.A m; rw [← hy]; exact y.2 }
  let eY_cm : C(d.A m, Ysub) := ⟨eY, eY.continuous⟩
  let eY_inv_cm : C(Ysub, d.A m) := ⟨eY.symm, eY.symm.continuous⟩
  let fY : C(Ysub, Set.Icc (0 : ℝ) 1) := cur.f.comp eY_inv_cm
  obtain ⟨f', hf'⟩ := exists_continuous_Icc_restrict_eq hYsubClosed fY
  let Vset : Set (d.A (m + 1)) := Set.ofPred fun x ↦ 0 < (f' x : ℝ)
  have hVmem : Vset ∈ paracompactOpenBasis (d.A (m + 1)) :=
    mem_paracompactOpenBasis_iff_exists_pos.2 ⟨f', rfl⟩
  have hVopen : IsOpen Vset := hVmem.1
  have : ParacompactSpace Vset := paracompactSpace_of_mem_paracompactOpenBasis hVmem
  -- Restrict `v` along `Vset ↪ A (m + 1)` via `eY` + `isUniversal_openRestriction_general`!
  let iYsub := uliftSubtypeIncl Ysub
  let eY_ulift_homeo : ULift.{u + 1} (d.A m) ≃ₜ ULift.{u + 1} Ysub :=
    (Homeomorph.ulift.trans eY).trans Homeomorph.ulift.symm
  let eY_ulift : C(ULift.{u + 1} (d.A m), ULift.{u + 1} Ysub) :=
    ⟨eY_ulift_homeo, eY_ulift_homeo.continuous⟩
  have heY_comp : iYsub.comp eY_ulift = stageStepIncl d.hSeq.mono m := by ext ⟨y⟩; rfl
  let G_Ysub := (sheafDirectImage eY_ulift spaces.{u}).app (op ⦋0⦌) (d.stageSheaf m)
  have hDirY : sheafDirectImage (stageStepIncl d.hSeq.mono m) spaces.{u} =
      sheafDirectImage eY_ulift spaces.{u} ≫ sheafDirectImage iYsub spaces.{u} := by
    rw [← sheafDirectImage_comp, heY_comp]
  let vY : Edge (d.stageSheaf (m + 1)) ((sheafDirectImage iYsub spaces.{u}).app (op ⦋0⦌) G_Ysub) :=
    v.ofEq rfl (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} (d.A m)) spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
      f.app (op ⦋0⦌) (d.stageSheaf m)) hDirY)
  have hvY_univ : ∀ H : (sheavesOfSpace (ULift.{u + 1} Ysub) spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      Function.Bijective (fun g : HomotopyCategory.mk G_Ysub ⟶ HomotopyCategory.mk H ↦
        homMk vY ≫ (mapHomotopyCategory (sheafDirectImage iYsub spaces.{u})).map g) :=
    isUniversal_directImage_homeo eY_ulift_homeo iYsub
      (v.ofEq rfl (congrArg (fun p ↦ (sheafDirectImage p spaces.{u}).app (op ⦋0⦌) (d.stageSheaf m))
        heY_comp.symm))
      (fun H ↦ by
        have hEq := congrArg (fun p ↦ sheafDirectImage p spaces.{u}) heY_comp.symm
        cases heY_comp
        exact hvUniv H)
      vY rfl
  -- Restrict `vY` along the open embedding `Vset ↪ A (m + 1)`!
  let j_V := uliftSubtypeIncl Vset
  let hj_V := isOpenEmbedding_uliftSubtypeIncl hVopen
  let Y_V : Set Vset := (Subtype.val : Vset → d.A (m + 1)) ⁻¹' Ysub
  have hYV_closed : IsClosed Y_V := hYsubClosed.preimage continuous_subtype_val
  let j_YV := uliftOpenSubsetIncl Ysub Vset
  let hj_YV := isOpenEmbedding_uliftOpenSubsetIncl Ysub hVopen
  let i_V := uliftSubtypeIncl Y_V
  have hbcV := sheafDirectImage_openRestriction_baseChange_subset Ysub hVopen
  let F_V := (sheafOpenRestriction hj_V spaces.{u}).app (op ⦋0⦌) (d.stageSheaf (m + 1))
  let G_V := (sheafOpenRestriction hj_YV spaces.{u}).app (op ⦋0⦌) G_Ysub
  let v_V : Edge F_V ((sheafDirectImage i_V spaces.{u}).app (op ⦋0⦌) G_V) :=
    (vY.map (sheafOpenRestriction hj_V spaces.{u})).ofEq rfl
      (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} Ysub) spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
        f.app (op ⦋0⦌) G_Ysub) hbcV)
  have hv_V_univ := isUniversal_openRestriction_general hVopen vY hvY_univ v_V rfl
  -- Identify global sections of `G_V` with sections of `d.stageSheaf m` on `Ucur`!
  let Ucur : Opens (ULift.{u + 1} (d.A m)) :=
    ⟨ULift.down ⁻¹' cur.U, cur.hOpen.preimage continuous_uliftDown⟩
  have hGV_top : sheafValue G_V ⊤ = sheafValue (d.stageSheaf m) Ucur := by
    have h1 : sheafValue G_V ⊤ = sheafValue G_Ysub (imageOpens hj_YV ⊤) := by
      rw [← sheafEvaluation_app_zero, ← sheafEvaluation_app_zero]
      change ((sheafOpenRestriction hj_YV spaces.{u} ≫ sheafEvaluation spaces.{u} ⊤).app (op ⦋0⦌)) G_Ysub = _
      rw [sheafOpenRestriction_sheafEvaluation]
    have h2 : sheafValue G_Ysub (imageOpens hj_YV ⊤) =
        sheafValue (d.stageSheaf m) (preimageOpens eY_ulift (imageOpens hj_YV ⊤)) :=
      sheafValue_sheafDirectImage eY_ulift (d.stageSheaf m) _
    have hOpenEq : preimageOpens eY_ulift (imageOpens hj_YV ⊤) = Ucur := by
      have hfy (y : d.A m) : fY (eY y) = cur.f y := by
        change cur.f (eY.symm (eY y)) = cur.f y
        rw [eY.symm_apply_apply]
      ext ⟨y⟩
      constructor
      · rintro ⟨⟨⟨⟨z, hzV⟩, hzY⟩⟩, -, hEq⟩
        have hyz : y.1 = z.1 := congrArg (fun p : ULift.{u + 1} Ysub ↦ p.down.1.1) hEq.symm
        have hzEq : z = (eY y).1 := Subtype.ext hyz.symm
        have hyV : 0 < (f' (eY y).1 : ℝ) := hzEq ▸ hzV
        rw [hf' (eY y), hfy y] at hyV
        change y ∈ cur.U
        rw [cur.hf]
        exact hyV
      · intro hyU
        have hyPos : 0 < (f' (eY y).1 : ℝ) := by
          rw [hf' (eY y), hfy y]
          change y ∈ cur.U at hyU
          rw [cur.hf] at hyU
          exact hyU
        exact ⟨ULift.up ⟨⟨(eY y).1, hyPos⟩, (eY y).2⟩, trivial, rfl⟩
    rw [h1, h2, hOpenEq]
  let η₀ : (sheafSections G_V ⊤) _⦋0⦌ :=
    (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hGV_top.symm)).app (op ⦋0⦌) cur.sec
  -- Apply unconditional HTT Corollary 7.1.5.5 to `(Vset, Y_V, F_V, G_V, v_V)`!
  obtain ⟨R⟩ := nonempty_cellularClosedPullbackRepresentation_of_universal (X := TopCat.of Vset)
    hYV_closed F_V G_V v_V hv_V_univ
  obtain ⟨O_up, hO_pre, η_O, hη_O⟩ :=
    exists_open_section_samePathComponent_of_cellularRepresentation (X := TopCat.of Vset)
      hYV_closed R η₀
  have hO_pre' : preimageOpens i_V O_up = ⊤ := hO_pre
  -- Shrink `O_up` via `exists_paracompactOpenBasis_shrink_step`!
  let Oset : Set Vset := ULift.up ⁻¹' (O_up : Set (ULift.{u + 1} Vset))
  have hOset_open : IsOpen Oset := O_up.isOpen.preimage continuous_uliftUp
  have hYsub_O : ∀ y : Ysub, (hy : y ∈ Set.ofPred fun z : Ysub ↦ 0 < (fY z : ℝ)) →
      (⟨y.1, show 0 < (f' y.1 : ℝ) by rw [hf' y]; exact hy⟩ : Vset) ∈ Oset := by
    intro y hy
    have hMem : (ULift.up ⟨⟨y.1, show 0 < (f' y.1 : ℝ) by rw [hf' y]; exact hy⟩, y.2⟩ :
        ULift.{u + 1} Y_V) ∈ preimageOpens i_V O_up := by rw [hO_pre']; trivial
    exact hMem
  obtain ⟨U_nxt, hU_nxt_mem, hU_nxt_O, hU_nxt_preY⟩ :=
    exists_paracompactOpenBasis_shrink_step hYsubClosed fY rfl f' hf' hOset_open hYsub_O
  obtain ⟨f_nxt, hf_nxt⟩ := mem_paracompactOpenBasis_iff_exists_pos.1 hU_nxt_mem
  have hU_nxt_open : IsOpen U_nxt := hU_nxt_mem.1
  have hPreCur : (Set.inclusion (d.hSeq.mono (Nat.le_succ m))) ⁻¹' U_nxt = cur.U := by
    ext y
    have h1 : eY y ∈ (Subtype.val : Ysub → d.A (m + 1)) ⁻¹' U_nxt ↔
        eY y ∈ Set.ofPred fun z : Ysub ↦ 0 < (fY z : ℝ) :=
      Set.ext_iff.1 hU_nxt_preY (eY y)
    refine h1.trans ?_
    rw [cur.hf]
    change 0 < (cur.f (eY.symm (eY y)) : ℝ) ↔ 0 < (cur.f y : ℝ)
    rw [eY.symm_apply_apply]
  -- Restrict `η_O` to `U_nxt ⊆ Oset ⊆ Vset`!
  let U_nxt_in_V : Opens (ULift.{u + 1} Vset) :=
    ⟨ULift.down ⁻¹' ((Subtype.val : Vset → d.A (m + 1)) ⁻¹' U_nxt),
      (hU_nxt_open.preimage continuous_subtype_val).preimage continuous_uliftDown⟩
  have hU_le_O : U_nxt_in_V ≤ O_up := by
    rintro ⟨⟨x, hxV⟩⟩ hxU
    obtain ⟨_, hxO⟩ := hU_nxt_O x hxU
    exact hxO
  let Unxt : Opens (ULift.{u + 1} (d.A (m + 1))) :=
    ⟨ULift.down ⁻¹' U_nxt, hU_nxt_open.preimage continuous_uliftDown⟩
  have hImgUnxt : imageOpens hj_V U_nxt_in_V = Unxt := by
    ext ⟨x⟩
    constructor
    · rintro ⟨⟨⟨z, hzV⟩⟩, hzU, hEq⟩
      have hzx : z = x := congrArg ULift.down hEq
      exact hzx ▸ hzU
    · intro hxU
      obtain ⟨hxV, _⟩ := hU_nxt_O x hxU
      exact ⟨ULift.up ⟨x, hxV⟩, hxU, rfl⟩
  have hValF : sheafValue F_V U_nxt_in_V = sheafValue (d.stageSheaf (m + 1)) Unxt := by
    rw [← sheafEvaluation_app_zero, ← sheafEvaluation_app_zero]
    change ((sheafOpenRestriction hj_V spaces.{u} ≫ sheafEvaluation spaces.{u} U_nxt_in_V).app (op ⦋0⦌))
      (d.stageSheaf (m + 1)) = _
    rw [sheafOpenRestriction_sheafEvaluation, hImgUnxt]
  let sec_V : (sheafSections F_V U_nxt_in_V) _⦋0⦌ :=
    (spacesHom (sheafRestriction F_V hU_le_O)).hom.app (op ⦋0⦌) η_O
  let sec_nxt : (sheafSections (d.stageSheaf (m + 1)) Unxt) _⦋0⦌ :=
    (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hValF)).app (op ⦋0⦌) sec_V
  let nxt : StageExtStep d (r + 1) :=
    { U := U_nxt
      f := f_nxt
      hf := hf_nxt
      hOpen := hU_nxt_open
      sec := sec_nxt }
  refine ⟨nxt, hPreCur, ?_⟩
  intro Ucur' Unxt' hPreOpen
  -- Compare `π₀` of `v` at `Unxt` with `v_V` at `U_nxt_in_V` and `O_up`!
  have hPreU_in_V : preimageOpens i_V U_nxt_in_V = ⊤ := by
    ext ⟨⟨⟨x, hxV⟩, hxY⟩⟩
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have h1 : (⟨x, hxY⟩ : Ysub) ∈ Set.ofPred fun z : Ysub ↦ 0 < (fY z : ℝ) := by
      change 0 < (fY ⟨x, hxY⟩ : ℝ); rw [← hf' ⟨x, hxY⟩]; exact hxV
    rw [← hU_nxt_preY] at h1
    exact h1
  let H_V := (sheafDirectImage i_V spaces.{u}).app (op ⦋0⦌) G_V
  have hValH_V : sheafValue H_V U_nxt_in_V = sheafValue G_V ⊤ := by
    rw [sheafValue_sheafDirectImage, hPreU_in_V]
  have hValH_O : sheafValue H_V O_up = sheafValue G_V ⊤ := by
    rw [sheafValue_sheafDirectImage, hO_pre']
  -- Naturality of `sheafValueMap v_V` under restriction `U_nxt_in_V ≤ O_up`:
  have hResNat := mapπ₀_sheafSectionsMap_restriction v_V hU_le_O (π₀.mk η_O)
  rw [mapπ₀_mk, mapπ₀_mk, mapπ₀_mk, mapπ₀_mk] at hResNat
  -- On `H_V = (i_V)_* G_V`, restricting from `O_up` to `U_nxt_in_V` is the identity on `G_V(⊤)`!
  have hResId : (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hValH_V)).app (op ⦋0⦌)
      ((spacesHom (sheafRestriction H_V hU_le_O)).hom.app (op ⦋0⦌)
        ((spacesHom (sheafValueMap v_V O_up)).hom.app (op ⦋0⦌) η_O)) =
      (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hValH_O)).app (op ⦋0⦌)
        ((spacesHom (sheafValueMap v_V O_up)).hom.app (op ⦋0⦌) η_O) := by
    have hEdgeId : (sheafRestriction H_V hU_le_O).edge = (Edge.id (sheafValue G_V ⊤)).edge := by
      change (sheafDiagram H_V).app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE hU_le_O).op) = _
      rw [sheafDiagram_sheafDirectImage]
      let P := (preimageOpens i_V).monotone.functor.op
      have e1 : (nerveMap P).app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE hU_le_O).op) =
          ComposableArrows.mk₁ (P.map (homOfLE hU_le_O).op) := ComposableArrows.ext₁ rfl rfl rfl
      change (sheafDiagram G_V).app (op ⦋1⦌)
        ((nerveMap P).app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE hU_le_O).op)) = _
      rw [e1]
      have hTop : ∀ (A B : Opens (ULift.{u + 1} Y_V)) (g : op A ⟶ op B),
          A = ⊤ → B = ⊤ →
          (sheafDiagram G_V).app (op ⦋1⦌) (ComposableArrows.mk₁ g) =
            (Edge.id (sheafValue G_V ⊤)).edge := by
        rintro _ _ g rfl rfl
        obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
        exact congrArg Edge.edge ((congrArg (fun e ↦ Edge.map e (sheafDiagram G_V))
          (nerve.edgeMk_id (op (⊤ : Opens (ULift.{u + 1} Y_V))))).trans (Edge.map_id _ _))
      exact hTop _ _ _ hO_pre' hPreU_in_V
    have hAux : ∀ {a b c : spaces.{u} _⦋0⦌} (e : Edge a b) (h : e.edge = (Edge.id c).edge)
        (ha : a = c) (hb : b = c) (x : (spaces.vertexEquiv a).obj _⦋0⦌),
        (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hb)).app (op ⦋0⦌)
          ((spacesHom e).hom.app (op ⦋0⦌) x) =
        (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) ha)).app (op ⦋0⦌) x := by
      rintro _ _ _ e h rfl rfl x
      obtain rfl : e = Edge.id _ := Edge.ext h
      rw [spacesHom_id]; rfl
    exact hAux (sheafRestriction H_V hU_le_O) hEdgeId hValH_O hValH_V _
  -- Identify `sheafValueMap v_V U_nxt_in_V` with `sheafValueMap v Unxt` (identical 1-simplex!).
  have hEdgeEq : (sheafValueMap v_V U_nxt_in_V).edge = (sheafValueMap v Unxt).edge := by
    unfold sheafValueMap
    change ((sheafOpenRestriction hj_V spaces.{u} ≫ sheafEvaluation spaces.{u} U_nxt_in_V).app (op ⦋1⦌))
      v.edge = _
    rw [sheafOpenRestriction_sheafEvaluation, hImgUnxt]; rfl
  have hTargetVal : sheafValue ((sheafDirectImage (stageStepIncl d.hSeq.mono m) spaces.{u}).app
        (op ⦋0⦌) (d.stageSheaf m)) Unxt = sheafValue (d.stageSheaf m) Ucur := by
    rw [sheafValue_sheafDirectImage, hPreOpen]
  have hMapEq : ∀ {a b a' b' c : spaces.{u} _⦋0⦌} (e₁ : Edge a b) (e₂ : Edge a' b')
      (he : e₁.edge = e₂.edge) (ha : a = a') (hb : b = c) (hb' : b' = c)
      (x : (spaces.vertexEquiv a).obj _⦋0⦌),
      (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hb')).app (op ⦋0⦌)
        ((spacesHom e₂).hom.app (op ⦋0⦌)
          ((eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) ha)).app (op ⦋0⦌) x)) =
      (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hb)).app (op ⦋0⦌)
        ((spacesHom e₁).hom.app (op ⦋0⦌) x) := by
    rintro a b a' b' c e₁ e₂ he rfl rfl hb' x
    have hbb' : b = b' := e₁.tgt_eq.symm.trans ((congrArg (spaces.{u}.δ 0) he).trans e₂.tgt_eq)
    subst hbb'
    obtain rfl := Edge.ext he
    rfl
  have hStep1 := hMapEq (sheafValueMap v_V U_nxt_in_V) (sheafValueMap v Unxt) hEdgeEq hValF
    (hValH_V.trans hGV_top) hTargetVal sec_V
  change π₀.mk ((eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hTargetVal)).app (op ⦋0⦌)
    ((spacesHom (sheafValueMap v Unxt)).hom.app (op ⦋0⦌) sec_nxt)) = π₀.mk cur.sec
  rw [show sec_nxt = (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hValF)).app (op ⦋0⦌)
    sec_V from rfl, hStep1]
  have hSplit : (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) (hValH_V.trans hGV_top))).app
      (op ⦋0⦌) ((spacesHom (sheafValueMap v_V U_nxt_in_V)).hom.app (op ⦋0⦌) sec_V) =
      (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hGV_top)).app (op ⦋0⦌)
        ((eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hValH_V)).app (op ⦋0⦌)
          ((spacesHom (sheafValueMap v_V U_nxt_in_V)).hom.app (op ⦋0⦌) sec_V)) := by
    change _ = (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hValH_V) ≫
      eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hGV_top)).app (op ⦋0⦌) _
    rw [eqToHom_trans]
  rw [hSplit, ← mapπ₀_mk (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hGV_top)),
    ← mapπ₀_mk (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hValH_V)),
    show sec_V = (spacesHom (sheafRestriction F_V hU_le_O)).hom.app (op ⦋0⦌) η_O from rfl,
    hResNat, mapπ₀_mk, hResId]
  have hη_O' : π₀.mk ((eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hValH_O)).app (op ⦋0⦌)
      ((spacesHom (sheafValueMap v_V O_up)).hom.app (op ⦋0⦌) η_O)) = π₀.mk η₀ := hη_O
  rw [hη_O']
  dsimp only [η₀]
  rw [mapπ₀_mk]
  change π₀.mk ((eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hGV_top.symm) ≫
    eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hGV_top)).app (op ⦋0⦌) cur.sec) = π₀.mk cur.sec
  rw [eqToHom_trans, eqToHom_refl]
  rfl

set_option maxHeartbeats 1200000 in
/-- **Base case (`n = 0`) of the counit germ equivalence**: for every `ClosedTowerCounitDatum`,
every global section `η₀` of `G_n = j_n^* (q_n)` extends (up to path component) to a section of
`q(apex)` on an open neighbourhood `W` of `A_n` in `X`. -/
private theorem extendsSectionComponents (d : ClosedTowerCounitDatum.{u}) :
    d.toClosedGermDatum.ExtendsSectionComponents := by
  intro η₀
  -- Choose universal step edges `v m` for every `m : ℕ`.
  let vEdge (m : ℕ) := (d.exists_universal_stageStepEdge m).choose
  have hvComm (m : ℕ) := (d.exists_universal_stageStepEdge m).choose_spec.1
  have hvUniv (m : ℕ) := (d.exists_universal_stageStepEdge m).choose_spec.2
  -- Build the inductive sequence `step r : StageExtStep d r` starting from `(univ, const 1, η₀)`.
  have hUnivEq : (⟨ULift.down ⁻¹' (Set.univ : Set (d.A (d.n + 0))),
      isOpen_univ.preimage continuous_uliftDown⟩ : Opens (ULift.{u + 1} (d.A (d.n + 0)))) = ⊤ := by
    ext ⟨y⟩; exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
  let step0 : StageExtStep d 0 :=
    { U := Set.univ
      f := ContinuousMap.const _ ⟨1, zero_le_one, le_rfl⟩
      hf := by ext y; exact ⟨fun _ ↦ (zero_lt_one : (0 : ℝ) < 1), fun _ ↦ trivial⟩
      hOpen := isOpen_univ
      sec := (eqToHom (congrArg (fun O ↦ sheafSections (d.stageSheaf (d.n + 0)) O)
        hUnivEq.symm)).app (op ⦋0⦌) η₀ }
  let buildStep : (r : ℕ) → StageExtStep d r :=
    Nat.rec step0 fun r cur ↦
      (d.exists_next_stageExtStep r (vEdge (d.n + r)) (hvUniv (d.n + r)) cur).choose
  have hPreStep (r : ℕ) :
      (Set.inclusion (d.hSeq.mono (Nat.le_succ (d.n + r)))) ⁻¹' (buildStep (r + 1)).U =
        (buildStep r).U :=
    (d.exists_next_stageExtStep r (vEdge (d.n + r)) (hvUniv (d.n + r)) (buildStep r)).choose_spec.choose
  have hCompStep (r : ℕ) :=
    (d.exists_next_stageExtStep r (vEdge (d.n + r)) (hvUniv (d.n + r)) (buildStep r)).choose_spec.choose_spec
  -- Glue `W = ⋃ r, Subtype.val '' U_r` using `isOpen_iUnion_compatible_stageOpens`!
  obtain ⟨hWopen, hAnW, hWpre⟩ := isOpen_iUnion_compatible_stageOpens d.hSeq d.n
    (fun r ↦ (buildStep r).U) (fun r ↦ (buildStep r).hOpen) rfl hPreStep
  let W : Set d.X := ⋃ r : ℕ, (Subtype.val : d.A (d.n + r) → d.X) '' (buildStep r).U
  let W_up : Opens (ULift.{u + 1} d.X) := ⟨ULift.down ⁻¹' W, hWopen.preimage continuous_uliftDown⟩
  have hPreAn : preimageOpens (stageIncl d.A d.n) W_up = ⊤ := by
    ext ⟨y⟩
    exact ⟨fun _ ↦ trivial, fun _ ↦ hAnW y.2⟩
  -- Evaluate `d.q` at `W_up` and reindex cofinally by `r ↦ d.n + r`!
  let shiftFun : ULift.{u + 1} ℕ ⥤ ULift.{u + 1} ℕ :=
    uliftMonotoneFunctor.{u + 1} (f := fun r ↦ d.n + r) (fun _ _ h ↦ Nat.add_le_add_left h d.n)
  have hShiftCof : IsCofinal (nerveMap shiftFun) :=
    isCofinal_nerveMap_monotone_unbounded (f := fun r ↦ d.n + r)
      (fun _ _ h ↦ Nat.add_le_add_left h d.n) (fun m ↦ ⟨m, Nat.le_add_left m d.n⟩)
  let shiftOp : nerve NatTower.{u + 1} ⟶ nerve NatTower.{u + 1} := nerveMap shiftFun.op
  have hShiftOpCof : IsCofinal (opFunctor.map shiftOp) := by
    let eOp : (nerve NatTower.{u + 1}).op ≅ nerve (ULift.{u + 1} ℕ) :=
      opFunctor.mapIso (nerveOpIso (ULift.{u + 1} ℕ)) ≪≫
        opFunctorCompOpFunctorIso.app (nerve (ULift.{u + 1} ℕ))
    have hNat : opFunctor.map shiftOp ≫ eOp.hom = eOp.hom ≫ nerveMap shiftFun := by
      apply SSet.hom_ext
      rintro ⟨k⟩
      induction k using SimplexCategory.rec with | _ k
      apply ConcreteCategory.hom_ext
      intro x
      apply nerve.ext_of_isThin
      funext i
      rfl
    have hEq : opFunctor.map shiftOp = eOp.hom ≫ nerveMap shiftFun ≫ eOp.inv := by
      rw [← Category.assoc, ← hNat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hEq]
    exact (isCofinal_of_isIso _).comp (hShiftCof.comp (isCofinal_of_isIso _))
  let cW : simplicialLeftCone (nerve NatTower.{u + 1}) ⟶ spaces.{u} :=
    d.q ≫ sheafEvaluation spaces.{u} W_up
  have hcW_lim : IsLimitDiagram cW :=
    (isLimitDiagram_sheavesOfSpace_spaces_iff d.q).1 d.hLimit W_up
  let cShift : simplicialLeftCone (nerve NatTower.{u + 1}) ⟶ spaces.{u} :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ shiftOp) ≫ cW
  have hcShift_lim : IsLimitDiagram cShift :=
    (isLimitDiagram_restrict_of_cofinal_op hShiftOpCof cW).2 hcW_lim
  -- Identify vertices & edges of `cShift`.
  have hcShift_apex : cShift.app (op ⦋0⦌) (simplicialLeftConeVertex (nerve NatTower.{u + 1})) =
      sheafValue (qApex d.q) W_up := by
    have hPt : simplicialLeftConePoint.app (nerve NatTower.{u + 1}) ≫ cShift =
        simplicialLeftConePoint.app (nerve NatTower.{u + 1}) ≫ cW := by
      dsimp only [cShift]; rw [← Category.assoc]
      exact congrArg (· ≫ cW) ((joinInl_map (𝟙 (Δ[0] : SSet.{u + 1})) shiftOp).trans (Category.id_comp _))
    have h1 := congrArg SSet.yonedaEquiv hPt
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h1
    exact h1.trans (sheafEvaluation_app_zero (qApex d.q) W_up)
  have hcShift_stage (r : ℕ) :
      cShift.app (op ⦋0⦌) (leftConeBaseVertex (nerveEquiv.symm (towerStage r))) =
        sheafValue (qStage d.q (d.n + r)) W_up := by
    have hBase : simplicialLeftConeDiagram.app (nerve NatTower.{u + 1}) ≫ cShift =
        shiftOp ≫ simplicialLeftConeDiagram.app (nerve NatTower.{u + 1}) ≫ cW := by
      dsimp only [cShift]; rw [← Category.assoc]
      exact congrArg (· ≫ cW) (joinInr_map (𝟙 (Δ[0] : SSet.{u + 1})) shiftOp)
    have hApp := congrArg (fun f ↦ f.app (op ⦋0⦌) (nerveEquiv.symm (towerStage r))) hBase
    refine hApp.trans ?_
    have hSh : shiftOp.app (op ⦋0⦌) (nerveEquiv.symm (towerStage r)) =
        nerveEquiv.symm (towerStage (d.n + r)) := ComposableArrows.ext₀ rfl
    change cW.app (op ⦋0⦌) (leftConeBaseVertex (shiftOp.app (op ⦋0⦌) _)) = _
    rw [hSh]
    exact sheafEvaluation_app_zero (qStage d.q (d.n + r)) W_up
  have hcShift_step (r : ℕ) :
      (natTowerStepEdge cShift r).edge =
        (sheafValueMap (qStepEdge d.q (d.n + r)) W_up).edge := by
    have hBase : simplicialLeftConeDiagram.app (nerve NatTower.{u + 1}) ≫ cShift =
        shiftOp ≫ simplicialLeftConeDiagram.app (nerve NatTower.{u + 1}) ≫ cW := by
      dsimp only [cShift]; rw [← Category.assoc]
      exact congrArg (· ≫ cW) (joinInr_map (𝟙 (Δ[0] : SSet.{u + 1})) shiftOp)
    change (simplicialLeftConeDiagram.app _ ≫ cShift).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (natTowerStep r)) = _
    rw [hBase]
    have hSh1 : shiftOp.app (op ⦋1⦌) (ComposableArrows.mk₁ (natTowerStep r)) =
        ComposableArrows.mk₁ (natTowerStep (d.n + r)) :=
      ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
    change (simplicialLeftConeDiagram.app _ ≫ cW).app (op ⦋1⦌) (shiftOp.app (op ⦋1⦌) _) = _
    rw [hSh1]; rfl
  have hcShift_leg0 :
      (leftConeLegEdge cShift (nerveEquiv.symm (towerStage 0))).edge =
        (sheafValueMap (qLegEdge d.q d.n) W_up).edge := by
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (leftConeEdge cShift _)) = _
    rw [Equiv.symm_apply_apply]
    dsimp only [leftConeEdge, cShift, cW]
    rw [← Category.assoc, ← Category.assoc]
    have hMap : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          SSet.yonedaEquiv.symm (nerveEquiv.symm (towerStage 0))) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ shiftOp) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          SSet.yonedaEquiv.symm (nerveEquiv.symm (towerStage d.n))) := by
      rw [← Functor.map_comp]
      apply congrArg simplicialJoinBifunctor.map
      refine Prod.ext (Category.id_comp _) ?_
      change SSet.yonedaEquiv.symm (nerveEquiv.symm (towerStage 0) : (nerve NatTower.{u + 1}) _⦋0⦌) ≫
          shiftOp =
        SSet.yonedaEquiv.symm (nerveEquiv.symm (towerStage d.n) : (nerve NatTower.{u + 1}) _⦋0⦌)
      rw [SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl)
    rw [Category.assoc (simplicialJoinStdIso 0 0).inv, hMap]
    change _ = SSet.yonedaEquiv.symm
      (((sheafEvaluation spaces.{u} W_up).app (op ⦋1⦌)) (qLegEdge d.q d.n).edge)
    rw [← SSet.yonedaEquiv_symm_comp, ← Category.assoc]
    congr 1
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  -- Build the compatible sequence `γ r` in `π₀ (cShift r)` from `(buildStep r).sec`!
  let Ur_open (r : ℕ) : Opens (ULift.{u + 1} (d.A (d.n + r))) :=
    ⟨ULift.down ⁻¹' (buildStep r).U, (buildStep r).hOpen.preimage continuous_uliftDown⟩
  have hPreW (r : ℕ) : preimageOpens (stageIncl d.A (d.n + r)) W_up = Ur_open r := by
    ext ⟨y⟩
    change (Subtype.val : d.A (d.n + r) → d.X) y ∈ W ↔ y ∈ (buildStep r).U
    rw [← hWpre r]; rfl
  have hUnitValIso (r : ℕ) :
      IsIso (homMk (sheafValueMap (d.unitEdge (d.n + r)) W_up)) := by
    have : IsIso (homMk (d.unitEdge (d.n + r))) := d.hStageUnitIso (d.n + r)
    exact (isIso_homMk_iff_forall_isIso_sheafValueMap.1 this) W_up
  let unitW_iso (r : ℕ) :
      HomotopyCategory.mk (cShift.app (op ⦋0⦌) (leftConeBaseVertex (nerveEquiv.symm (towerStage r)))) ≅
        HomotopyCategory.mk (sheafValue (d.stageSheaf (d.n + r)) (Ur_open r)) :=
    have := hUnitValIso r
    eqToIso (congrArg HomotopyCategory.mk (hcShift_stage r)) ≪≫
      asIso (homMk (sheafValueMap (d.unitEdge (d.n + r)) W_up)) ≪≫
      eqToIso (congrArg HomotopyCategory.mk
        ((sheafValue_sheafDirectImage (stageIncl d.A (d.n + r)) (d.stageSheaf (d.n + r)) W_up).trans
          (congrArg (sheafValue (d.stageSheaf (d.n + r))) (hPreW r))))
  let γ (r : ℕ) : π₀ ((spaces.vertexEquiv
      (cShift.app (op ⦋0⦌) (leftConeBaseVertex (nerveEquiv.symm (towerStage r))))).obj) :=
    spacesπ₀.map (unitW_iso r).inv (π₀.mk (buildStep r).sec)
  have hγ (r : ℕ) : spacesπ₀.map (homMk (natTowerStepEdge cShift r)) (γ (r + 1)) = γ r := by
    -- Push `hvComm (d.n + r)` through `sheafEvaluation spaces.{u} W_up` and `spacesπ₀`!
    let evW := sheafEvaluation spaces.{u} W_up
    have hCommW := congrArg (mapHomotopyCategory evW).map (hvComm (d.n + r))
    simp only [Functor.map_comp, eqToHom_map] at hCommW
    have hEdgeH : ∀ {a b a' b' : spaces.{u} _⦋0⦌} (ha : a = a') (hb : b = b')
        (e₁ : Edge a b) (e₂ : Edge a' b'), e₁.edge = e₂.edge →
        homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ ≫
          eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
      rintro _ _ _ _ rfl rfl e₁ e₂ he; obtain rfl := Edge.ext he; simp
    have hEvMap (F G : (sheavesOfSpace (ULift.{u + 1} d.X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
        (e : Edge F G) :
        (mapHomotopyCategory evW).map (homMk e) =
          eqToHom (congrArg HomotopyCategory.mk (sheafEvaluation_app_zero F W_up)) ≫
            homMk (sheafValueMap e W_up) ≫
            eqToHom (congrArg HomotopyCategory.mk (sheafEvaluation_app_zero G W_up).symm) := by
      rw [mapHomotopyCategory_map_homMk]
      exact hEdgeH (sheafEvaluation_app_zero F W_up) (sheafEvaluation_app_zero G W_up)
        (e.map evW) (sheafValueMap e W_up) rfl
    have hEvV : (mapHomotopyCategory evW).map
        ((mapHomotopyCategory (sheafDirectImage (stageIncl d.A (d.n + r + 1)) spaces.{u})).map
          (homMk (vEdge (d.n + r)))) =
        eqToHom (congrArg HomotopyCategory.mk
          ((sheafEvaluation_app_zero _ W_up).trans
            ((sheafValue_sheafDirectImage (stageIncl d.A (d.n + r + 1)) _ W_up).trans
              (congrArg (sheafValue _) (hPreW (r + 1)))))) ≫
        homMk (sheafValueMap (vEdge (d.n + r)) (Ur_open (r + 1))) ≫
        eqToHom (congrArg HomotopyCategory.mk
          ((sheafEvaluation_app_zero _ W_up).trans
            ((sheafValue_sheafDirectImage (stageIncl d.A (d.n + r + 1)) _ W_up).trans
              (congrArg (sheafValue _) (hPreW (r + 1))))).symm) := by
      rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
      refine hEdgeH
        ((sheafEvaluation_app_zero _ W_up).trans
          ((sheafValue_sheafDirectImage (stageIncl d.A (d.n + r + 1)) _ W_up).trans
            (congrArg (sheafValue _) (hPreW (r + 1)))))
        ((sheafEvaluation_app_zero _ W_up).trans
          ((sheafValue_sheafDirectImage (stageIncl d.A (d.n + r + 1)) _ W_up).trans
            (congrArg (sheafValue _) (hPreW (r + 1)))))
        _ _ ?_
      change ((sheafDirectImage (stageIncl d.A (d.n + r + 1)) spaces.{u} ≫ evW).app (op ⦋1⦌))
        (vEdge (d.n + r)).edge = _
      rw [sheafDirectImage_sheafEvaluation]
      change ((sheafEvaluation spaces.{u} (preimageOpens (stageIncl d.A (d.n + (r + 1))) W_up)).app
        (op ⦋1⦌)) (vEdge (d.n + r)).edge = _
      rw [hPreW (r + 1)]; rfl
    have hStepEq : homMk (natTowerStepEdge cShift r) =
        eqToHom (congrArg HomotopyCategory.mk (hcShift_stage (r + 1))) ≫
          homMk (sheafValueMap (qStepEdge d.q (d.n + r)) W_up) ≫
          eqToHom (congrArg HomotopyCategory.mk (hcShift_stage r).symm) :=
      hEdgeH (hcShift_stage (r + 1)) (hcShift_stage r) _ _ (hcShift_step r)
    -- Apply `spacesπ₀.map (unitW_iso r).hom` to both sides of `hγ r`!
    suffices hPush : spacesπ₀.map (unitW_iso r).hom
        (spacesπ₀.map (homMk (natTowerStepEdge cShift r)) (γ (r + 1))) =
        π₀.mk (buildStep r).sec by
      have h1 := congrArg (spacesπ₀.map (unitW_iso r).inv) hPush
      change (spacesπ₀.map (unitW_iso r).hom ≫ spacesπ₀.map (unitW_iso r).inv) _ = _ at h1
      rw [← Functor.map_comp, Iso.hom_inv_id, spacesπ₀.map_id] at h1
      exact h1
    dsimp only [γ]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp]
    have hPreOpen : preimageOpens (stageStepIncl d.hSeq.mono (d.n + r)) (Ur_open (r + 1)) =
        Ur_open r := by
      ext ⟨y⟩
      change Set.inclusion (d.hSeq.mono (Nat.le_succ (d.n + r))) y ∈ (buildStep (r + 1)).U ↔
        y ∈ (buildStep r).U
      rw [← hPreStep r]; rfl
    have hPreW_succ : preimageOpens (stageIncl d.A (d.n + r + 1)) W_up = Ur_open (r + 1) :=
      hPreW (r + 1)
    have hValStep : sheafValue ((sheafDirectImage (stageIncl d.A (d.n + r + 1)) spaces.{u}).app
          (op ⦋0⦌) ((sheafDirectImage (stageStepIncl d.hSeq.mono (d.n + r)) spaces.{u}).app
            (op ⦋0⦌) (d.stageSheaf (d.n + r)))) W_up =
        sheafValue ((sheafDirectImage (stageStepIncl d.hSeq.mono (d.n + r)) spaces.{u}).app
          (op ⦋0⦌) (d.stageSheaf (d.n + r))) (Ur_open (r + 1)) :=
      (sheafValue_sheafDirectImage (stageIncl d.A (d.n + r + 1)) _ W_up).trans
        (congrArg (sheafValue _) hPreW_succ)
    have hValSrc : sheafValue ((sheafDirectImage (stageIncl d.A (d.n + r + 1)) spaces.{u}).app
          (op ⦋0⦌) (d.stageSheaf (d.n + r + 1))) W_up =
        sheafValue (d.stageSheaf (d.n + r + 1)) (Ur_open (r + 1)) :=
      (sheafValue_sheafDirectImage (stageIncl d.A (d.n + r + 1)) _ W_up).trans
        (congrArg (sheafValue _) hPreW_succ)
    have hCompIncl : (stageIncl d.A (d.n + r + 1)).comp (stageStepIncl d.hSeq.mono (d.n + r)) =
        stageIncl d.A (d.n + r) := ContinuousMap.ext fun _ ↦ rfl
    have hDirCompEq : sheafDirectImage (stageStepIncl d.hSeq.mono (d.n + r)) spaces.{u} ≫
        sheafDirectImage (stageIncl d.A (d.n + r + 1)) spaces.{u} =
        sheafDirectImage (stageIncl d.A (d.n + r)) spaces.{u} :=
      (sheafDirectImage_comp _ spaces.{u} _).symm.trans
        (congrArg (fun p ↦ sheafDirectImage p spaces.{u}) hCompIncl)
    have hAppComp : ∀ {A B C : SSet.{u + 1}} (f : A ⟶ B) (g : B ⟶ C) (x : A _⦋0⦌),
        (f ≫ g).app (op ⦋0⦌) x = g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) := fun _ _ _ ↦ rfl
    have hValDirEq : sheafValue ((sheafDirectImage (stageIncl d.A (d.n + r + 1)) spaces.{u}).app
          (op ⦋0⦌) ((sheafDirectImage (stageStepIncl d.hSeq.mono (d.n + r)) spaces.{u}).app
            (op ⦋0⦌) (d.stageSheaf (d.n + r)))) W_up =
        sheafValue ((sheafDirectImage (stageIncl d.A (d.n + r)) spaces.{u}).app
          (op ⦋0⦌) (d.stageSheaf (d.n + r))) W_up :=
      (congrArg (fun z ↦ sheafValue z W_up)
        (hAppComp (sheafDirectImage (stageStepIncl d.hSeq.mono (d.n + r)) spaces.{u})
          (sheafDirectImage (stageIncl d.A (d.n + r + 1)) spaces.{u}) (d.stageSheaf (d.n + r))).symm).trans
        (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} (d.A (d.n + r))) spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
          sheafValue (f.app (op ⦋0⦌) (d.stageSheaf (d.n + r))) W_up) hDirCompEq)
    have hCommW' : homMk (sheafValueMap (d.unitEdge (d.n + r + 1)) W_up) ≫
        eqToHom (congrArg HomotopyCategory.mk hValSrc) ≫
        homMk (sheafValueMap (vEdge (d.n + r)) (Ur_open (r + 1))) ≫
        eqToHom (congrArg HomotopyCategory.mk (hValStep.symm.trans hValDirEq)) =
        homMk (sheafValueMap (qStepEdge d.q (d.n + r)) W_up) ≫
          homMk (sheafValueMap (d.unitEdge (d.n + r)) W_up) := by
      have hCancelStep : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ D₁ E₁ E₂ F₁ F₂ : spaces.{u}.HomotopyCategory}
          {ha : A₁ = A₂} {hb' : B₂ = B₁} {he : E₁ = E₂} {he' : E₂ = E₁} {hf' : F₂ = F₁}
          {h1 : B₁ = C₂} {h2 : C₁ = D₁} {hdf : D₁ = F₁}
          {u₁ : A₂ ⟶ B₂} {u₂ : C₂ ⟶ C₁} {g₁ : A₂ ⟶ E₂} {g₂ : E₂ ⟶ F₂}
          (hbc : B₂ = C₂) (hd' : C₁ = F₂),
          (eqToHom ha ≫ u₁ ≫ eqToHom hb') ≫ (eqToHom h1 ≫ u₂ ≫ eqToHom h2) ≫ eqToHom hdf =
            (eqToHom ha ≫ g₁ ≫ eqToHom he') ≫ (eqToHom he ≫ g₂ ≫ eqToHom hf') →
          u₁ ≫ eqToHom hbc ≫ u₂ ≫ eqToHom hd' = g₁ ≫ g₂ := by
        rintro _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl _ rfl rfl rfl rfl u₁ u₂ g₁ g₂ _ _ hEq
        simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hEq
      rw [hEvMap, hEvMap, hEvMap, hEvV] at hCommW
      exact hCancelStep _ _ hCommW
    have hSq : (unitW_iso (r + 1)).inv ≫ homMk (natTowerStepEdge cShift r) ≫ (unitW_iso r).hom =
        homMk (sheafValueMap (vEdge (d.n + r)) (Ur_open (r + 1))) ≫
          eqToHom (congrArg HomotopyCategory.mk
            ((sheafValue_sheafDirectImage (stageStepIncl d.hSeq.mono (d.n + r)) _ _).trans
              (congrArg (sheafValue _) hPreOpen))) := by
      rw [Iso.inv_comp_eq, hStepEq]
      dsimp only [unitW_iso]
      simp only [Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (homMk (sheafValueMap (qStepEdge d.q (d.n + r)) W_up)), ← hCommW']
      simp only [Category.assoc, eqToHom_trans]
      rfl
    rw [hSq, Functor.map_comp, ConcreteCategory.comp_apply]
    have hπ := spacesπ₀_map_homMk (sheafValueMap (vEdge (d.n + r)) (Ur_open (r + 1)))
    change spacesπ₀.map (eqToHom _)
      (spacesπ₀.map (homMk (sheafValueMap (vEdge (d.n + r)) (Ur_open (r + 1))))
        (π₀.mk (buildStep (r + 1)).sec)) = _
    rw [hπ, mapπ₀_mk]
    have hEqAction : ∀ {a b : spaces.{u} _⦋0⦌} (h : a = b) (x : (spaces.vertexEquiv a).obj _⦋0⦌),
        spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk h)) (π₀.mk x) =
          π₀.mk ((eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) h)).app (op ⦋0⦌) x) := by
      rintro _ _ rfl x; simp
    rw [hEqAction ((sheafValue_sheafDirectImage (stageStepIncl d.hSeq.mono (d.n + r)) _ _).trans
      (congrArg (sheafValue _) hPreOpen))]
    exact hCompStep r
  -- Lift `γ` to a vertex `η` of `cShift (apex) = sheafValue (qApex d.q) W_up`!
  obtain ⟨vLift, hvLift⟩ := exists_vertex_of_isLimitDiagram_natTower_spaces cShift hcShift_lim γ hγ
  let η : (sheafSections (qApex d.q) W_up) _⦋0⦌ :=
    (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hcShift_apex)).app (op ⦋0⦌) vLift
  refine ⟨W_up, hPreAn, η, ?_⟩
  -- Check `π₀` of `(d.counitEdge d.n)` at `W_up` applied to `η` equals `π₀.mk η₀`!
  have hv0 := hvLift 0
  have hPush0 := congrArg (spacesπ₀.map (unitW_iso 0).hom) hv0
  have hInv0 : spacesπ₀.map (unitW_iso 0).hom (γ 0) = π₀.mk (buildStep 0).sec := by
    dsimp only [γ]
    change (spacesπ₀.map (unitW_iso 0).inv ≫ spacesπ₀.map (unitW_iso 0).hom) _ = _
    rw [← Functor.map_comp, Iso.inv_hom_id, spacesπ₀.map_id]; rfl
  rw [hInv0] at hPush0
  -- Identify `leftConeLegEdge cShift 0 ≫ unitW_iso 0` with `sheafValueMap (d.counitEdge d.n) W_up`!
  let evW := sheafEvaluation spaces.{u} W_up
  have hCounitW := congrArg (mapHomotopyCategory evW).map (d.homMk_counitEdge d.n)
  rw [Functor.map_comp] at hCounitW
  have hEdgeH : ∀ {a b a' b' : spaces.{u} _⦋0⦌} (ha : a = a') (hb : b = b')
      (e₁ : Edge a b) (e₂ : Edge a' b'), e₁.edge = e₂.edge →
      homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ ≫
        eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
    rintro _ _ _ _ rfl rfl e₁ e₂ he; obtain rfl := Edge.ext he; simp
  have hLeg0Eq : homMk (leftConeLegEdge cShift (nerveEquiv.symm (towerStage 0))) =
      eqToHom (congrArg HomotopyCategory.mk hcShift_apex) ≫
        homMk (sheafValueMap (qLegEdge d.q d.n) W_up) ≫
        eqToHom (congrArg HomotopyCategory.mk (hcShift_stage 0).symm) :=
    hEdgeH hcShift_apex (hcShift_stage 0) _ _ hcShift_leg0
  have hComp0 : homMk (leftConeLegEdge cShift (nerveEquiv.symm (towerStage 0))) ≫
      (unitW_iso 0).hom ≫ eqToHom (congrArg HomotopyCategory.mk
        (congrArg (sheafValue (d.stageSheaf d.n)) hUnivEq)) =
      eqToHom (congrArg HomotopyCategory.mk hcShift_apex) ≫
        homMk (sheafValueMap (d.counitEdge d.n) W_up) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (by rw [sheafValue_sheafDirectImage, hPreAn])) := by
    rw [hLeg0Eq]
    dsimp only [unitW_iso]
    simp only [Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
    have hEvMap' (F G : (sheavesOfSpace (ULift.{u + 1} d.X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
        (e : Edge F G) :
        (mapHomotopyCategory evW).map (homMk e) =
          eqToHom (congrArg HomotopyCategory.mk (sheafEvaluation_app_zero F W_up)) ≫
            homMk (sheafValueMap e W_up) ≫
            eqToHom (congrArg HomotopyCategory.mk (sheafEvaluation_app_zero G W_up).symm) := by
      rw [mapHomotopyCategory_map_homMk]
      exact hEdgeH (sheafEvaluation_app_zero F W_up) (sheafEvaluation_app_zero G W_up)
        (e.map evW) (sheafValueMap e W_up) rfl
    have hCounitW' : homMk (sheafValueMap (d.counitEdge d.n) W_up) =
        homMk (sheafValueMap (qLegEdge d.q d.n) W_up) ≫
          homMk (sheafValueMap (d.unitEdge d.n) W_up) := by
      rw [hEvMap', hEvMap', hEvMap'] at hCounitW
      have hCancel := congrArg (fun φ ↦
        eqToHom (congrArg HomotopyCategory.mk (sheafEvaluation_app_zero _ W_up).symm) ≫
          φ ≫ eqToHom (congrArg HomotopyCategory.mk (sheafEvaluation_app_zero _ W_up))) hCounitW
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using hCancel
    rw [← Category.assoc (homMk (sheafValueMap (qLegEdge d.q d.n) W_up))]
    change eqToHom (congrArg HomotopyCategory.mk hcShift_apex) ≫
      (homMk (sheafValueMap (qLegEdge d.q d.n) W_up) ≫
        homMk (sheafValueMap (d.unitEdge d.n) W_up)) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (((sheafValue_sheafDirectImage (stageIncl d.A d.n) (d.stageSheaf d.n) W_up).trans
          (congrArg (sheafValue (d.stageSheaf d.n)) (hPreW 0))).trans
          (congrArg (sheafValue (d.stageSheaf d.n)) hUnivEq))) = _
    rw [← hCounitW']
  have hAct0 := congrArg (fun φ ↦ spacesπ₀.map φ (π₀.mk vLift)) hComp0
  have hEqAct : ∀ {a b : spaces.{u} _⦋0⦌} (h : a = b) (x : (spaces.vertexEquiv a).obj _⦋0⦌),
      spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk h)) (π₀.mk x) =
        π₀.mk ((eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) h)).app (op ⦋0⦌) x) := by
    rintro _ _ rfl x; simp
  simp only [Functor.map_comp, ConcreteCategory.comp_apply] at hAct0
  rw [hPush0, hEqAct hcShift_apex vLift, spacesπ₀_map_homMk, mapπ₀_mk] at hAct0
  have hActL := hEqAct (congrArg (sheafValue (d.stageSheaf d.n)) hUnivEq) (buildStep 0).sec
  have hActR := hEqAct (by rw [sheafValue_sheafDirectImage, hPreAn])
    ((spacesHom (sheafValueMap (d.counitEdge d.n) W_up)).hom.app (op ⦋0⦌) η)
  have hActFinal : π₀.mk ((eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj)
      (congrArg (sheafValue (d.stageSheaf d.n)) hUnivEq))).app (op ⦋0⦌) (buildStep 0).sec) =
      π₀.mk ((eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj)
        (by rw [sheafValue_sheafDirectImage, hPreAn]))).app (op ⦋0⦌)
        ((spacesHom (sheafValueMap (d.counitEdge d.n) W_up)).hom.app (op ⦋0⦌) η)) :=
    hActL.symm.trans (hAct0.trans hActR)
  have hStep0Sec : (eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj)
      (congrArg (sheafValue (d.stageSheaf d.n)) hUnivEq))).app (op ⦋0⦌) (buildStep 0).sec = η₀ := by
    change (eqToHom (congrArg (fun O ↦ sheafSections (d.stageSheaf (d.n + 0)) O) hUnivEq.symm) ≫
      eqToHom (congrArg (fun O ↦ sheafSections (d.stageSheaf (d.n + 0)) O) hUnivEq)).app (op ⦋0⦌) η₀ = η₀
    rw [eqToHom_trans, eqToHom_refl]; rfl
  rw [hStep0Sec] at hActFinal
  exact hActFinal.symm

/-- Canonical left-cone isomorphism `N(OrdinaryLeftCone I) ≅ (N I)◁`. -/
private def ordinaryLeftConeIsoLocal (I : Type v) [SmallCategory I] :
    nerve (OrdinaryLeftCone I) ≅ simplicialLeftCone (nerve I) :=
  nerveJoinIso (ULift.{v} (Fin 1)) I ≪≫
    simplicialJoinBifunctor.mapIso ((stdSimplex.isoNerve 0).symm.prod (Iso.refl (nerve I)))

/-- Retraction cylinder `OrdinaryLeftCone I × ULift (Fin 2) ⥤ OrdinaryLeftCone I` sending
`(x, 0) ↦ apex` and `(x, 1) ↦ x`. -/
private def ordinaryLeftConeFromApexFunctor (I : Type v) [SmallCategory I] :
    OrdinaryLeftCone I × ULift.{v} (Fin 2) ⥤ OrdinaryLeftCone I where
  obj p := match p.2.down with
    | ⟨0, _⟩ => OrdinaryLeftCone.apex I
    | ⟨1, _⟩ => p.1
  map {p q} f := match p, q, f with
    | ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, _ => 𝟙 (OrdinaryLeftCone.apex I)
    | ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨y, ⟨⟨1, _⟩⟩⟩, _ => (OrdinaryLeftCone.apexIsInitial I).to y
    | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, f =>
      False.elim (Nat.not_succ_le_zero 0 (ULift.up_le.1 (leOfHom f.2)))
    | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, f => f.1
  map_id p := match p with
    | ⟨_, ⟨⟨0, _⟩⟩⟩ => rfl
    | ⟨_, ⟨⟨1, _⟩⟩⟩ => rfl
  map_comp {p q r} f g := match p, q, r, f, g with
    | ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, _, _ => (Category.id_comp _).symm
    | ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, _, _ => (Category.id_comp _).symm
    | ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, _, g =>
      False.elim (Nat.not_succ_le_zero 0 (ULift.up_le.1 (leOfHom g.2)))
    | ⟨_, ⟨⟨0, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, _, _ => (OrdinaryLeftCone.apexIsInitial I).hom_ext _ _
    | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, _, f, _ =>
      False.elim (Nat.not_succ_le_zero 0 (ULift.up_le.1 (leOfHom f.2)))
    | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨0, _⟩⟩⟩, _, g =>
      False.elim (Nat.not_succ_le_zero 0 (ULift.up_le.1 (leOfHom g.2)))
    | ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, ⟨_, ⟨⟨1, _⟩⟩⟩, _, _ => rfl

/-- The cylinder `simplicialLeftCone (nerve I) ⊗ Δ[1] ⟶ simplicialLeftCone (nerve I)`
from the constant-apex cone to the identity, fixing the apex constantly. -/
private def leftConeFromApexCyl (I : Type v) [SmallCategory I] :
    simplicialLeftCone (nerve I) ⊗ (Δ[1] : SSet.{v}) ⟶ simplicialLeftCone (nerve I) :=
  ((ordinaryLeftConeIsoLocal I).inv ⊗ₘ (stdSimplex.isoNerve 1).hom) ≫
    (nerveProdIso (OrdinaryLeftCone I) (ULift.{v} (Fin 2))).inv ≫
    nerveMap (ordinaryLeftConeFromApexFunctor I) ≫
    (ordinaryLeftConeIsoLocal I).hom

private theorem ordinaryLeftConeIsoLocal_apex (I : Type v) [SmallCategory I] :
    (ordinaryLeftConeIsoLocal I).hom.app (op ⦋0⦌) (nerveEquiv.symm (OrdinaryLeftCone.apex I)) =
      simplicialLeftConeVertex (nerve I) := by
  have h1 : nervePoint (OrdinaryLeftCone.apex I) ≫ (ordinaryLeftConeIsoLocal I).hom =
      simplicialLeftConePoint.app (nerve I) := by
    dsimp only [ordinaryLeftConeIsoLocal]
    rw [Iso.trans_hom]
    have hInl : nerveMap (Join.inclLeft (ULift.{v} (Fin 1)) I) ≫
        (nerveJoinIso (ULift.{v} (Fin 1)) I).hom =
        simplicialJoinInl (nerve (ULift.{v} (Fin 1))) (nerve I) := by
      rw [← nerveJoinIso_inl, Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl
    have hPt : nervePoint (OrdinaryLeftCone.apex I) =
        (stdSimplex.isoNerve 0).hom ≫ nerveMap (Join.inclLeft (ULift.{v} (Fin 1)) I) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      apply ComposableArrows.ext₀; rfl
    rw [hPt, Category.assoc, ← Category.assoc (nerveMap _), hInl]
    have hNat := joinInl_map (stdSimplex.isoNerve.{v} 0).inv (𝟙 (nerve I))
    change (stdSimplex.isoNerve 0).hom ≫
      (simplicialJoinInl (nerve (ULift.{v} (Fin 1))) (nerve I) ≫
        simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).inv ×ₘ 𝟙 (nerve I))) = _
    rw [hNat, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    rfl
  have h2 := congrArg SSet.yonedaEquiv h1
  rw [SSet.yonedaEquiv_comp] at h2
  exact h2

private def ordinaryLeftConeIncl0 (I : Type v) [SmallCategory I] :
    OrdinaryLeftCone I ⥤ OrdinaryLeftCone I × ULift.{v} (Fin 2) where
  obj x := (x, ULift.up 0)
  map f := (f, 𝟙 _)

private def ordinaryLeftConeIncl1 (I : Type v) [SmallCategory I] :
    OrdinaryLeftCone I ⥤ OrdinaryLeftCone I × ULift.{v} (Fin 2) where
  obj x := (x, ULift.up 1)
  map f := (f, 𝟙 _)

private def ordinaryLeftConeApexIncl (I : Type v) [SmallCategory I] :
    ULift.{v} (Fin 2) ⥤ OrdinaryLeftCone I × ULift.{v} (Fin 2) where
  obj i := (OrdinaryLeftCone.apex I, i)
  map h := (𝟙 _, h)

private theorem nerveMap_prod_lift {A B C : Type v} [SmallCategory A] [SmallCategory B]
    [SmallCategory C] (F : A ⥤ B × C) :
    nerveMap F ≫ (nerveProdIso B C).hom =
      lift (nerveMap (F ⋙ CategoryTheory.Prod.fst B C))
        (nerveMap (F ⋙ CategoryTheory.Prod.snd B C)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  · rw [Category.assoc, lift_snd]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

private theorem ι₀_leftConeFromApexCyl (I : Type v) [SmallCategory I] :
    SSet.ι₀ ≫ leftConeFromApexCyl I = SSet.const (simplicialLeftConeVertex (nerve I)) := by
  dsimp only [leftConeFromApexCyl]
  have h0 : SSet.ι₀ ≫ ((ordinaryLeftConeIsoLocal I).inv ⊗ₘ (stdSimplex.isoNerve 1).hom) =
      (ordinaryLeftConeIsoLocal I).inv ≫ nerveMap (ordinaryLeftConeIncl0 I) ≫
        (nerveProdIso (OrdinaryLeftCone I) (ULift.{v} (Fin 2))).hom := by
    rw [nerveMap_prod_lift]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, SSet.ι₀, lift_fst_assoc, Category.id_comp,
        Category.assoc, lift_fst]
      have hId : nerveMap (ordinaryLeftConeIncl0 I ⋙ CategoryTheory.Prod.fst _ _) = 𝟙 _ := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
      rw [hId, Category.comp_id]
    · rw [Category.assoc, tensorHom_snd, SSet.ι₀, lift_snd_assoc, Category.assoc, lift_snd]
      apply SSet.hom_ext; rintro ⟨d⟩; induction d using SimplexCategory.rec with | _ d
      apply ConcreteCategory.hom_ext; intro x; apply nerve.ext_of_isThin; funext k; rfl
  rw [← Category.assoc, h0, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  have hComp : nerveMap (ordinaryLeftConeIncl0 I) ≫ nerveMap (ordinaryLeftConeFromApexFunctor I) =
      SSet.const (nerveEquiv.symm (OrdinaryLeftCone.apex I)) := by
    apply SSet.hom_ext; rintro ⟨d⟩; induction d using SimplexCategory.rec with | _ d
    apply ConcreteCategory.hom_ext; intro x
    apply CategoryTheory.Functor.ext (fun _ ↦ rfl)
  rw [← Category.assoc (nerveMap _), hComp, SSet.const_comp, SSet.comp_const,
    ordinaryLeftConeIsoLocal_apex]

private theorem ι₁_leftConeFromApexCyl (I : Type v) [SmallCategory I] :
    SSet.ι₁ ≫ leftConeFromApexCyl I = 𝟙 (simplicialLeftCone (nerve I)) := by
  dsimp only [leftConeFromApexCyl]
  have h1 : SSet.ι₁ ≫ ((ordinaryLeftConeIsoLocal I).inv ⊗ₘ (stdSimplex.isoNerve 1).hom) =
      (ordinaryLeftConeIsoLocal I).inv ≫ nerveMap (ordinaryLeftConeIncl1 I) ≫
        (nerveProdIso (OrdinaryLeftCone I) (ULift.{v} (Fin 2))).hom := by
    rw [nerveMap_prod_lift]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, SSet.ι₁, lift_fst_assoc, Category.id_comp,
        Category.assoc, lift_fst]
      have hId : nerveMap (ordinaryLeftConeIncl1 I ⋙ CategoryTheory.Prod.fst _ _) = 𝟙 _ := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
      rw [hId, Category.comp_id]
    · rw [Category.assoc, tensorHom_snd, SSet.ι₁, lift_snd_assoc, Category.assoc, lift_snd]
      apply SSet.hom_ext; rintro ⟨d⟩; induction d using SimplexCategory.rec with | _ d
      apply ConcreteCategory.hom_ext; intro x; apply nerve.ext_of_isThin; funext k; rfl
  rw [← Category.assoc, h1, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  have hComp : nerveMap (ordinaryLeftConeIncl1 I) ≫ nerveMap (ordinaryLeftConeFromApexFunctor I) =
      𝟙 (nerve (OrdinaryLeftCone I)) := by
    apply SSet.hom_ext; rintro ⟨d⟩; induction d using SimplexCategory.rec with | _ d
    apply ConcreteCategory.hom_ext; intro x
    apply CategoryTheory.Functor.ext (fun _ ↦ rfl)
  rw [← Category.assoc (nerveMap _), hComp, Category.id_comp, Iso.inv_hom_id]

private theorem apex_leftConeFromApexCyl (I : Type v) [SmallCategory I] :
    lift (SSet.const (simplicialLeftConeVertex (nerve I))) (𝟙 (Δ[1] : SSet.{v})) ≫
      leftConeFromApexCyl I = SSet.const (simplicialLeftConeVertex (nerve I)) := by
  dsimp only [leftConeFromApexCyl]
  have hA : lift (SSet.const (simplicialLeftConeVertex (nerve I))) (𝟙 (Δ[1] : SSet.{v})) ≫
      ((ordinaryLeftConeIsoLocal I).inv ⊗ₘ (stdSimplex.isoNerve 1).hom) =
      (stdSimplex.isoNerve 1).hom ≫ nerveMap (ordinaryLeftConeApexIncl I) ≫
        (nerveProdIso (OrdinaryLeftCone I) (ULift.{v} (Fin 2))).hom := by
    rw [nerveMap_prod_lift]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, Category.assoc, lift_fst, SSet.const_comp]
      have hInvApex : (ordinaryLeftConeIsoLocal I).inv.app (op ⦋0⦌) (simplicialLeftConeVertex (nerve I)) =
          nerveEquiv.symm (OrdinaryLeftCone.apex I) := by
        rw [← ordinaryLeftConeIsoLocal_apex]
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (ordinaryLeftConeIsoLocal I).hom_inv_id (op ⦋0⦌)) _
      rw [hInvApex]
      apply SSet.hom_ext; rintro ⟨d⟩; induction d using SimplexCategory.rec with | _ d
      apply ConcreteCategory.hom_ext; intro x
      apply CategoryTheory.Functor.ext (fun _ ↦ rfl)
    · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, Category.id_comp, Category.assoc, lift_snd]
      have hId : nerveMap (ordinaryLeftConeApexIncl I ⋙ CategoryTheory.Prod.snd _ _) = 𝟙 _ := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
      rw [hId, Category.comp_id]
  rw [← Category.assoc, hA, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  have hComp : nerveMap (ordinaryLeftConeApexIncl I) ≫ nerveMap (ordinaryLeftConeFromApexFunctor I) =
      SSet.const (nerveEquiv.symm (OrdinaryLeftCone.apex I)) := by
    have hCompMap : nerveMap (ordinaryLeftConeApexIncl I) ≫ nerveMap (ordinaryLeftConeFromApexFunctor I) =
        nerveMap (ordinaryLeftConeApexIncl I ⋙ ordinaryLeftConeFromApexFunctor I) := rfl
    rw [hCompMap]
    have hF : ordinaryLeftConeApexIncl I ⋙ ordinaryLeftConeFromApexFunctor I =
        (CategoryTheory.Functor.const (ULift.{v} (Fin 2))).obj (OrdinaryLeftCone.apex I) := by
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j _ ↦ ?_)
      · rcases i with ⟨i⟩; fin_cases i <;> rfl
      · rcases i with ⟨i⟩; rcases j with ⟨j⟩
        fin_cases i <;> fin_cases j <;> exact (OrdinaryLeftCone.apexIsInitial I).hom_ext _ _
    rw [hF]
    apply SSet.hom_ext; rintro ⟨d⟩; induction d using SimplexCategory.rec with | _ d
    apply ConcreteCategory.hom_ext; intro x
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      (OrdinaryLeftCone.apexIsInitial I).hom_ext _ _
  rw [← Category.assoc (nerveMap _), hComp, SSet.const_comp, SSet.comp_const,
    ordinaryLeftConeIsoLocal_apex]

/-- The class of `ClosedGermDatum` tuples arising from `ClosedTowerCounitDatum`. -/
private def closedTowerCounitData : Set ClosedGermDatum.{u} :=
  Set.range ClosedTowerCounitDatum.toClosedGermDatum

/-- Generic comparison between the component of an `AdjunctionUnitTransformation` and any edge
representing the unit of the homotopy-category adjunction. -/
private theorem isIso_unitTransformation_iff_isIso_adjunctionUnit {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (adj : mapHomotopyCategory L ⊣ mapHomotopyCategory R)
    (η : AdjunctionUnitTransformation L R) (hη : η.IsUnit) (W : C _⦋0⦌)
    (u : Edge W (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) W)))
    (hu : homMk u = adj.unit.app (HomotopyCategory.mk W)) :
    IsIso (homMk (η.component W)) ↔ IsIso (homMk u) := by
  have hηU := η.bijective_component_comp hη W
  have hAdjU (H : D _⦋0⦌) : Function.Bijective
      (fun g : HomotopyCategory.mk (L.app (op ⦋0⦌) W) ⟶ HomotopyCategory.mk H ↦
        homMk u ≫ (mapHomotopyCategory R).map g) := by
    have hEq : (fun g : HomotopyCategory.mk (L.app (op ⦋0⦌) W) ⟶ HomotopyCategory.mk H ↦
        homMk u ≫ (mapHomotopyCategory R).map g) =
        adj.homEquiv (HomotopyCategory.mk W) (HomotopyCategory.mk H) := by
      funext g; rw [hu]; exact (adj.homEquiv_unit (HomotopyCategory.mk W) (HomotopyCategory.mk H) g).symm
    rw [hEq]
    exact (adj.homEquiv _ _).bijective
  obtain ⟨g1, hg1⟩ := (hηU (L.app (op ⦋0⦌) W)).2 (homMk u)
  obtain ⟨g2, hg2⟩ := (hAdjU (L.app (op ⦋0⦌) W)).2 (homMk (η.component W))
  dsimp only at hg1 hg2
  have hgIso : IsIso g1 := by
    refine ⟨g2, ?_, ?_⟩
    · apply (hηU _).1
      dsimp only
      rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hg1, hg2,
        CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).symm
    · apply (hAdjU _).1
      dsimp only
      rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hg2, hg1,
        CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).symm
  have : IsIso ((mapHomotopyCategory R).map g1) := (mapHomotopyCategory R).map_isIso g1
  constructor
  · intro _; exact isIso_of_eq hg1.symm inferInstance
  · intro h2
    have : IsIso (homMk (η.component W) ≫ (mapHomotopyCategory R).map g1) :=
      isIso_of_eq hg1 h2
    exact IsIso.of_isIso_comp_right (homMk (η.component W)) ((mapHomotopyCategory R).map g1)

set_option maxHeartbeats 600000 in
/-- Pullback stability of `IsIso (homMk (sheafPullbackUnitEdge i _))` for a pullback square
whose `(1, 0)` and `(0, 1)` corners are final and whose `(1, 1)` corner satisfies the unit iso. -/
private theorem isIso_sheafPullbackUnitEdge_of_pullbackSquare
    {U Z : Type (u + 1)} [TopologicalSpace U] [TopologicalSpace Z]
    [Small.{u} U] [Small.{u} Z] (i : C(Z, U))
    (S : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (sheavesOfSpace U spaces.{u} : SSet.{u + 1}))
    (hS_pb : IsPullbackSquare S)
    {oneU target00 target11 : (sheavesOfSpace U spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (h1_final : IsFinal (sheavesOfSpace U spaces.{u} : SSet.{u + 1}) oneU)
    (h10 : S.app (op ⦋0⦌) (squareTensorVertex 1 0) = oneU)
    (h01 : S.app (op ⦋0⦌) (squareTensorVertex 0 1) = oneU)
    (h11 : S.app (op ⦋0⦌) (squareTensorVertex 1 1) = target11)
    (h00 : S.app (op ⦋0⦌) (squareTensorVertex 0 0) = target00)
    (ht11 : IsIso (homMk (sheafPullbackUnitEdge i target11))) :
    IsIso (homMk (sheafPullbackUnitEdge i target00)) := by
  let ShvU := (sheavesOfSpace U spaces.{u} : SSet.{u + 1})
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation
    (sheafPullback i) (sheafDirectImage i spaces.{u})).1 (sheafPullback_isLeftAdjoint i)
  have hUnitIff (W : ShvU _⦋0⦌) :
      IsIso (homMk (η.component W)) ↔ IsIso (homMk (sheafPullbackUnitEdge i W)) :=
    isIso_unitTransformation_iff_isIso_adjunctionUnit
      (sheafPullback_isLeftAdjoint i).nonempty_adjunction.some η hη W
      (sheafPullbackUnitEdge i W) (homMk_sheafPullbackUnitEdge i W)
  let C : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ ShvU :=
    (S ▷ (Δ[1] : SSet.{u + 1})) ≫ η.h
  have hC0 : IsPullbackSquare (SSet.ι₀ ≫ C) := by
    dsimp only [C]
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, η.h₀, Category.comp_id]
    exact hS_pb
  have hC1 : IsPullbackSquare (SSet.ι₁ ≫ C) := by
    dsimp only [C]
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, η.h₁]
    exact IsLeftExact.isPullbackSquare_comp
      ((isLeftExact_sheafPullback i).comp (isLeftExact_sheafDirectImage i)) S hS_pb
  have hEdgeAt (a b : Fin 2) :
      lift (SSet.const (squareTensorVertex a b)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ C =
        SSet.yonedaEquiv.symm (η.component (S.app (op ⦋0⦌) (squareTensorVertex a b))).edge := by
    dsimp only [C]
    rw [← Category.assoc, lift_whiskerRight, SSet.const_comp, η.component_yoneda]
  have hOneIso : IsIso (homMk (η.component oneU)) := by
    have hFinTgt : IsFinal ShvU ((sheafPullback i ≫ sheafDirectImage i spaces.{u}).app (op ⦋0⦌) oneU) :=
      isFinal_of_isLeftExact (admitsFiniteColimits_op_sheavesOfSpace _ admitsFiniteColimits_op_spaces)
        ((isLeftExact_sheafPullback i).comp (isLeftExact_sheafDirectImage i)) h1_final
    obtain ⟨t1⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 h1_final).isTerminal_homotopyCategory
    obtain ⟨t2⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFinTgt).isTerminal_homotopyCategory
    have hEq : homMk (η.component oneU) = (t1.uniqueUpToIso t2).hom := t2.hom_ext _ _
    exact isIso_of_eq hEq inferInstance
  have h10' : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (squareTensorVertex 1 0)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ C)))) := by
    rw [hEdgeAt 1 0, Equiv.apply_symm_apply]
    exact isIso_homMk_of_edge_eq' (η.component oneU) (Edge.mk' (η.component _).edge)
      (by rw [h10]; rfl) hOneIso
  have h01' : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (squareTensorVertex 0 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ C)))) := by
    rw [hEdgeAt 0 1, Equiv.apply_symm_apply]
    exact isIso_homMk_of_edge_eq' (η.component oneU) (Edge.mk' (η.component _).edge)
      (by rw [h01]; rfl) hOneIso
  have h11' : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (squareTensorVertex 1 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ C)))) := by
    rw [hEdgeAt 1 1, Equiv.apply_symm_apply]
    exact isIso_homMk_of_edge_eq' (η.component target11) (Edge.mk' (η.component _).edge)
      (by rw [h11]; rfl) ((hUnitIff target11).2 ht11)
  have h00' := isIso_homMk_of_pullbackCube C hC0 hC1 h10' h01' h11'
  rw [hEdgeAt 0 0, Equiv.apply_symm_apply] at h00'
  exact (hUnitIff target00).1
    (isIso_homMk_of_edge_eq' (Edge.mk' (η.component _).edge) (η.component target00)
      (by rw [h00]; rfl) h00')

set_option maxHeartbeats 1800000 in
/-- Given `d : ClosedTowerCounitDatum`, an open `Fσ` neighbourhood `U` of `d.A d.n`, and two
edges `f₁, f₂ : oneU ⟶ F_U`, build the cone-level pullback square `S_cone` in
`Fun((N NatTower)◁, Shv(ULift U))`, whose apex cone `q'` satisfies all axioms of a
`ClosedTowerCounitDatum` on `U`. -/
private theorem exists_pullbackCone_datum (d : ClosedTowerCounitDatum.{u})
    {U : Set d.X} (hU : U ∈ paracompactOpenBasis d.X)
    (f₁ f₂ : Edge ((constantSheafFunctor (ULift.{u + 1} U)).app (op ⦋0⦌)
      (spaces.ofKan onePointSpace.{u}))
      (qApex (d.restrictOpen hU).q)) :
    let dU := d.restrictOpen hU
    let ShvU := (sheavesOfSpace (ULift.{u + 1} U) spaces.{u} : SSet.{u + 1})
    let K_idx := simplicialLeftCone (nerve NatTower.{u + 1})
    let oneU := (constantSheafFunctor (ULift.{u + 1} U)).app (op ⦋0⦌)
      (spaces.ofKan onePointSpace.{u})
    ∃ (S_cone : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom K_idx).obj ShvU)
      (q' : K_idx ⟶ ShvU),
      (∀ z : K_idx _⦋0⦌, IsPullbackSquare (S_cone ≫ evalAtVertex z ShvU)) ∧
      q' = (functionSpaceVertexEquiv K_idx ShvU).symm
        (S_cone.app (op ⦋0⦌) (squareTensorVertex 0 0)) ∧
      IsLimitDiagram q' ∧
      (∀ m : ℕ, IsIso (homMk (sheafPullbackUnitEdge (stageIncl dU.A m) (qStage q' m)))) ∧
      (∀ m : ℕ, IsIso (homMk ((qStepEdge q' m).map (sheafPullback (stageIncl dU.A m))))) ∧
      (∃ (p₁ p₂ : Edge (qApex q') oneU) (f₁' f₂' : Edge oneU (qApex dU.q)),
        IsSquareWithSides (S_cone ≫ evalAtVertex (simplicialLeftConeVertex (nerve NatTower.{u + 1})) ShvU)
          p₁ p₂ f₁' f₂' ∧
        homMk f₁' = homMk f₁ ∧ homMk f₂' = homMk f₂ ∧
        (S_cone ≫ evalAtVertex (simplicialLeftConeVertex (nerve NatTower.{u + 1})) ShvU).app (op ⦋0⦌)
          (squareTensorVertex 1 1) = qApex dU.q) ∧
      (∃ (p₁n p₂n : Edge (qStage q' d.n) oneU) (f₁n f₂n : Edge oneU (qStage dU.q d.n)),
        IsSquareWithSides (S_cone ≫ evalAtVertex
            (leftConeBaseVertex (nerveEquiv.symm (towerStage d.n))) ShvU)
          p₁n p₂n f₁n f₂n ∧
        (S_cone ≫ evalAtVertex (leftConeBaseVertex (nerveEquiv.symm (towerStage d.n))) ShvU).app
          (op ⦋0⦌) (squareTensorVertex 1 1) = qStage dU.q d.n) ∧
      (S_cone.app (op ⦋0⦌) (squareTensorVertex 1 1) = functionSpaceVertexEquiv K_idx ShvU dU.q) ∧
      (S_cone.app (op ⦋0⦌) (squareTensorVertex 1 0) =
        functionSpaceVertexEquiv K_idx ShvU (SSet.const oneU)) ∧
      (S_cone.app (op ⦋0⦌) (squareTensorVertex 0 1) =
        functionSpaceVertexEquiv K_idx ShvU (SSet.const oneU)) := by
  intro dU ShvU K_idx oneU
  let : ((ihom K_idx).obj ShvU).Quasicategory := functorSimplicialSet_quasicategory K_idx ShvU
  let : ParacompactSpace U := paracompactSpace_of_mem_paracompactOpenBasis hU
  let qU : K_idx ⟶ ShvU := dU.q
  let F_U : ShvU _⦋0⦌ := qApex qU
  let vOne : ((ihom K_idx).obj ShvU) _⦋0⦌ := functionSpaceVertexEquiv K_idx ShvU (SSet.const oneU)
  let vF : ((ihom K_idx).obj ShvU) _⦋0⦌ := functionSpaceVertexEquiv K_idx ShvU (SSet.const F_U)
  let vQ : ((ihom K_idx).obj ShvU) _⦋0⦌ := functionSpaceVertexEquiv K_idx ShvU qU
  have hConstApp (v : ShvU _⦋0⦌) (z : K_idx _⦋0⦌) :
      (SSet.const v : K_idx ⟶ ShvU).app (op ⦋0⦌) z = v := by
    change ShvU.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id,
      ShvU.map_id]; rfl
  -- Edge `e_Ψ : const(F_U) ⟶ qU` in `Fun(K_idx, ShvU)` from `leftConeFromApexCyl`.
  let ψMap : (Δ[1] : SSet.{u + 1}) ⟶ (ihom K_idx).obj ShvU :=
    curry (leftConeFromApexCyl NatTower.{u + 1} ≫ qU)
  have hψ0 : stdSimplex.δ (1 : Fin 2) ≫ ψMap = SSet.yonedaEquiv.symm vF := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_functionSpaceVertex]
    have h1 : (K_idx ◁ stdSimplex.δ (1 : Fin 2)) =
        fst K_idx (Δ[0] : SSet.{u + 1}) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [whiskerLeft_fst, Category.assoc, SSet.ι₀, lift_fst, Category.comp_id]
      · rw [whiskerLeft_snd, Category.assoc, SSet.ι₀, lift_snd, stdSimplex.δ_one_eq_const,
          SSet.comp_const, SSet.comp_const]
    rw [h1, Category.assoc, ← Category.assoc SSet.ι₀, ι₀_leftConeFromApexCyl, SSet.const_comp]
  have hψ1 : stdSimplex.δ (0 : Fin 2) ≫ ψMap = SSet.yonedaEquiv.symm vQ := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_functionSpaceVertex]
    have h1 : (K_idx ◁ stdSimplex.δ (0 : Fin 2)) =
        fst K_idx (Δ[0] : SSet.{u + 1}) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [whiskerLeft_fst, Category.assoc, SSet.ι₁, lift_fst, Category.comp_id]
      · rw [whiskerLeft_snd, Category.assoc, SSet.ι₁, lift_snd, stdSimplex.δ_zero_eq_const,
          SSet.comp_const, SSet.comp_const]
    rw [h1, Category.assoc, ← Category.assoc SSet.ι₁, ι₁_leftConeFromApexCyl, Category.id_comp]
  let e_Ψ : Edge vF vQ :=
    Edge.mk (SSet.yonedaEquiv ψMap)
      (by
        have h := congrArg SSet.yonedaEquiv hψ0
        rwa [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at h)
      (by
        have h := congrArg SSet.yonedaEquiv hψ1
        rwa [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at h)
  have hψ_apex : (e_Ψ.map (evalAtVertex (simplicialLeftConeVertex (nerve NatTower.{u + 1})) ShvU)).edge =
      (Edge.id F_U).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv ψMap) ≫ _ = _
    rw [Equiv.symm_apply_apply, comp_evalAtVertex,
      uncurry_curry, ← Category.assoc, apex_leftConeFromApexCyl, SSet.const_comp]
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (SSet.const F_U : (Δ[1] : SSet.{u + 1}) ⟶ ShvU) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm (Edge.id F_U).edge)
    rw [Equiv.apply_symm_apply]
    exact yonedaEquiv_const_one F_U
  -- Constant-cone edges `c₁, c₂ : const(oneU) ⟶ const(F_U)` from `f₁, f₂`.
  let mkConstEdge (f : Edge oneU F_U) : Edge vOne vF :=
    Edge.mk (SSet.yonedaEquiv (curry (snd K_idx (Δ[1] : SSet.{u + 1}) ≫ SSet.yonedaEquiv.symm f.edge)))
      (by
        have h0 : stdSimplex.δ (1 : Fin 2) ≫
            curry (snd K_idx (Δ[1] : SSet.{u + 1}) ≫ SSet.yonedaEquiv.symm f.edge) =
            SSet.yonedaEquiv.symm vOne := by
          apply uncurry_injective
          rw [uncurry_natural_left, uncurry_curry, uncurry_functionSpaceVertex,
            ← Category.assoc, whiskerLeft_snd, Category.assoc, f.δ_one_yonedaEquiv_symm,
            SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.comp_const]
        have h := congrArg SSet.yonedaEquiv h0
        rwa [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at h)
      (by
        have h1 : stdSimplex.δ (0 : Fin 2) ≫
            curry (snd K_idx (Δ[1] : SSet.{u + 1}) ≫ SSet.yonedaEquiv.symm f.edge) =
            SSet.yonedaEquiv.symm vF := by
          apply uncurry_injective
          rw [uncurry_natural_left, uncurry_curry, uncurry_functionSpaceVertex,
            ← Category.assoc, whiskerLeft_snd, Category.assoc, f.δ_zero_yonedaEquiv_symm,
            SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.comp_const]
        have h := congrArg SSet.yonedaEquiv h1
        rwa [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at h)
  have hConstEval (f : Edge oneU F_U) (z : K_idx _⦋0⦌) :
      ((mkConstEdge f).map (evalAtVertex z ShvU)).edge = f.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry (snd K_idx (Δ[1] : SSet.{u + 1}) ≫
      SSet.yonedaEquiv.symm f.edge))) ≫ _ = _
    rw [Equiv.symm_apply_apply, comp_evalAtVertex, uncurry_curry, lift_snd_assoc, Category.id_comp]
  -- Compose `mkConstEdge f_k` with `e_Ψ` in `Ho(Fun(K_idx, ShvU))` to get `Φ₁, Φ₂ : vOne ⟶ vQ`.
  obtain ⟨Φ₁, hΦ₁⟩ := exists_edge_of_homotopyCategory_hom (homMk (mkConstEdge f₁) ≫ homMk e_Ψ)
  obtain ⟨Φ₂, hΦ₂⟩ := exists_edge_of_homotopyCategory_hom (homMk (mkConstEdge f₂) ≫ homMk e_Ψ)
  -- Take the pointwise pullback square `S_cone` of `(Φ₁, Φ₂)` in `Fun(K_idx, ShvU)`!
  let cospanCone : (horn 2 (2 : Fin 3) : SSet.{u + 1}) ⟶ (ihom K_idx).obj ShvU :=
    SSet.horn₂₂.isPushout.desc (SSet.yonedaEquiv.symm Φ₁.edge) (SSet.yonedaEquiv.symm Φ₂.edge)
      (by rw [Φ₁.δ_zero_yonedaEquiv_symm, Φ₂.δ_zero_yonedaEquiv_symm])
  obtain ⟨cCone, hcCone_base, _, hcCone_pt⟩ := exists_pointwiseLimitDiagram cospanCone fun z ↦ by
    obtain ⟨S_z, hS_z_base, hS_z_pb⟩ :=
      exists_isPullbackSquare_sheavesOfSpace admitsFiniteColimits_op_spaces
        (cospanCone ≫ evalAtVertex z ShvU)
    exact ⟨horn22LeftConeIsoSquare.hom ≫ S_z, hS_z_base, hS_z_pb⟩
  let S_cone : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom K_idx).obj ShvU :=
    horn22LeftConeIsoSquare.inv ≫ cCone
  have hS_cone_pb (z : K_idx _⦋0⦌) : IsPullbackSquare (S_cone ≫ evalAtVertex z ShvU) := by
    change IsLimitDiagram ((horn22LeftConeIsoSquare.hom ≫ horn22LeftConeIsoSquare.inv) ≫
      cCone ≫ evalAtVertex z ShvU)
    rw [Iso.hom_inv_id, Category.id_comp]
    exact hcCone_pt z
  have hS_cone_base : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
      horn22LeftConeIsoSquare.hom ≫ S_cone = cospanCone := by
    change simplicialJoinInr (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
      (horn22LeftConeIsoSquare.hom ≫ horn22LeftConeIsoSquare.inv) ≫ cCone = cospanCone
    rw [Iso.hom_inv_id, Category.id_comp]
    exact hcCone_base
  -- Identify the `(1, 0)`, `(0, 1)`, `(1, 1)` vertices of `S_cone`!
  have hS_10 : S_cone.app (op ⦋0⦌) (squareTensorVertex 1 0) = vOne := by
    have h := congrArg (fun f : (horn 2 (2 : Fin 3) : SSet.{u + 1}) ⟶ (ihom K_idx).obj ShvU ↦
      f.app (op ⦋0⦌) (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) hS_cone_base
    have hL : (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
        horn22LeftConeIsoSquare.hom ≫ S_cone).app (op ⦋0⦌)
        (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
        S_cone.app (op ⦋0⦌) (squareTensorVertex 1 0) := by
      change S_cone.app (op ⦋0⦌) (horn22LeftConeIsoSquare.hom.app (op ⦋0⦌)
        (leftConeBaseVertex (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) = _
      rw [horn22LeftConeIsoSquare_v0]
    have hR : cospanCone.app (op ⦋0⦌) (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
        vOne := by
      have h1 : SSet.horn₂₂.ι₀₂ ≫ cospanCone = SSet.yonedaEquiv.symm Φ₁.edge :=
        SSet.horn₂₂.isPushout.inl_desc _ _ _
      have h2 := congrArg (fun f : (Δ[1] : SSet.{u + 1}) ⟶ (ihom K_idx).obj ShvU ↦
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h1
      have h3 := congrArg SSet.yonedaEquiv Φ₁.δ_one_yonedaEquiv_symm
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
        Equiv.apply_symm_apply] at h3
      exact h2.trans h3
    exact hL.symm.trans (h.trans hR)
  have hS_01 : S_cone.app (op ⦋0⦌) (squareTensorVertex 0 1) = vOne := by
    have h := congrArg (fun f : (horn 2 (2 : Fin 3) : SSet.{u + 1}) ⟶ (ihom K_idx).obj ShvU ↦
      f.app (op ⦋0⦌) (SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) hS_cone_base
    have hL : (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
        horn22LeftConeIsoSquare.hom ≫ S_cone).app (op ⦋0⦌)
        (SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
        S_cone.app (op ⦋0⦌) (squareTensorVertex 0 1) := by
      change S_cone.app (op ⦋0⦌) (horn22LeftConeIsoSquare.hom.app (op ⦋0⦌)
        (leftConeBaseVertex (SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) = _
      rw [horn22LeftConeIsoSquare_v1]
    have hR : cospanCone.app (op ⦋0⦌) (SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
        vOne := by
      have h1 : SSet.horn₂₂.ι₁₂ ≫ cospanCone = SSet.yonedaEquiv.symm Φ₂.edge :=
        SSet.horn₂₂.isPushout.inr_desc _ _ _
      have h2 := congrArg (fun f : (Δ[1] : SSet.{u + 1}) ⟶ (ihom K_idx).obj ShvU ↦
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h1
      have h3 := congrArg SSet.yonedaEquiv Φ₂.δ_one_yonedaEquiv_symm
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
        Equiv.apply_symm_apply] at h3
      exact h2.trans h3
    exact hL.symm.trans (h.trans hR)
  have hS_11 : S_cone.app (op ⦋0⦌) (squareTensorVertex 1 1) = vQ := by
    have h := congrArg (fun f : (horn 2 (2 : Fin 3) : SSet.{u + 1}) ⟶ (ihom K_idx).obj ShvU ↦
      f.app (op ⦋0⦌) (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) hS_cone_base
    have hL : (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
        horn22LeftConeIsoSquare.hom ≫ S_cone).app (op ⦋0⦌)
        (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
        S_cone.app (op ⦋0⦌) (squareTensorVertex 1 1) := by
      change S_cone.app (op ⦋0⦌) (horn22LeftConeIsoSquare.hom.app (op ⦋0⦌)
        (leftConeBaseVertex (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))) = _
      rw [horn22LeftConeIsoSquare_v2]
    have hR : cospanCone.app (op ⦋0⦌) (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
        vQ := by
      have h1 : SSet.horn₂₂.ι₀₂ ≫ cospanCone = SSet.yonedaEquiv.symm Φ₁.edge :=
        SSet.horn₂₂.isPushout.inl_desc _ _ _
      have h2 := congrArg (fun f : (Δ[1] : SSet.{u + 1}) ⟶ (ihom K_idx).obj ShvU ↦
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) h1
      have h3 := congrArg SSet.yonedaEquiv Φ₁.δ_zero_yonedaEquiv_symm
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
        Equiv.apply_symm_apply] at h3
      exact h2.trans h3
    exact hL.symm.trans (h.trans hR)
  -- Apex cone `q' : K_idx ⟶ ShvU`.
  let q' : K_idx ⟶ ShvU :=
    (functionSpaceVertexEquiv K_idx ShvU).symm (S_cone.app (op ⦋0⦌) (squareTensorVertex 0 0))
  have hq'_eval (z : K_idx _⦋0⦌) :
      q'.app (op ⦋0⦌) z = (S_cone ≫ evalAtVertex z ShvU).app (op ⦋0⦌) (squareTensorVertex 0 0) := by
    rw [← evalAtVertex_app_functionSpaceVertexEquiv q' z]
    dsimp only [q']
    rw [Equiv.apply_symm_apply]; rfl
  -- Prove `IsLimitDiagram q'` via `isLimitDiagram_productLeftCones`!
  have h1_final : IsFinal ShvU oneU :=
    isFinal_of_isLeftExact admitsFiniteColimits_op_spaces
      (isLeftExact_constantSheafFunctor (ULift.{u + 1} U)) isFinal_onePointSpace
  have hq'_lim : IsLimitDiagram q' := by
    let pProd : K_idx ⊗ simplicialLeftCone (horn 2 (2 : Fin 3) : SSet.{u + 1}) ⟶ ShvU :=
      uncurry cCone
    have hSlice1 (x : K_idx _⦋0⦌) :
        IsLimitDiagram (K := (horn 2 (2 : Fin 3) : SSet.{u + 1}))
          (lift (SSet.const x) (𝟙 _) ≫ pProd) := by
      have hEq : lift (SSet.const x) (𝟙 (simplicialLeftCone (horn 2 (2 : Fin 3) : SSet.{u + 1}))) ≫
          pProd = cCone ≫ evalAtVertex x ShvU :=
        (comp_evalAtVertex x cCone).symm
      change IsLimitDiagram
        (lift (SSet.const x) (𝟙 (simplicialLeftCone (horn 2 (2 : Fin 3) : SSet.{u + 1}))) ≫ pProd)
      rw [hEq]; exact hcCone_pt x
    have hSlice2 (y : (horn 2 (2 : Fin 3) : SSet.{u + 1}) _⦋0⦌) :
        IsLimitDiagram (K := nerve NatTower.{u + 1})
          (lift (𝟙 K_idx) (SSet.const (leftConeBaseVertex y)) ≫ pProd) := by
      have hUn : lift (𝟙 K_idx) (SSet.const (leftConeBaseVertex y)) ≫ pProd =
          (functionSpaceVertexEquiv K_idx ShvU).symm
            (cCone.app (op ⦋0⦌) (leftConeBaseVertex y)) := by
        obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv K_idx ShvU).surjective
          (cCone.app (op ⦋0⦌) (leftConeBaseVertex y))
        rw [← hF, Equiv.symm_apply_apply]
        have hY : SSet.yonedaEquiv.symm (cCone.app (op ⦋0⦌) (leftConeBaseVertex y)) =
            SSet.const (leftConeBaseVertex y) ≫ cCone := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
        have hU0 := uncurry_functionSpaceVertex F
        rw [hF, hY, uncurry_natural_left] at hU0
        have hLeft : lift (𝟙 K_idx) (stdSimplex.isTerminalObj₀.from K_idx) ≫
            (K_idx ◁ SSet.const (leftConeBaseVertex y)) =
            lift (𝟙 K_idx) (SSet.const (leftConeBaseVertex y)) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, whiskerLeft_fst, lift_fst, lift_fst]
          · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, SSet.comp_const, lift_snd]
        have hAct := congrArg (lift (𝟙 K_idx) (stdSimplex.isTerminalObj₀.from K_idx) ≫ ·) hU0
        rw [← Category.assoc, hLeft, ← Category.assoc, lift_fst, Category.id_comp] at hAct
        exact hAct
      rw [hUn]
      have hcBase : cCone.app (op ⦋0⦌) (leftConeBaseVertex y) = cospanCone.app (op ⦋0⦌) y :=
        congrArg (fun f : (horn 2 (2 : Fin 3) : SSet.{u + 1}) ⟶ (ihom K_idx).obj ShvU ↦
          f.app (op ⦋0⦌) y) hcCone_base
      rw [hcBase]
      have hy : y = SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ∨
          y = SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ∨
          y = SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
        rcases y with ⟨y, hy⟩
        obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
        fin_cases j
        · left; apply Subtype.ext; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
        · right; left; apply Subtype.ext; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
        · right; right; apply Subtype.ext; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
      rcases hy with rfl | rfl | rfl
      · have hEq : cospanCone.app (op ⦋0⦌) (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = vOne := by
          rw [← hS_10, ← hS_cone_base]
          change S_cone.app (op ⦋0⦌) (horn22LeftConeIsoSquare.hom.app (op ⦋0⦌)
            (leftConeBaseVertex (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) = _
          rw [horn22LeftConeIsoSquare_v0]
        rw [hEq, Equiv.symm_apply_apply]
        exact isLimitDiagram_of_forall_isFinal (SSet.const oneU) fun x ↦
          (hConstApp oneU x).symm ▸ h1_final
      · have hEq : cospanCone.app (op ⦋0⦌) (SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = vOne := by
          rw [← hS_01, ← hS_cone_base]
          change S_cone.app (op ⦋0⦌) (horn22LeftConeIsoSquare.hom.app (op ⦋0⦌)
            (leftConeBaseVertex (SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) = _
          rw [horn22LeftConeIsoSquare_v1]
        rw [hEq, Equiv.symm_apply_apply]
        exact isLimitDiagram_of_forall_isFinal (SSet.const oneU) fun x ↦
          (hConstApp oneU x).symm ▸ h1_final
      · have hEq : cospanCone.app (op ⦋0⦌) (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = vQ := by
          rw [← hS_11, ← hS_cone_base]
          change S_cone.app (op ⦋0⦌) (horn22LeftConeIsoSquare.hom.app (op ⦋0⦌)
            (leftConeBaseVertex (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))) = _
          rw [horn22LeftConeIsoSquare_v2]
        rw [hEq, Equiv.symm_apply_apply]
        exact dU.hLimit
    have hApexLim := isLimitDiagram_productLeftCones pProd hSlice1 hSlice2
    have hApexEq : lift (𝟙 K_idx) (SSet.const (simplicialLeftConeVertex (horn 2 (2 : Fin 3) : SSet.{u + 1}))) ≫
        pProd = q' := by
      have hVert : cCone.app (op ⦋0⦌) (simplicialLeftConeVertex (horn 2 (2 : Fin 3) : SSet.{u + 1})) =
          S_cone.app (op ⦋0⦌) (squareTensorVertex 0 0) := by
        dsimp only [S_cone]
        rw [← horn22LeftConeIsoSquare_apex]
        exact congrArg (cCone.app (op ⦋0⦌))
          (ConcreteCategory.congr_hom (NatTrans.congr_app horn22LeftConeIsoSquare.hom_inv_id (op ⦋0⦌)) _).symm
      have hY : SSet.yonedaEquiv.symm (cCone.app (op ⦋0⦌) (simplicialLeftConeVertex _)) =
          SSet.const (simplicialLeftConeVertex _) ≫ cCone := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      have hU0 := uncurry_functionSpaceVertex q'
      dsimp only [q'] at hU0
      rw [Equiv.apply_symm_apply, ← hVert, hY, uncurry_natural_left] at hU0
      have hLeft : lift (𝟙 K_idx) (stdSimplex.isTerminalObj₀.from K_idx) ≫
          (K_idx ◁ SSet.const (simplicialLeftConeVertex (horn 2 (2 : Fin 3) : SSet.{u + 1}))) =
          lift (𝟙 K_idx) (SSet.const (simplicialLeftConeVertex (horn 2 (2 : Fin 3) : SSet.{u + 1}))) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerLeft_fst, lift_fst, lift_fst]
        · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, SSet.comp_const, lift_snd]
      have hAct := congrArg (lift (𝟙 K_idx) (stdSimplex.isTerminalObj₀.from K_idx) ≫ ·) hU0
      rw [← Category.assoc, hLeft, ← Category.assoc, lift_fst, Category.id_comp] at hAct
      exact hAct.trans (congrArg (functionSpaceVertexEquiv K_idx ShvU).symm hVert)
    rwa [← hApexEq]
  -- Prove `hStageUnitIso` for `q'` via `isIso_sheafPullbackUnitEdge_of_pullbackSquare`!
  have hq'_unit (m : ℕ) : IsIso (homMk (sheafPullbackUnitEdge (stageIncl dU.A m) (qStage q' m))) := by
    let vm : K_idx _⦋0⦌ := leftConeBaseVertex (nerveEquiv.symm (towerStage m))
    let S_m : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ ShvU := S_cone ≫ evalAtVertex vm ShvU
    have hSm10 : S_m.app (op ⦋0⦌) (squareTensorVertex 1 0) = oneU := by
      change (evalAtVertex vm ShvU).app (op ⦋0⦌) (S_cone.app (op ⦋0⦌) (squareTensorVertex 1 0)) = oneU
      rw [hS_10, evalAtVertex_app_functionSpaceVertexEquiv]
      change ShvU.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op oneU = oneU
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id,
        ShvU.map_id]; rfl
    have hSm01 : S_m.app (op ⦋0⦌) (squareTensorVertex 0 1) = oneU := by
      change (evalAtVertex vm ShvU).app (op ⦋0⦌) (S_cone.app (op ⦋0⦌) (squareTensorVertex 0 1)) = oneU
      rw [hS_01, evalAtVertex_app_functionSpaceVertexEquiv]
      change ShvU.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op oneU = oneU
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id,
        ShvU.map_id]; rfl
    have hSm11 : S_m.app (op ⦋0⦌) (squareTensorVertex 1 1) = qStage dU.q m := by
      change (evalAtVertex vm ShvU).app (op ⦋0⦌) (S_cone.app (op ⦋0⦌) (squareTensorVertex 1 1)) = _
      rw [hS_11, evalAtVertex_app_functionSpaceVertexEquiv]; rfl
    have hSm00 : S_m.app (op ⦋0⦌) (squareTensorVertex 0 0) = qStage q' m := (hq'_eval vm).symm
    exact isIso_sheafPullbackUnitEdge_of_pullbackSquare (stageIncl dU.A m) S_m (hS_cone_pb vm)
      h1_final hSm10 hSm01 hSm11 hSm00 (dU.hStageUnitIso m)
  -- Helper: evaluate `S_cone` along ANY edge `e : Δ[1] ⟶ K_idx` to get a cube in `ShvU`!
  let edgeCube (e : (Δ[1] : SSet.{u + 1}) ⟶ K_idx) :
      ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ ShvU :=
    (β_ ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) (Δ[1] : SSet.{u + 1})).hom ≫
      (e ▷ ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])) ≫ uncurry S_cone
  have hEdgeCube0 (e : (Δ[1] : SSet.{u + 1}) ⟶ K_idx) :
      SSet.ι₀ ≫ edgeCube e = S_cone ≫ evalAtVertex (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ShvU := by
    dsimp only [edgeCube]
    rw [comp_evalAtVertex, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, whiskerRight_fst, braiding_hom_fst_assoc, SSet.ι₀,
        lift_snd_assoc, lift_fst]
      exact SSet.const_comp (X := (Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) e
    · rw [Category.assoc, Category.assoc, whiskerRight_snd, braiding_hom_snd, SSet.ι₀, lift_fst,
        lift_snd]
  have hEdgeCube1 (e : (Δ[1] : SSet.{u + 1}) ⟶ K_idx) :
      SSet.ι₁ ≫ edgeCube e = S_cone ≫ evalAtVertex (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ShvU := by
    dsimp only [edgeCube]
    rw [comp_evalAtVertex, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, whiskerRight_fst, braiding_hom_fst_assoc, SSet.ι₁,
        lift_snd_assoc, lift_fst]
      exact SSet.const_comp _ _
    · rw [Category.assoc, Category.assoc, whiskerRight_snd, braiding_hom_snd, SSet.ι₁, lift_fst,
        lift_snd]
  have hEdgeCubeVert (e : (Δ[1] : SSet.{u + 1}) ⟶ K_idx) (a b : Fin 2) :
      lift (SSet.const (squareTensorVertex a b)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ edgeCube e =
        e ≫ (functionSpaceVertexEquiv K_idx ShvU).symm (S_cone.app (op ⦋0⦌) (squareTensorVertex a b)) := by
    obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv K_idx ShvU).surjective
      (S_cone.app (op ⦋0⦌) (squareTensorVertex a b))
    rw [← hF, Equiv.symm_apply_apply]
    have hY : SSet.yonedaEquiv.symm (S_cone.app (op ⦋0⦌) (squareTensorVertex a b)) =
        SSet.const (squareTensorVertex a b) ≫ S_cone := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]; rfl
    have hU0 := uncurry_functionSpaceVertex F
    rw [hF, hY, uncurry_natural_left] at hU0
    have hAct := congrArg (lift e (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1})) ≫ ·) hU0
    rw [← Category.assoc, ← Category.assoc, lift_fst] at hAct
    rw [← hAct]
    dsimp only [edgeCube]
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ uncurry S_cone) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerRight_fst, braiding_hom_fst_assoc, lift_snd_assoc,
        Category.id_comp, whiskerLeft_fst, lift_fst]
    · simp only [Category.assoc, whiskerRight_snd, braiding_hom_snd, lift_fst,
        whiskerLeft_snd, SSet.comp_const]
  -- Prove `hStepPullbackIso` for `q'` via `isIso_homMk_of_pullbackCube` on `edgeCube step_m ≫ j_m^*`!
  have hq'_step (m : ℕ) :
      IsIso (homMk ((qStepEdge q' m).map (sheafPullback (stageIncl dU.A m)))) := by
    let i_m : C(ULift.{u + 1} (dU.A m), ULift.{u + 1} U) := stageIncl dU.A m
    let eStep : (Δ[1] : SSet.{u + 1}) ⟶ K_idx :=
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (natTowerStep.{u + 1} m)) ≫
        simplicialLeftConeDiagram.app (nerve NatTower.{u + 1})
    let C_s := edgeCube eStep ≫ sheafPullback i_m
    have hC0 : IsPullbackSquare (SSet.ι₀ ≫ C_s) := by
      dsimp only [C_s]
      rw [← Category.assoc, hEdgeCube0]
      exact (isLeftExact_sheafPullback i_m).isPullbackSquare_comp _ (hS_cone_pb _)
    have hC1 : IsPullbackSquare (SSet.ι₁ ≫ C_s) := by
      dsimp only [C_s]
      rw [← Category.assoc, hEdgeCube1]
      exact (isLeftExact_sheafPullback i_m).isPullbackSquare_comp _ (hS_cone_pb _)
    have hConstEdgeId :
        SSet.yonedaEquiv (eStep ≫ SSet.const oneU ≫ sheafPullback i_m) =
          (Edge.id ((sheafPullback i_m).app (op ⦋0⦌) oneU)).edge := by
      rw [SSet.const_comp, SSet.comp_const]
      exact yonedaEquiv_const_one ((sheafPullback i_m).app (op ⦋0⦌) oneU)
    have h10 : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const (squareTensorVertex 1 0)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ C_s)))) := by
      dsimp only [C_s]
      rw [← Category.assoc, hEdgeCubeVert, hS_10, Equiv.symm_apply_apply, Category.assoc,
        hConstEdgeId]
      exact isIso_homMk_of_edge_eq' (Edge.id _) (Edge.mk' (Edge.id _).edge) rfl
        (by rw [HomotopyCategory.homMk_id]; infer_instance)
    have h01 : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const (squareTensorVertex 0 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ C_s)))) := by
      dsimp only [C_s]
      rw [← Category.assoc, hEdgeCubeVert, hS_01, Equiv.symm_apply_apply, Category.assoc,
        hConstEdgeId]
      exact isIso_homMk_of_edge_eq' (Edge.id _) (Edge.mk' (Edge.id _).edge) rfl
        (by rw [HomotopyCategory.homMk_id]; infer_instance)
    have hStepEdgeEq (r : K_idx ⟶ ShvU) :
        SSet.yonedaEquiv (eStep ≫ r ≫ sheafPullback i_m) =
          ((qStepEdge r m).map (sheafPullback i_m)).edge := by
      dsimp only [eStep]
      rw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    have h11 : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const (squareTensorVertex 1 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ C_s)))) := by
      dsimp only [C_s]
      rw [← Category.assoc, hEdgeCubeVert, hS_11, Equiv.symm_apply_apply, Category.assoc,
        hStepEdgeEq]
      exact isIso_homMk_of_edge_eq' ((qStepEdge dU.q m).map (sheafPullback i_m))
        (Edge.mk' _) rfl (dU.hStepPullbackIso m)
    have h00 := isIso_homMk_of_pullbackCube C_s hC0 hC1 h10 h01 h11
    dsimp only [C_s] at h00
    rw [← Category.assoc, hEdgeCubeVert, Category.assoc, hStepEdgeEq q'] at h00
    exact isIso_homMk_of_edge_eq' (Edge.mk' _) ((qStepEdge q' m).map (sheafPullback i_m)) rfl h00
  -- Extract sides of `S_cone` at apex and at stage `d.n` using `exists_isSquareWithSides_of_bookCospan`!
  have hBaseAt (z : K_idx _⦋0⦌) :
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
          horn22LeftConeIsoSquare.hom ≫ (S_cone ≫ evalAtVertex z ShvU) =
        SSet.horn₂₂.isPushout.desc
          (SSet.yonedaEquiv.symm (Φ₁.map (evalAtVertex z ShvU)).edge)
          (SSet.yonedaEquiv.symm (Φ₂.map (evalAtVertex z ShvU)).edge)
          (by rw [(Φ₁.map _).δ_zero_yonedaEquiv_symm, (Φ₂.map _).δ_zero_yonedaEquiv_symm]) := by
    rw [← Category.assoc horn22LeftConeIsoSquare.hom, ← Category.assoc (simplicialJoinInr _ _),
      hS_cone_base]
    apply SSet.horn₂₂.isPushout.hom_ext
    · rw [← Category.assoc, SSet.horn₂₂.isPushout.inl_desc, SSet.horn₂₂.isPushout.inl_desc,
        Edge.map_edge, SSet.yonedaEquiv_symm_comp]
    · rw [← Category.assoc, SSet.horn₂₂.isPushout.inr_desc, SSet.horn₂₂.isPushout.inr_desc,
        Edge.map_edge, SSet.yonedaEquiv_symm_comp]
  let apexV : K_idx _⦋0⦌ := simplicialLeftConeVertex (nerve NatTower.{u + 1})
  let stageV : K_idx _⦋0⦌ := leftConeBaseVertex (nerveEquiv.symm (towerStage d.n))
  obtain ⟨p₁, p₂, hSides_apex, h11_apex⟩ :=
    exists_isSquareWithSides_of_bookCospan (Φ₁.map (evalAtVertex apexV ShvU))
      (Φ₂.map (evalAtVertex apexV ShvU)) (S_cone ≫ evalAtVertex apexV ShvU) (hBaseAt apexV)
  obtain ⟨p₁n, p₂n, hSides_stage, h11_stage⟩ :=
    exists_isSquareWithSides_of_bookCospan (Φ₁.map (evalAtVertex stageV ShvU))
      (Φ₂.map (evalAtVertex stageV ShvU)) (S_cone ≫ evalAtVertex stageV ShvU) (hBaseAt stageV)
  have hvOneEval (z : K_idx _⦋0⦌) : (evalAtVertex z ShvU).app (op ⦋0⦌) vOne = oneU :=
    (evalAtVertex_app_functionSpaceVertexEquiv (SSet.const oneU) z).trans (hConstApp oneU z)
  have hvFEval (z : K_idx _⦋0⦌) : (evalAtVertex z ShvU).app (op ⦋0⦌) vF = F_U :=
    (evalAtVertex_app_functionSpaceVertexEquiv (SSet.const F_U) z).trans (hConstApp F_U z)
  have hvQEval (z : K_idx _⦋0⦌) : (evalAtVertex z ShvU).app (op ⦋0⦌) vQ = qU.app (op ⦋0⦌) z :=
    evalAtVertex_app_functionSpaceVertexEquiv qU z
  have hΦ_apex_hom (f : Edge oneU F_U) (Φ : Edge vOne vQ)
      (hΦ : homMk Φ = homMk (mkConstEdge f) ≫ homMk e_Ψ) :
      homMk ((Φ.map (evalAtVertex apexV ShvU)).ofEq (hvOneEval apexV) (hvQEval apexV)) = homMk f := by
    have h1 := congrArg (mapHomotopyCategory (evalAtVertex apexV ShvU)).map hΦ
    rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk] at h1
    have hKey : ∀ {a b a' b' : ShvU _⦋0⦌} (ha : a = a') (hb : b = b')
        (e₁ : Edge a b) (e₂ : Edge a' b'), e₁.edge = e₂.edge →
        homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ ≫
          eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
      rintro _ _ _ _ rfl rfl e₁ e₂ he; obtain rfl := Edge.ext he; simp
    have hC := hKey (hvOneEval apexV) (hvFEval apexV)
      ((mkConstEdge f).map (evalAtVertex apexV ShvU)) f (hConstEval f apexV)
    have hΨ := hKey (hvFEval apexV) (hvQEval apexV)
      (e_Ψ.map (evalAtVertex apexV ShvU)) (Edge.id F_U) hψ_apex
    have hL := hKey (hvOneEval apexV) (hvQEval apexV)
      (Φ.map (evalAtVertex apexV ShvU))
      ((Φ.map (evalAtVertex apexV ShvU)).ofEq (hvOneEval apexV) (hvQEval apexV)) rfl
    rw [hL, hC, hΨ, HomotopyCategory.homMk_id] at h1
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h1
    have h2 := congrArg (fun φ ↦ eqToHom (congrArg HomotopyCategory.mk (hvOneEval apexV).symm) ≫ φ ≫
      eqToHom (congrArg HomotopyCategory.mk (hvQEval apexV))) h1
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h2
  have hOfEqSides {S : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ ShvU} {a b c a' b' c' : ShvU _⦋0⦌}
      {pa pb : Edge a b} {fa fb : Edge b c}
      (hS : IsSquareWithSides S pa pb fa fb)
      (ha : a = a') (hb : b = b') (hc : c = c') :
      IsSquareWithSides S (pa.ofEq ha hb) (pb.ofEq ha hb) (fa.ofEq hb hc) (fb.ofEq hb hc) := by
    subst ha hb hc; exact hS
  refine ⟨S_cone, q', hS_cone_pb, rfl, hq'_lim, hq'_unit, hq'_step,
    ⟨p₁.ofEq (hq'_eval apexV).symm (hvOneEval apexV),
     p₂.ofEq (hq'_eval apexV).symm (hvOneEval apexV),
     (Φ₁.map (evalAtVertex apexV ShvU)).ofEq (hvOneEval apexV) (hvQEval apexV),
     (Φ₂.map (evalAtVertex apexV ShvU)).ofEq (hvOneEval apexV) (hvQEval apexV),
     hOfEqSides hSides_apex (hq'_eval apexV).symm (hvOneEval apexV) (hvQEval apexV),
     hΦ_apex_hom f₁ Φ₁ hΦ₁, hΦ_apex_hom f₂ Φ₂ hΦ₂, h11_apex.trans (hvQEval apexV)⟩,
    ⟨p₁n.ofEq (hq'_eval stageV).symm (hvOneEval stageV),
     p₂n.ofEq (hq'_eval stageV).symm (hvOneEval stageV),
     (Φ₁.map (evalAtVertex stageV ShvU)).ofEq (hvOneEval stageV) (hvQEval stageV),
     (Φ₂.map (evalAtVertex stageV ShvU)).ofEq (hvOneEval stageV) (hvQEval stageV),
     hOfEqSides hSides_stage (hq'_eval stageV).symm (hvOneEval stageV) (hvQEval stageV),
     h11_stage.trans (hvQEval stageV)⟩,
    hS_11, hS_10, hS_01⟩

set_option maxHeartbeats 1200000 in
/-- **Inductive step (`IsFiberProductClosed`) for `closedTowerCounitData`.** -/
private theorem isFiberProductClosed_closedTowerCounitData :
    IsFiberProductClosed (fun x : closedTowerCounitData.{u} ↦ x.1.α) := by
  rintro ⟨_, ⟨d, rfl⟩⟩ x x'
  obtain ⟨U, hU_mem, hYU, hz₁, hz₂⟩ := exists_paracompactNbhd_lifting_points d.toClosedGermDatum x x'
  have hU_open : IsOpen U := hU_mem.1
  let : ParacompactSpace U := paracompactSpace_of_mem_paracompactOpenBasis hU_mem
  let j := uliftSubtypeIncl U
  let hj := isOpenEmbedding_uliftSubtypeIncl hU_open
  let Y_U : Set U := (Subtype.val : U → d.X) ⁻¹' d.A d.n
  let liftedYU : Set (ULift.{u + 1} U) := ULift.down ⁻¹' Y_U
  let G₀ := germFunctor liftedYU
  let dU := d.restrictOpen hU_mem
  let ShvU := (sheavesOfSpace (ULift.{u + 1} U) spaces.{u} : SSet.{u + 1})
  let K_idx := simplicialLeftCone (nerve NatTower.{u + 1})
  let F_U : ShvU _⦋0⦌ := qApex dU.q
  let oneU := (constantSheafFunctor (ULift.{u + 1} U)).app (op ⦋0⦌)
    (spaces.ofKan onePointSpace.{u})
  obtain ⟨rA, rB₁, hrA_iso, hrB₁_iso, hsq_u, s₁, s₂, hs₁, hs₂⟩ :=
    exists_openRestriction_germComparison d.toClosedGermDatum hU_open hYU x x' hz₁ hz₂
  -- Compare `u_U_raw = (d.counitEdge d.n).map (sheafOpenRestriction hj)` with `qLegEdge dU.q d.n`!
  let eUnitU := (d.unitEdge d.n).map (sheafOpenRestriction hj spaces.{u})
  have hUnitU_iso : IsIso (homMk (eUnitU.map G₀)) := by
    have : IsIso (homMk (d.unitEdge d.n)) := d.hStageUnitIso d.n
    exact (mapHomotopyCategory G₀).map_isIso
      ((mapHomotopyCategory (sheafOpenRestriction hj spaces.{u})).map (homMk (d.unitEdge d.n)))
  let rB_mor : HomotopyCategory.mk (germTgt d.toClosedGermDatum) ⟶
      HomotopyCategory.mk (G₀.app (op ⦋0⦌) (qStage dU.q d.n)) :=
    homMk rB₁ ≫ inv (homMk (eUnitU.map G₀))
  obtain ⟨rB, hrB⟩ := exists_edge_of_homotopyCategory_hom rB_mor
  have hrB_iso : IsIso (homMk rB) := by rw [hrB]; infer_instance
  have hsq_leg : homMk d.toClosedGermDatum.α ≫ homMk rB =
      homMk rA ≫ homMk ((qLegEdge dU.q d.n).map G₀) := by
    rw [hrB]
    dsimp only [rB_mor]
    rw [← Category.assoc, hsq_u, Category.assoc]
    congr 1
    have hComp := congrArg (mapHomotopyCategory (sheafOpenRestriction hj spaces.{u} ≫ G₀)).map
      (d.homMk_counitEdge d.n)
    rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk] at hComp
    have hComp' : homMk (((d.counitEdge d.n).map (sheafOpenRestriction hj spaces.{u})).map G₀) =
        homMk ((qLegEdge dU.q d.n).map G₀) ≫ homMk (eUnitU.map G₀) := hComp
    change homMk (((d.counitEdge d.n).map (sheafOpenRestriction hj spaces.{u})).map G₀) ≫
        inv (homMk (eUnitU.map G₀)) = homMk ((qLegEdge dU.q d.n).map G₀)
    rw [hComp', Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  -- Realize `s₁, s₂` as edges `f₁, f₂ : oneU ⟶ F_U` and build the pullback cone `S_cone` and `d'`!
  obtain ⟨f₁, hf₁⟩ := exists_edge_from_finalSheaf_hitting_section F_U s₁
  obtain ⟨f₂, hf₂⟩ := exists_edge_from_finalSheaf_hitting_section F_U s₂
  obtain ⟨S_cone, q', hS_pb, hq'Eq, hq'_lim, hq'_unit, hq'_step,
    ⟨p₁, p₂, f₁', f₂', hSides0, hf₁'_hom, hf₂'_hom, h11_0⟩,
    ⟨p₁n, p₂n, f₁n, f₂n, hSides1, h11_1⟩,
    hS_11, hS_10, hS_01⟩ := d.exists_pullbackCone_datum hU_mem f₁ f₂
  let d' : ClosedTowerCounitDatum.{u} :=
    { X := U
      A := dU.A
      hSeq := dU.hSeq
      hClosed := dU.hClosed
      n := d.n
      q := q'
      hLimit := hq'_lim
      hStageUnitIso := hq'_unit
      hStepPullbackIso := hq'_step }
  -- Cube `K` from evaluating `S_cone` along `leg_n : Δ[1] ⟶ K_idx` and applying `G₀`!
  let leg_n : (Δ[1] : SSet.{u + 1}) ⟶ K_idx :=
    leftConeEdge (𝟙 K_idx) (nerveEquiv.symm (towerStage d.n))
  let K : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    (β_ ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) (Δ[1] : SSet.{u + 1})).hom ≫
      (leg_n ▷ ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])) ≫ uncurry S_cone ≫ G₀
  have hleg0 : leg_n.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      simplicialLeftConeVertex (nerve NatTower.{u + 1}) := by
    have h1 := congrArg SSet.yonedaEquiv
      (leftConeLegEdge (𝟙 K_idx) (nerveEquiv.symm (towerStage d.n))).δ_one_yonedaEquiv_symm
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv leg_n)) = _ at h1
    rw [Equiv.symm_apply_apply, stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at h1
    exact h1
  have hleg1 : leg_n.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      leftConeBaseVertex (nerveEquiv.symm (towerStage d.n)) := by
    have h1 := congrArg SSet.yonedaEquiv
      (leftConeLegEdge (𝟙 K_idx) (nerveEquiv.symm (towerStage d.n))).δ_zero_yonedaEquiv_symm
    change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv leg_n)) = _ at h1
    rw [Equiv.symm_apply_apply, stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at h1
    exact h1
  have hK0 : SSet.ι₀ ≫ K =
      (S_cone ≫ evalAtVertex (simplicialLeftConeVertex (nerve NatTower.{u + 1})) ShvU) ≫ G₀ := by
    dsimp only [K]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, comp_evalAtVertex]
    refine congrArg (· ≫ uncurry S_cone ≫ G₀) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, whiskerRight_fst, braiding_hom_fst_assoc, SSet.ι₀,
        lift_snd_assoc, lift_fst, SSet.const_comp, hleg0]
    · rw [Category.assoc, Category.assoc, whiskerRight_snd, braiding_hom_snd, SSet.ι₀, lift_fst,
        lift_snd]
  have hK1 : SSet.ι₁ ≫ K =
      (S_cone ≫ evalAtVertex (leftConeBaseVertex (nerveEquiv.symm (towerStage d.n))) ShvU) ≫ G₀ := by
    dsimp only [K]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, comp_evalAtVertex]
    refine congrArg (· ≫ uncurry S_cone ≫ G₀) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, whiskerRight_fst, braiding_hom_fst_assoc, SSet.ι₁,
        lift_snd_assoc, lift_fst, SSet.const_comp, hleg1]
    · rw [Category.assoc, Category.assoc, whiskerRight_snd, braiding_hom_snd, SSet.ι₁, lift_fst,
        lift_snd]
  have hKvert (a b : Fin 2) :
      lift (SSet.const (squareTensorVertex a b)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K =
        leg_n ≫ (functionSpaceVertexEquiv K_idx ShvU).symm
          (S_cone.app (op ⦋0⦌) (squareTensorVertex a b)) ≫ G₀ := by
    obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv K_idx ShvU).surjective
      (S_cone.app (op ⦋0⦌) (squareTensorVertex a b))
    rw [← hF, Equiv.symm_apply_apply]
    have hY : SSet.yonedaEquiv.symm (S_cone.app (op ⦋0⦌) (squareTensorVertex a b)) =
        SSet.const (squareTensorVertex a b) ≫ S_cone := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]; rfl
    have hU0 := uncurry_functionSpaceVertex F
    rw [hF, hY, uncurry_natural_left] at hU0
    have hAct := congrArg (lift leg_n (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1})) ≫ ·) hU0
    rw [← Category.assoc, ← Category.assoc, lift_fst] at hAct
    dsimp only [K]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc leg_n, ← hAct]
    refine congrArg (· ≫ uncurry S_cone ≫ G₀) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerRight_fst, braiding_hom_fst_assoc, lift_snd_assoc,
        Category.id_comp, whiskerLeft_fst, lift_fst]
    · simp only [Category.assoc, whiskerRight_snd, braiding_hom_snd, lift_fst,
        whiskerLeft_snd, SSet.comp_const]
  have hLegEdge (r : K_idx ⟶ ShvU) :
      leg_n ≫ r ≫ G₀ = SSet.yonedaEquiv.symm ((qLegEdge r d.n).map G₀).edge := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← Category.assoc]
    congr 1
    have hLegId : leg_n = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          SSet.yonedaEquiv.symm (nerveEquiv.symm (towerStage d.n) : (nerve NatTower.{u + 1}) _⦋0⦌)) :=
      congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·) (Category.comp_id _)
    change leg_n ≫ r = SSet.yonedaEquiv.symm (SSet.yonedaEquiv (leftConeEdge r (nerveEquiv.symm (towerStage d.n))))
    rw [Equiv.symm_apply_apply, hLegId, Category.assoc]
    rfl
  have hK_11 : lift (SSet.const (squareTensorVertex 1 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K =
      SSet.yonedaEquiv.symm ((qLegEdge dU.q d.n).map G₀).edge := by
    rw [hKvert 1 1, hS_11, Equiv.symm_apply_apply, hLegEdge]
  have hK_00 : lift (SSet.const (squareTensorVertex 0 0)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K =
      SSet.yonedaEquiv.symm ((qLegEdge q' d.n).map G₀).edge := by
    rw [hKvert 0 0, ← hq'Eq, hLegEdge]
  -- Compare `(qLegEdge q' d.n).map G₀` with `d'.toClosedGermDatum.α`!
  have hlex_G₀ : IsLeftExact G₀ := isLeftExact_germFunctor liftedYU
  have h1_final : IsFinal ShvU oneU :=
    isFinal_of_isLeftExact admitsFiniteColimits_op_spaces
      (isLeftExact_constantSheafFunctor (ULift.{u + 1} U)) isFinal_onePointSpace
  have hfin_G₀ : IsFinal spaces.{u} (G₀.app (op ⦋0⦌) oneU) :=
    isFinal_of_isLeftExact (admitsFiniteColimits_op_sheavesOfSpace _ admitsFiniteColimits_op_spaces)
      hlex_G₀ h1_final
  obtain ⟨g0, g1, hgSq⟩ :=
    exists_commSq_of_areHomotopic_edge
      (areHomotopic_germFunctor_germEdge (d'.counitEdge d.n) liftedYU)
  have hUnitIso' : IsIso (homMk ((d'.unitEdge d.n).map G₀)) := by
    have : IsIso (homMk (d'.unitEdge d.n)) := d'.hStageUnitIso d.n
    exact (mapHomotopyCategory G₀).map_isIso (homMk (d'.unitEdge d.n))
  have hCounitGerm : homMk ((d'.counitEdge d.n).map G₀) =
      homMk ((qLegEdge q' d.n).map G₀) ≫ homMk ((d'.unitEdge d.n).map G₀) := by
    have h := congrArg (mapHomotopyCategory G₀).map (d'.homMk_counitEdge d.n)
    rw [Functor.map_comp] at h; exact h
  let e₀ : HomotopyCategory.mk (G₀.app (op ⦋0⦌) (qApex q')) ≅
      HomotopyCategory.mk (germSrc d'.toClosedGermDatum) := g0
  let e₁ : HomotopyCategory.mk (G₀.app (op ⦋0⦌) (qStage q' d.n)) ≅
      HomotopyCategory.mk (germTgt d'.toClosedGermDatum) :=
    asIso (homMk ((d'.unitEdge d.n).map G₀)) ≪≫ g1
  have hcomm_d' : homMk ((qLegEdge q' d.n).map G₀) ≫ e₁.hom =
      e₀.hom ≫ homMk d'.toClosedGermDatum.α := by
    change homMk ((qLegEdge q' d.n).map G₀) ≫
        (homMk ((d'.unitEdge d.n).map G₀) ≫ g1.hom) = g0.hom ≫ homMk d'.toClosedGermDatum.α
    rw [← Category.assoc, ← hCounitGerm]
    exact hgSq
  have hπ₀_match (f' f : Edge oneU F_U) (hfEq : homMk f' = homMk f) (s : (sheafSections F_U ⊤) _⦋0⦌)
      (x₀ : (spaces.vertexEquiv (germSrc d.toClosedGermDatum)).obj _⦋0⦌)
      (hf_s : ∀ p : (spaces.vertexEquiv ((sheafGlobalSections (ULift.{u + 1} U)
          spaces.{u}).app (op ⦋0⦌) oneU)).obj _⦋0⦌,
        spacesπ₀.map (homMk (f.map (sheafGlobalSections (ULift.{u + 1} U) spaces.{u}))) (π₀.mk p) =
          spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk
            (sheafGlobalSections_app_vertex F_U).symm)) (π₀.mk s))
      (hs_x : spacesπ₀.map (homMk (SliceClassification.homEdge (topToGerm liftedYU) F_U))
          (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk
            (sheafGlobalSections_app_vertex F_U).symm)) (π₀.mk s)) =
        spacesπ₀.map (homMk rA) (π₀.mk x₀)) :
      ∀ p : (spaces.vertexEquiv (G₀.app (op ⦋0⦌) oneU)).obj _⦋0⦌,
        π₀.mk ((spacesHom (f'.map G₀)).hom.app (op ⦋0⦌) p) =
          π₀.mk ((spacesHom rA).hom.app (op ⦋0⦌) x₀) := by
    intro p
    have hfin_top : IsFinal spaces.{u}
        ((sheafGlobalSections (ULift.{u + 1} U) spaces.{u}).app (op ⦋0⦌) oneU) :=
      isFinal_of_isLeftExact
        (admitsFiniteColimits_op_sheavesOfSpace _ admitsFiniteColimits_op_spaces)
        (isLeftExact_sheafEvaluation admitsFiniteColimits_op_spaces ⊤) h1_final
    obtain ⟨p₀⟩ := nonempty_vertex_of_isFinal_spaces hfin_top
    have hsub := subsingleton_π₀_of_isFinal_spaces hfin_G₀
    have hp_eq : π₀.mk p =
        spacesπ₀.map (homMk (SliceClassification.homEdge (topToGerm liftedYU) oneU)) (π₀.mk p₀) :=
      Subsingleton.elim _ _
    have hMapEq : homMk (f'.map G₀) = homMk (f.map G₀) := by
      rw [← mapHomotopyCategory_map_homMk G₀ f', ← mapHomotopyCategory_map_homMk G₀ f, hfEq]
    have hnat := SliceClassification.homEdge_naturality (topToGerm liftedYU) f
    have hact := congrArg (fun φ ↦ spacesπ₀.map φ (π₀.mk p₀)) hnat
    simp only [Functor.map_comp, ConcreteCategory.comp_apply] at hact
    rw [← mapπ₀_mk, ← spacesπ₀_map_homMk (f'.map G₀), hMapEq, hp_eq, ← hact, hf_s p₀, hs_x,
      spacesπ₀_map_homMk, mapπ₀_mk]
  exact ⟨K, G₀.app (op ⦋0⦌) F_U, G₀.app (op ⦋0⦌) (qStage dU.q d.n), (qLegEdge dU.q d.n).map G₀,
    rA, rB, hrA_iso, hrB_iso, hsq_leg,
    G₀.app (op ⦋0⦌) (qApex q'), G₀.app (op ⦋0⦌) oneU, G₀.app (op ⦋0⦌) oneU,
    G₀.app (op ⦋0⦌) (qStage q' d.n), G₀.app (op ⦋0⦌) oneU, G₀.app (op ⦋0⦌) oneU,
    f₁'.map G₀, f₂'.map G₀, f₁n.map G₀, f₂n.map G₀,
    p₁.map G₀, p₂.map G₀, p₁n.map G₀, p₂n.map G₀,
    (qLegEdge q' d.n).map G₀, ⟨d'.toClosedGermDatum, ⟨d', rfl⟩⟩, e₀, e₁,
    hK0.symm ▸ hlex_G₀.isPullbackSquare_comp _ (hS_pb _),
    hK1.symm ▸ hlex_G₀.isPullbackSquare_comp _ (hS_pb _),
    hK0.symm ▸ hSides0.comp_functor G₀,
    hK1.symm ▸ hSides1.comp_functor G₀,
    hfin_G₀, hfin_G₀, hfin_G₀, hfin_G₀,
    hK_11, hK_00,
    hπ₀_match f₁' f₁ hf₁'_hom s₁ x hf₁ hs₁,
    hπ₀_match f₂' f₂ hf₂'_hom s₂ x' hf₂ hs₂,
    hcomm_d'⟩

/-- **Unconditional germ equivalence for `ClosedTowerCounitDatum`.** -/
private theorem isGermEquivalence (d : ClosedTowerCounitDatum.{u}) :
    IsGermEquivalence d.toClosedGermDatum.u d.toClosedGermDatum.liftedY :=
  ClosedGermDatum.isGermEquivalence_of_extendsSectionComponents closedTowerCounitData
    (by rintro _ ⟨d', rfl⟩; exact d'.extendsSectionComponents)
    isFiberProductClosed_closedTowerCounitData
    ⟨d, rfl⟩

/-- **Unconditional counit equivalence at stage `d.n`**: for every `ClosedTowerCounitDatum`,
the pulled-back cone leg `j_n^* (q(apex) → q_n) : j_n^* (q(apex)) ⟶ j_n^* (q_n)` is an
equivalence in `Shv(ULift (A n))`. -/
theorem isIso_leg_pullback (d : ClosedTowerCounitDatum.{u}) :
    IsIso (homMk ((qLegEdge d.q d.n).map (sheafPullback (stageIncl d.A d.n)))) := by
  let i := stageIncl d.A d.n
  let adj := (sheafPullback_isLeftAdjoint i).nonempty_adjunction.some
  refine isIso_homMk_mate_of_forall_germEquivalence (d.hClosed d.n) (d.counitEdge d.n)
    ((qLegEdge d.q d.n).map (sheafPullback i)) ?_ fun W hW ↦ ?_
  · rw [d.homMk_counitEdge d.n, homMk_sheafPullbackUnitEdge, homMk_sheafPullbackUnitEdge]
    exact (adj.unit.naturality (homMk (qLegEdge d.q d.n))).symm
  · -- Compare `(d.counitEdge d.n).map (sheafOpenRestriction hj_W)` with `(d.restrictOpen hW).counitEdge d.n`!
    let : ParacompactSpace W := paracompactSpace_of_mem_paracompactOpenBasis hW
    let hj_W := isOpenEmbedding_uliftSubtypeIncl hW.1
    let dW := d.restrictOpen hW
    let liftedYW : Set (ULift.{u + 1} W) := ULift.down ⁻¹' ((Subtype.val : W → d.X) ⁻¹' d.A d.n)
    let G_W := germFunctor liftedYW
    have hGermW : IsGermEquivalence (dW.counitEdge d.n) liftedYW := dW.isGermEquivalence
    have hIsoW : IsIso (homMk ((dW.counitEdge d.n).map G_W)) :=
      isIso_homMk_germFunctor_of_isGermEquivalence (dW.counitEdge d.n) hGermW
    have hCounitW := congrArg (mapHomotopyCategory G_W).map (dW.homMk_counitEdge d.n)
    rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk] at hCounitW
    have hUnitW_iso : IsIso (homMk ((dW.unitEdge d.n).map G_W)) := by
      have : IsIso (homMk (dW.unitEdge d.n)) := dW.hStageUnitIso d.n
      exact (mapHomotopyCategory G_W).map_isIso (homMk (dW.unitEdge d.n))
    have hLegW_iso : IsIso (homMk ((qLegEdge dW.q d.n).map G_W)) := by
      have : IsIso (homMk ((qLegEdge dW.q d.n).map G_W) ≫ homMk ((dW.unitEdge d.n).map G_W)) :=
        isIso_of_eq hCounitW.symm hIsoW
      exact IsIso.of_isIso_comp_right (homMk ((qLegEdge dW.q d.n).map G_W))
        (homMk ((dW.unitEdge d.n).map G_W))
    have hRawComp := congrArg (mapHomotopyCategory (sheafOpenRestriction hj_W spaces.{u} ≫ G_W)).map
      (d.homMk_counitEdge d.n)
    rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
      mapHomotopyCategory_map_homMk] at hRawComp
    have hRawLeg_iso : IsIso (homMk ((qLegEdge d.q d.n).map
        (sheafOpenRestriction hj_W spaces.{u} ≫ G_W))) :=
      isIso_homMk_of_edge_eq' ((qLegEdge dW.q d.n).map G_W)
        ((qLegEdge d.q d.n).map (sheafOpenRestriction hj_W spaces.{u} ≫ G_W)) rfl hLegW_iso
    have hRawUnit_iso : IsIso (homMk ((d.unitEdge d.n).map
        (sheafOpenRestriction hj_W spaces.{u} ≫ G_W))) := by
      have : IsIso (homMk (d.unitEdge d.n)) := d.hStageUnitIso d.n
      exact (mapHomotopyCategory (sheafOpenRestriction hj_W spaces.{u} ≫ G_W)).map_isIso
        (homMk (d.unitEdge d.n))
    have hRawIso : IsIso (homMk (((d.counitEdge d.n).map
        (sheafOpenRestriction hj_W spaces.{u})).map G_W)) :=
      isIso_of_eq hRawComp inferInstance
    obtain ⟨e₀, e₁, hsq⟩ := exists_commSq_of_areHomotopic_edge
      (areHomotopic_germFunctor_germEdge ((d.counitEdge d.n).map (sheafOpenRestriction hj_W spaces.{u}))
        liftedYW)
    refine (isGermEquivalence_iff_isIso_germEdge _ _).2 ?_
    have hEq : homMk (germEdge ((d.counitEdge d.n).map (sheafOpenRestriction hj_W spaces.{u}))
        liftedYW) = e₀.inv ≫ homMk (((d.counitEdge d.n).map
        (sheafOpenRestriction hj_W spaces.{u})).map G_W) ≫ e₁.hom := by
      rw [Iso.eq_inv_comp]
      exact hsq.symm
    exact isIso_of_eq hEq inferInstance

end ClosedTowerCounitDatum

end ClosedTowerCounit

/-! ### Section 5a: Nonuniform locally-finite-dimensional hypercompleteness (`@Yonoha`, Hub #3583) -/

section LocallyFiniteDimHypercomplete

/-- **Nonuniform locally-finite-dimensional hypercompleteness**
([Hub `#3583#issuecomment-8031669527`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3583#issuecomment-8031669527)):
If a topological space `X` admits an open cover `{U_a}` where each `U_a` is paracompact Hausdorff
of finite covering dimension `d_a` (with **no** uniform bound on `d_a` across `a`), then every
`∞`-connective morphism in `Shv(ULift X)` is an equivalence. -/
theorem isIso_homMk_of_isNConnective_top_of_locallyFiniteCoveringDim {X : Type u}
    [TopologicalSpace X] {ι : Type*} (U : ι → Opens X) (hCov : (⋃ a, (U a : Set X)) = Set.univ)
    (hT2 : ∀ a, T2Space (U a)) (hPara : ∀ a, ParacompactSpace (U a))
    (hDim : ∀ a, ∃ d : ℕ, HasCoveringDimLE (U a) d)
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {f : Edge F G} (hf : IsNConnective ⊤ f) :
    IsIso (homMk f) := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  let B : Set (Opens (ULift.{u + 1} X)) := {V | ∃ a, φ V ≤ U a}
  have hB : Opens.IsBasis B := by
    refine Opens.isBasis_iff_nbhd.2 fun {W x} hx ↦ ?_
    have hxCov : x.down ∈ ⋃ a, (U a : Set X) := by rw [hCov]; trivial
    obtain ⟨a, hxa⟩ := Set.mem_iUnion.1 hxCov
    obtain ⟨Va, hVa⟩ := φ.surjective (U a)
    refine ⟨W ⊓ Va, ⟨a, ?_⟩, ⟨hx, ?_⟩, inf_le_left⟩
    · calc
        φ (W ⊓ Va) ≤ φ Va := φ.monotone inf_le_right
        _ = U a := hVa
    · change x.down ∈ (φ Va : Set X); rw [hVa]; exact hxa
  have hInf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B := by
    rintro V ⟨a, hVa⟩ W _
    exact ⟨a, (φ.monotone inf_le_left).trans hVa⟩
  refine isIso_homMk_of_forall_mem_basis hB hInf fun V ⟨a, hVa⟩ ↦ ?_
  let : T2Space (U a) := hT2 a
  let : ParacompactSpace (U a) := hPara a
  obtain ⟨d, hd⟩ := hDim a
  let j : C(ULift.{u + 1} (U a), ULift.{u + 1} X) :=
    uliftContinuousMap.{u, u + 1} ⟨Subtype.val, continuous_subtype_val⟩
  have hj : IsOpenEmbedding j :=
    Homeomorph.ulift.symm.isOpenEmbedding.comp
      ((U a).isOpen.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding)
  -- `sheafOpenRestriction hj spaces.{u}` preserves `∞`-connective morphisms (via stalks!).
  have hfaConn : IsNConnective ⊤ (f.map (sheafOpenRestriction hj spaces.{u})) := by
    have hLex : IsLeftExact (sheafOpenRestriction hj spaces.{u}) :=
      (isLeftExact_iff_preservesFiniteLimitDiagrams
        (admitsFiniteColimits_op_sheavesOfSpace _ admitsFiniteColimits_op_spaces) _).2
        fun K _ q hq ↦ (isLimitDiagram_sheavesOfSpace_iff_of_finite admitsFiniteColimits_op_spaces _).2
          fun O ↦ by
            rw [Category.assoc, sheafOpenRestriction_sheafEvaluation]
            exact (isLimitDiagram_sheavesOfSpace_iff_of_finite admitsFiniteColimits_op_spaces q).1 hq _
    refine isNConnective_top_iff_forall_isIso_map.2 fun x ↦ ?_
    let p : InfinityToposPoint (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) :=
      { sourceTopos := isInfinityTopos_spaces
        targetTopos := isInfinityTopos_sheavesOfSpace _
        pushforward := (pointOfSpace x).pushforward ≫ sheafDirectImage j spaces.{u}
        inverseImage := sheafOpenRestriction hj spaces.{u} ≫ (pointOfSpace x).inverseImage
        adjunction := isQuasicategoryLeftAdjoint_comp _ _ _ _
          (sheafOpenRestriction_isLeftAdjoint hj spaces.{u}) (pointOfSpace x).adjunction
        leftExact := hLex.comp (pointOfSpace x).leftExact }
    exact isIso_homMk_of_edge_eq (f.map p.inverseImage) _ rfl (hf.isIso_map_inverseImage p)
  have hfaIso : IsIso (homMk (f.map (sheafOpenRestriction hj spaces.{u}))) :=
    hd.isIso_homMk_of_isNConnective_top hfaConn
  let V' : Opens (ULift.{u + 1} (U a)) := preimageOpens j V
  have hImg : imageOpens hj V' = V := by
    ext ⟨x⟩
    simp only [V', imageOpens, preimageOpens]
    constructor
    · rintro ⟨⟨⟨y, hyU⟩⟩, hyV, hyx⟩
      have hEq : y = x := congrArg ULift.down hyx
      exact hEq ▸ hyV
    · intro hxV
      exact ⟨ULift.up ⟨x, hVa hxV⟩, hxV, rfl⟩
  have hEvalIso : IsIso (homMk (sheafValueMap (f.map (sheafOpenRestriction hj spaces.{u})) V')) :=
    (isIso_homMk_iff_forall_isIso_sheafValueMap.1 hfaIso) V'
  have hEqEdge : (sheafValueMap (f.map (sheafOpenRestriction hj spaces.{u})) V').edge =
      (sheafValueMap f V).edge := by
    unfold sheafValueMap
    change ((sheafOpenRestriction hj spaces.{u} ≫ sheafEvaluation spaces.{u} V').app (op ⦋1⦌)) f.edge =
      ((sheafEvaluation spaces.{u} V).app (op ⦋1⦌)) f.edge
    rw [sheafOpenRestriction_sheafEvaluation, hImg]
  exact isIso_homMk_of_edge_eq _ _ hEqEdge hEvalIso

/-- **Hypercompleteness of `Shv(X)` for spaces locally of finite covering dimension.** -/
theorem hypercompletion_sheavesOfSpace_eq_top_of_locallyFiniteCoveringDim {X : Type u}
    [TopologicalSpace X] {ι : Type*} (U : ι → Opens X) (hCov : (⋃ a, (U a : Set X)) = Set.univ)
    (hT2 : ∀ a, T2Space (U a)) (hPara : ∀ a, ParacompactSpace (U a))
    (hDim : ∀ a, ∃ d : ℕ, HasCoveringDimLE (U a) d) :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) = ⊤ :=
  hypercompletion_eq_top_iff.2 fun _ hf ↦
    isIso_homMk_of_isNConnective_top_of_locallyFiniteCoveringDim U hCov hT2 hPara hDim hf

end LocallyFiniteDimHypercomplete

end

end HigherToposTheory.ClosedExhaustionSheafDescent
