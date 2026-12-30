module

import HigherToposTheory.Chapter6.AlgebraicMorphismCategories
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.HypercompletionWhitehead
import HigherToposTheory.Chapter6.LeftExactDetection
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.ClosedCoverEquivalenceDetection
import HigherToposTheory.Chapter7.ClosedSubspaceSheaves
import HigherToposTheory.Chapter7.HilbertCubeNonHypercomplete
import HigherToposTheory.Chapter7.OpenRestriction
import HigherToposTheory.Chapter7.OpenSubsetSlices

/-!
# Non-hypercomplete weak-bouquet × Hilbert-cube witness and controls for HTT 7.1.5.8 & 7.1.5.10

Discriminating examples at a symbolic universe `u` exercising every main theorem of
`HigherToposTheory.Chapter7.ClosedCoverEquivalenceDetection` (unconditional HTT Proposition
`7.1.5.8` and HTT Remark `7.1.5.10`), following `@u9lyfish`'s strict scope test on
[Hub `#3583#issuecomment-8128743700`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3583#issuecomment-8128743700)
and `@Yonoha`'s countable weak bouquet on
[Hub `#3583#issuecomment-7953577208`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3583#issuecomment-7953577208).

## Contents

1. **Strict non-hypercomplete, non-interior-exhausted moving witness (`BouquetHilbert.{u}`):**
   The product `WeakBouquet.{u} × HilbertCube.{u}` of `@Yonoha`'s countable weak bouquet of
   convergent sequences with the Hilbert cube `Q = [0, 1]^ℕ` (from
   `HigherToposTheory.Chapter7.HilbertCubeNonHypercomplete`), equipped with the closed filtration
   `bouquetHilbertStage n = bouquetStage n ×ˢ Set.univ`, satisfies simultaneously:
   * `IsSequentialDirectLimit bouquetHilbertStage` (by `IsSequentialDirectLimit.prod_locallyCompact`,
     HTT Remark `7.1.5.9`),
   * `∀ n, IsClosed (bouquetHilbertStage n)` and successive closed embeddings
     `∀ n, IsClosed ((Subtype.val : bouquetHilbertStage (n + 1) → _) ⁻¹' bouquetHilbertStage n)`,
   * **strictly moving**: `∀ n, bouquetHilbertStage n ⊂ bouquetHilbertStage (n + 1)`,
   * **strictly non-interior-exhausted**:
     `∀ n, ¬ (bouquetHilbertStage n ⊆ interior (bouquetHilbertStage (n + 1)))` (outside
     `ExhaustionSheafColimit`),
   * **non-hypercomplete total space AND non-hypercomplete stages**:
     `hypercompletion (Shv(ULift BouquetHilbert)) ≠ ⊤` and
     `∀ n, hypercompletion (Shv(ULift (bouquetHilbertStage n))) ≠ ⊤` (via retraction onto
     `HilbertCube` and `hypercompletion_sheavesOfSpace_hilbertCube_ne_top` — strictly outside the
     hypercomplete and locally-finite-dimensional specializations of `ClosedExhaustionSheafDescent`),
   * explicit `HasSequentialRetractions bouquetHilbertStage _`, compact Hausdorff stages, and
     paracompact Hausdorff total space.
   On this witness we instantiate `exists_closedExhaustionEquivalence_geometricMorphism`,
   `isLimitDiagram_and_isColimitDiagram_closedExhaustion` (unconditional **HTT Proposition 7.1.5.8**),
   `isLimitDiagram_and_isColimitDiagram_of_sequential_retract_filtration`, and
   `isLimitDiagram_and_isColimitDiagram_of_sequential_retract_filtration_closedSucc` (unconditional
   **HTT Remark 7.1.5.10**).
2. **Non-monotone countable closed cover witness (`ULift.{u} ℕ`):**
   Pairwise disjoint closed singletons `fun n ↦ {ULift.up n}` satisfy `¬ Monotone` while
   instantiating `exists_globalSection_of_isFinal_sheafPullback_closedCover`,
   `isIso_sheafGlobalSections_of_forall_isIso_sheafPullback_closedCover`, and
   `isIso_of_forall_isIso_sheafPullback_closedCover`.
3. **Negative contrast (omitting the covering hypothesis `hCov` breaks detection):**
   On compact Hausdorff discrete `ULift.{u} Bool` with constant closed family `A _ = {ULift.up false}`
   (missing `ULift.up true`), we construct an explicit sheaf `F` and morphism `f : Edge F G` into
   the terminal sheaf such that `sheafPullback (stageIncl A n) F` is terminal and
   `f.map (sheafPullback (stageIncl A n))` is an equivalence for every `n : ℕ`, yet `F` has no
   global section (`IsEmpty`) and `¬ IsIso (homMk f)`.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet Set TopologicalSpace Topology
open LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.OpenCoverSheafTower
open HigherToposTheory.ClosedExhaustionSheafDescent
open HigherToposTheory.ClosedCoverEquivalenceDetection
open HigherToposTheory.RelativeSingularNotHypercomplete
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace Examples.ClosedCoverEquivalenceDetection

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Part 1: Countable weak bouquet × Hilbert cube (`BouquetHilbert.{u}`) -/

/-- Countable weak bouquet of convergent sequences at universe `u`. -/
@[ext]
private structure WeakBouquet : Type u where
  val : ULift.{u, 0} (Option (ℕ × ℕ))

private def WeakBouquet.base : WeakBouquet.{u} := ⟨ULift.up none⟩
private def WeakBouquet.spike (k m : ℕ) : WeakBouquet.{u} := ⟨ULift.up (some (k, m))⟩

private theorem WeakBouquet.base_ne_spike (k m : ℕ) :
    WeakBouquet.base.{u} ≠ WeakBouquet.spike.{u} k m := fun h ↦ by
  have := congrArg (fun x : WeakBouquet.{u} ↦ x.val.down) h
  cases this

private theorem WeakBouquet.spike_inj {k₁ m₁ k₂ m₂ : ℕ}
    (h : WeakBouquet.spike.{u} k₁ m₁ = WeakBouquet.spike.{u} k₂ m₂) :
    k₁ = k₂ ∧ m₁ = m₂ := by
  have h1 := congrArg (fun x : WeakBouquet.{u} ↦ x.val.down) h
  cases h1
  exact ⟨rfl, rfl⟩

private instance instTopologicalSpaceWeakBouquet : TopologicalSpace WeakBouquet.{u} where
  IsOpen U :=
    WeakBouquet.base ∈ U → ∀ k : ℕ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → WeakBouquet.spike k m ∈ U
  isOpen_univ := fun _ _ ↦ ⟨0, fun _ _ ↦ trivial⟩
  isOpen_inter s t hs ht := fun h k ↦ by
    obtain ⟨Ns, hNs⟩ := hs h.1 k
    obtain ⟨Nt, hNt⟩ := ht h.2 k
    exact ⟨max Ns Nt, fun m hm ↦
      ⟨hNs m (le_trans (le_max_left _ _) hm), hNt m (le_trans (le_max_right _ _) hm)⟩⟩
  isOpen_sUnion S hS := fun ⟨U, hUS, hBaseU⟩ k ↦ by
    obtain ⟨N, hN⟩ := hS U hUS hBaseU k
    exact ⟨N, fun m hm ↦ ⟨U, hUS, hN m hm⟩⟩

private theorem isOpen_weakBouquet_iff {U : Set WeakBouquet.{u}} :
    IsOpen U ↔
      (WeakBouquet.base ∈ U → ∀ k : ℕ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → WeakBouquet.spike k m ∈ U) :=
  Iff.rfl

private instance instT2SpaceWeakBouquet : T2Space WeakBouquet.{u} where
  t2 := by
    intro x y hxy
    have hSing (k m : ℕ) : IsOpen ({WeakBouquet.spike.{u} k m} : Set WeakBouquet.{u}) :=
      isOpen_weakBouquet_iff.2 fun h ↦ False.elim (WeakBouquet.base_ne_spike k m h)
    have hCompl (k₀ m₀ : ℕ) : IsOpen (({WeakBouquet.spike.{u} k₀ m₀} : Set WeakBouquet.{u})ᶜ) :=
      isOpen_weakBouquet_iff.2 fun _ k ↦ by
        by_cases hk : k = k₀
        · subst hk
          exact ⟨m₀ + 1, fun m hm hEq ↦ by have := (WeakBouquet.spike_inj hEq).2; omega⟩
        · exact ⟨0, fun m _ hEq ↦ hk (WeakBouquet.spike_inj hEq).1⟩
    rcases x with ⟨⟨_ | ⟨kx, mx⟩⟩⟩ <;> rcases y with ⟨⟨_ | ⟨ky, my⟩⟩⟩
    · exact False.elim (hxy rfl)
    · exact ⟨({WeakBouquet.spike ky my} : Set WeakBouquet.{u})ᶜ, {WeakBouquet.spike ky my},
        hCompl ky my, hSing ky my, fun h ↦ WeakBouquet.base_ne_spike ky my h, rfl,
        disjoint_compl_left⟩
    · exact ⟨{WeakBouquet.spike kx mx}, ({WeakBouquet.spike kx mx} : Set WeakBouquet.{u})ᶜ,
        hSing kx mx, hCompl kx mx, rfl, fun h ↦ WeakBouquet.base_ne_spike kx mx h,
        disjoint_compl_right⟩
    · exact ⟨{WeakBouquet.spike kx mx}, {WeakBouquet.spike ky my},
        hSing kx mx, hSing ky my, rfl, rfl, Set.disjoint_singleton.2 hxy⟩

private def bouquetStage (n : ℕ) : Set WeakBouquet.{u} :=
  {x | match x.val.down with
    | none => True
    | some (k, _) => k ≤ n}

private theorem monotone_bouquetStage : Monotone bouquetStage.{u} := by
  intro m n hmn x hx
  rcases x with ⟨⟨_ | ⟨k, j⟩⟩⟩
  · trivial
  · exact le_trans hx hmn

private theorem isClosed_bouquetStage (n : ℕ) : IsClosed (bouquetStage.{u} n) := by
  rw [← isOpen_compl_iff, isOpen_weakBouquet_iff]
  intro hBase
  exact False.elim (hBase trivial)

private theorem isSequentialDirectLimit_bouquetStage :
    IsSequentialDirectLimit bouquetStage.{u} where
  mono := monotone_bouquetStage
  iUnion_eq := by
    ext ⟨⟨x⟩⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    cases x with
    | none => exact ⟨0, trivial⟩
    | some km => exact ⟨km.1, show km.1 ≤ km.1 from le_rfl⟩
  isOpen_iff U := by
    refine ⟨fun hU n ↦ hU.preimage continuous_subtype_val, fun hOpen ↦ ?_⟩
    rw [isOpen_weakBouquet_iff]
    intro hBase k
    obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.1 (hOpen k)
    have hBaseV : WeakBouquet.base.{u} ∈ V := by
      have h1 : (⟨WeakBouquet.base.{u}, trivial⟩ : bouquetStage.{u} k) ∈
          (Subtype.val : bouquetStage.{u} k → WeakBouquet.{u}) ⁻¹' U := hBase
      rw [← hVeq] at h1
      exact h1
    obtain ⟨N, hN⟩ := (isOpen_weakBouquet_iff.1 hVopen) hBaseV k
    refine ⟨N, fun m hm ↦ ?_⟩
    have hInV : (⟨WeakBouquet.spike.{u} k m, show k ≤ k from le_rfl⟩ : bouquetStage.{u} k) ∈
        (Subtype.val : bouquetStage.{u} k → WeakBouquet.{u}) ⁻¹' V := hN m hm
    rw [hVeq] at hInV
    exact hInV

private instance instCompactSpaceBouquetStage (n : ℕ) : CompactSpace (bouquetStage.{u} n) := by
  refine ⟨isCompact_iff_finite_subcover.2 fun {ι} U hUopen hUcov ↦ ?_⟩
  have hBaseCov : (⟨WeakBouquet.base.{u}, trivial⟩ : bouquetStage.{u} n) ∈ ⋃ i, U i :=
    hUcov (Set.mem_univ _)
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.1 hBaseCov
  obtain ⟨V₀, hV₀open, hV₀eq⟩ := isOpen_induced_iff.1 (hUopen i₀)
  have hBaseV₀ : WeakBouquet.base.{u} ∈ V₀ := by
    have : (⟨WeakBouquet.base.{u}, trivial⟩ : bouquetStage.{u} n) ∈
        (Subtype.val : bouquetStage.{u} n → WeakBouquet.{u}) ⁻¹' V₀ := by
      rw [hV₀eq]; exact hi₀
    exact this
  choose N hN using fun k : Fin (n + 1) ↦ (isOpen_weakBouquet_iff.1 hV₀open) hBaseV₀ k.1
  let bad : Set (bouquetStage.{u} n) :=
    ⋃ k : Fin (n + 1), ⋃ m : Fin (N k),
      ({⟨WeakBouquet.spike.{u} k.1 m.1, Nat.lt_succ_iff.1 k.2⟩} : Set (bouquetStage.{u} n))
  have hBadFin : bad.Finite :=
    Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦ Set.finite_singleton _
  have hSub : (Set.univ \ U i₀) ⊆ bad := by
    intro ⟨⟨⟨x⟩⟩, hx⟩ hNot
    cases x with
    | none => exact False.elim (hNot.2 hi₀)
    | some km =>
      rcases km with ⟨k, m⟩
      have hk : k < n + 1 := Nat.lt_succ_iff.2 hx
      by_cases hm : N ⟨k, hk⟩ ≤ m
      · have hInU : (⟨WeakBouquet.spike.{u} k m, hx⟩ : bouquetStage.{u} n) ∈ U i₀ := by
          rw [← hV₀eq]; exact hN ⟨k, hk⟩ m hm
        exact False.elim (hNot.2 hInU)
      · exact Set.mem_iUnion.2 ⟨⟨k, hk⟩, Set.mem_iUnion.2 ⟨⟨m, Nat.lt_of_not_ge hm⟩, rfl⟩⟩
  choose f hf using fun x : bad ↦ Set.mem_iUnion.1 (hUcov (Set.mem_univ (x : bouquetStage.{u} n)))
  classical
  let s : Finset ι :=
    insert i₀ (hBadFin.toFinset.attach.image fun x ↦ f ⟨x.1, hBadFin.mem_toFinset.1 x.2⟩)
  refine ⟨s, fun x _ ↦ ?_⟩
  by_cases hx : x ∈ U i₀
  · exact Set.mem_iUnion₂.2 ⟨i₀, Finset.mem_insert_self _ _, hx⟩
  · have hxBad : x ∈ bad := hSub ⟨trivial, hx⟩
    exact Set.mem_iUnion₂.2 ⟨f ⟨x, hxBad⟩, Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨⟨x, hBadFin.mem_toFinset.2 hxBad⟩, Finset.mem_attach _ _, rfl⟩),
      hf ⟨x, hxBad⟩⟩

private def bouquetRetractFun (n : ℕ) (x : bouquetStage.{u} (n + 1)) : bouquetStage.{u} n :=
  match x.1.val.down with
  | none => ⟨WeakBouquet.base.{u}, trivial⟩
  | some (k, m) =>
    if hk : k ≤ n then ⟨WeakBouquet.spike.{u} k m, hk⟩
    else ⟨WeakBouquet.base.{u}, trivial⟩

private theorem continuous_bouquetRetractFun (n : ℕ) :
    Continuous (bouquetRetractFun.{u} n) := by
  rw [continuous_def]
  intro U hU
  obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.1 hU
  by_cases hBase : WeakBouquet.base.{u} ∈ V
  · let W : Set WeakBouquet.{u} := V ∪ {x | ∃ m : ℕ, x = WeakBouquet.spike (n + 1) m}
    have hWopen : IsOpen W := isOpen_weakBouquet_iff.2 fun _ k ↦ by
      obtain ⟨N, hN⟩ := (isOpen_weakBouquet_iff.1 hVopen) hBase k
      exact ⟨N, fun m hm ↦ Or.inl (hN m hm)⟩
    have hPre : bouquetRetractFun.{u} n ⁻¹' U =
        (Subtype.val : bouquetStage.{u} (n + 1) → WeakBouquet.{u}) ⁻¹' W := by
      ext ⟨⟨⟨x⟩⟩, hx⟩
      cases x with
      | none =>
        simp only [Set.mem_preimage, bouquetRetractFun, ← hVeq, W, Set.mem_union]
        exact ⟨fun h ↦ Or.inl h, fun _ ↦ hBase⟩
      | some km =>
        rcases km with ⟨k, m⟩
        by_cases hk : k ≤ n
        · simp only [Set.mem_preimage, bouquetRetractFun, hk, ↓reduceDIte, ← hVeq, W, Set.mem_union]
          refine ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun ⟨m', hm'⟩ ↦ ?_⟩
          have := (WeakBouquet.spike_inj hm').1; omega
        · have hkEq : k = n + 1 := by have hle : k ≤ n + 1 := hx; omega
          subst hkEq
          simp only [Set.mem_preimage, bouquetRetractFun, hk, ↓reduceDIte, ← hVeq, W, Set.mem_union]
          exact ⟨fun _ ↦ Or.inr ⟨m, rfl⟩, fun _ ↦ hBase⟩
    rw [hPre]
    exact hWopen.preimage continuous_subtype_val
  · let W : Set WeakBouquet.{u} := V ∩ bouquetStage.{u} n
    have hWopen : IsOpen W := isOpen_weakBouquet_iff.2 fun h ↦ False.elim (hBase h.1)
    have hPre : bouquetRetractFun.{u} n ⁻¹' U =
        (Subtype.val : bouquetStage.{u} (n + 1) → WeakBouquet.{u}) ⁻¹' W := by
      ext ⟨⟨⟨x⟩⟩, hx⟩
      cases x with
      | none =>
        simp only [Set.mem_preimage, bouquetRetractFun, ← hVeq, W, Set.mem_inter_iff]
        exact ⟨fun h ↦ False.elim (hBase h), fun h ↦ False.elim (hBase h.1)⟩
      | some km =>
        rcases km with ⟨k, m⟩
        by_cases hk : k ≤ n
        · simp only [Set.mem_preimage, bouquetRetractFun, hk, ↓reduceDIte, ← hVeq, W, Set.mem_inter_iff]
          exact ⟨fun h ↦ ⟨h, hk⟩, fun h ↦ h.1⟩
        · simp only [Set.mem_preimage, bouquetRetractFun, hk, ↓reduceDIte, ← hVeq, W, Set.mem_inter_iff]
          exact ⟨fun h ↦ False.elim (hBase h), fun h ↦ False.elim (hk h.2)⟩
    rw [hPre]
    exact hWopen.preimage continuous_subtype_val

/-- The product `WeakBouquet.{u} × HilbertCube.{u}`: non-hypercomplete, non-interior-exhausted
paracompact Hausdorff sequential retract filtration. -/
private abbrev BouquetHilbert : Type u := WeakBouquet.{u} × HilbertCube.{u}

/-- The `n`-th closed stage `bouquetStage n ×ˢ Set.univ ⊆ BouquetHilbert`. -/
private def bouquetHilbertStage (n : ℕ) : Set BouquetHilbert.{u} :=
  bouquetStage.{u} n ×ˢ Set.univ

private theorem monotone_bouquetHilbertStage : Monotone bouquetHilbertStage.{u} :=
  fun _ _ hmn ↦ Set.prod_mono (monotone_bouquetStage hmn) Subset.rfl

private theorem isSequentialDirectLimit_bouquetHilbertStage :
    IsSequentialDirectLimit bouquetHilbertStage.{u} :=
  isSequentialDirectLimit_bouquetStage.prod_locallyCompact (Y := HilbertCube.{u})

private theorem isClosed_bouquetHilbertStage (n : ℕ) :
    IsClosed (bouquetHilbertStage.{u} n) :=
  (isClosed_bouquetStage n).prod isClosed_univ

private theorem isClosed_succ_bouquetHilbertStage (n : ℕ) :
    IsClosed ((Subtype.val : bouquetHilbertStage.{u} (n + 1) → BouquetHilbert.{u}) ⁻¹'
      bouquetHilbertStage.{u} n) :=
  (isClosed_bouquetHilbertStage n).preimage continuous_subtype_val

/-- Explicit basepoint of `HilbertCube.{u}` (all coordinates `0`). -/
private def hilbertOrigin : HilbertCube.{u} :=
  fun _ ↦ ULift.up ⟨0, Set.left_mem_Icc.2 zero_le_one⟩

/-- Strictly moving stages: `bouquetHilbertStage n ⊂ bouquetHilbertStage (n + 1)`. -/
theorem strictlyMoving_bouquetHilbertStage (n : ℕ) :
    bouquetHilbertStage.{u} n ⊂ bouquetHilbertStage.{u} (n + 1) := by
  refine Set.ssubset_iff_subset_ne.2 ⟨monotone_bouquetHilbertStage (Nat.le_succ n), fun h ↦ ?_⟩
  have hMem : (WeakBouquet.spike.{u} (n + 1) 0, hilbertOrigin.{u}) ∈ bouquetHilbertStage.{u} (n + 1) :=
    ⟨show n + 1 ≤ n + 1 from le_rfl, trivial⟩
  rw [← h] at hMem
  exact Nat.not_succ_le_self n hMem.1

/-- Strictly non-interior-exhausted: `(base, hilbertOrigin) ∉ interior (bouquetHilbertStage n)`. -/
theorem not_subset_interior_succ_bouquetHilbertStage (n : ℕ) :
    ¬ (bouquetHilbertStage.{u} n ⊆ interior (bouquetHilbertStage.{u} (n + 1))) := by
  intro hSub
  have hMem : (WeakBouquet.base.{u}, hilbertOrigin.{u}) ∈ interior (bouquetHilbertStage.{u} (n + 1)) :=
    hSub ⟨trivial, trivial⟩
  obtain ⟨U, V, hUopen, _, hBaseU, hOrigV, hUVsub⟩ :=
    isOpen_prod_iff.1 isOpen_interior WeakBouquet.base hilbertOrigin hMem
  obtain ⟨N, hN⟩ := (isOpen_weakBouquet_iff.1 hUopen) hBaseU (n + 2)
  have hIn : (WeakBouquet.spike.{u} (n + 2) N, hilbertOrigin.{u}) ∈ bouquetHilbertStage.{u} (n + 1) :=
    interior_subset (hUVsub ⟨hN N le_rfl, hOrigV⟩)
  exact Nat.not_succ_le_self (n + 1) hIn.1

/-- Each stage `bouquetHilbertStage.{u} n` is homeomorphic to `bouquetStage.{u} n × HilbertCube.{u}`,
hence compact Hausdorff (and paracompact). -/
private def bouquetHilbertStageHomeomorph (n : ℕ) :
    bouquetHilbertStage.{u} n ≃ₜ bouquetStage.{u} n × HilbertCube.{u} where
  toFun x := (⟨x.1.1, x.2.1⟩, x.1.2)
  invFun y := ⟨(y.1.1, y.2), ⟨y.1.2, trivial⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _

private instance instCompactSpaceBouquetHilbertStage (n : ℕ) :
    CompactSpace (bouquetHilbertStage.{u} n) :=
  (bouquetHilbertStageHomeomorph n).symm.compactSpace

/-- Explicit continuous stage retractions for `bouquetHilbertStage.{u}` (HTT Remark 7.1.5.10). -/
private def bouquetHilbertSequentialRetractions :
    HasSequentialRetractions bouquetHilbertStage.{u} monotone_bouquetHilbertStage where
  nbhd _ := Set.univ
  isOpen_nbhd _ := isOpen_univ
  subset_nbhd _ _ := trivial
  retract n :=
    ⟨fun x ↦ ⟨((bouquetRetractFun n ⟨x.1.1.1, x.1.2.1⟩).1, x.1.1.2),
      ⟨(bouquetRetractFun n ⟨x.1.1.1, x.1.2.1⟩).2, trivial⟩⟩,
      by
        have h1 : Continuous (fun x : (Set.univ : Set (bouquetHilbertStage.{u} (n + 1))) ↦
            bouquetRetractFun n ⟨x.1.1.1, x.1.2.1⟩) :=
          (continuous_bouquetRetractFun n).comp
            ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
        have h2 : Continuous (fun x : (Set.univ : Set (bouquetHilbertStage.{u} (n + 1))) ↦
            x.1.1.2) :=
          continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
        exact ((continuous_subtype_val.comp h1).prodMk h2).subtype_mk _⟩
  retract_self n x := by
    apply Subtype.ext
    apply Prod.ext
    · rcases x with ⟨⟨⟨⟨_ | ⟨k, m⟩⟩⟩, q⟩, ⟨hx, _⟩⟩
      · rfl
      · have hk : k ≤ n := hx
        simp [bouquetRetractFun, hk, WeakBouquet.spike]
    · rfl

/-- Any space `Z` that retracts onto `HilbertCube.{u}` has non-hypercomplete sheaf topos
`Shv(ULift Z)`. -/
private theorem hypercompletion_ne_top_of_retract_hilbertCube {Z : Type u} [TopologicalSpace Z]
    (i : C(HilbertCube.{u}, Z)) (p : C(Z, HilbertCube.{u}))
    (hpi : p.comp i = ContinuousMap.id HilbertCube.{u}) :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} Z) spaces.{u} : SSet.{u + 1}) ≠ ⊤ := by
  intro hHypZ
  apply hypercompletion_sheavesOfSpace_hilbertCube_ne_top.{u}
  refine hypercompletion_eq_top_iff.2 fun e he ↦ ?_
  let i' : C(ULift.{u + 1} HilbertCube.{u}, ULift.{u + 1} Z) := uliftContinuousMap.{u, u + 1} i
  let p' : C(ULift.{u + 1} Z, ULift.{u + 1} HilbertCube.{u}) := uliftContinuousMap.{u, u + 1} p
  have hpi' : p'.comp i' = ContinuousMap.id (ULift.{u + 1} HilbertCube.{u}) :=
    ContinuousMap.ext fun ⟨q⟩ ↦ congrArg ULift.up (congrArg (fun f : C(HilbertCube.{u}, HilbertCube.{u}) ↦ f q) hpi)
  let f : Edge _ _ := Edge.mk' (SSet.yonedaEquiv e)
  have hfConn : IsNConnective ⊤ f := he
  -- `sheafPullback p'` preserves `∞`-connective morphisms.
  have hpConn : IsNConnective ⊤ (f.map (sheafPullback p')) := by
    refine isNConnective_top_iff.2 fun m ↦ ?_
    exact (isInfinityTopos_sheavesOfSpace _).connectivityAmbient.isNConnective_map_of_isLeftExact
      (isInfinityTopos_sheavesOfSpace _).connectivityAmbient
      (isLeftExact_sheafPullback p')
      (fun _ _ g hg ↦ (sheafPullback_isLeftAdjoint p').isEffectiveEpimorphism_map
        (isLeftExact_sheafPullback p') hg)
      m (isNConnective_top_iff.1 hfConn m)
  -- Since `Shv(ULift Z)` is hypercomplete, `f.map (sheafPullback p')` is an equivalence.
  have hpIso : IsIso (homMk (f.map (sheafPullback p'))) := by
    have hEq := hypercompletion_eq_top_iff.1 hHypZ
      (SSet.yonedaEquiv.symm (f.map (sheafPullback p')).edge)
      (by
        change IsNConnective ⊤ (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm
          (f.map (sheafPullback p')).edge)))
        exact (isNConnective_iff_of_edge_eq (Equiv.apply_symm_apply _ _) ⊤).2 hpConn)
    exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (f.map (sheafPullback p')).edge))) (f.map (sheafPullback p'))
      (Equiv.apply_symm_apply _ _) hEq
  -- Pull back along `i'` and use `sheafPullback p' ≫ sheafPullback i' ≃ 𝟙`.
  have hpiIso : IsIso (homMk (f.map (sheafPullback p' ≫ sheafPullback i'))) := by
    have h := (mapHomotopyCategory (sheafPullback i')).map_isIso (homMk (f.map (sheafPullback p')))
    rw [mapHomotopyCategory_map_homMk] at h
    exact isIso_homMk_of_edge_eq _ _ rfl h
  have hCompAdj : IsQuasicategoryLeftAdjoint (sheafPullback p' ≫ sheafPullback i')
      (sheafDirectImage i' spaces.{u} ≫ sheafDirectImage p' spaces.{u}) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ (sheafPullback_isLeftAdjoint p')
      (sheafPullback_isLeftAdjoint i')
  have hDirId : sheafDirectImage i' spaces.{u} ≫ sheafDirectImage p' spaces.{u} = 𝟙 _ := by
    rw [← sheafDirectImage_comp, hpi', sheafDirectImage_id]
  rw [hDirId] at hCompAdj
  have hIdAdj : IsQuasicategoryLeftAdjoint
      (𝟙 (sheavesOfSpace (ULift.{u + 1} HilbertCube.{u}) spaces.{u} : SSet.{u + 1}))
      (𝟙 _) :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id (AreHomotopic.refl _) (AreHomotopic.refl _)
  have hHomId : AreHomotopic (sheafPullback p' ≫ sheafPullback i') (𝟙 _) :=
    IsQuasicategoryLeftAdjoint.areHomotopic_leftAdjoint_of_universe hCompAdj hIdAdj
  obtain ⟨θ⟩ := hHomId.nonempty_mapHomotopyCategory_iso
  let x₀ := SimplicialObject.δ
    (sheavesOfSpace (ULift.{u + 1} HilbertCube.{u}) spaces.{u} : SSet.{u + 1}) 1 (SSet.yonedaEquiv e)
  let x₁ := SimplicialObject.δ
    (sheavesOfSpace (ULift.{u + 1} HilbertCube.{u}) spaces.{u} : SSet.{u + 1}) 0 (SSet.yonedaEquiv e)
  have hNat := θ.hom.naturality (homMk f)
  simp only [mapHomotopyCategory_map_homMk] at hNat
  have h1 : IsIso (homMk (f.map (sheafPullback p' ≫ sheafPullback i')) ≫
      θ.hom.app (HomotopyCategory.mk x₁)) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ hpiIso inferInstance
  have h2 : IsIso (θ.hom.app (HomotopyCategory.mk x₀) ≫ homMk (f.map (𝟙 _))) := by
    rw [← hNat]; exact h1
  have hfIdIso : IsIso (homMk (f.map (𝟙 _))) :=
    IsIso.of_isIso_comp_left (θ.hom.app (HomotopyCategory.mk x₀)) _
  exact isIso_homMk_of_edge_eq (f.map (𝟙 _)) f rfl hfIdIso

/-- **Non-hypercompleteness of `Shv(ULift BouquetHilbert)`**: strictly outside every
hypercomplete or finite-covering-dimension specialization of HTT Proposition 7.1.5.8! -/
theorem hypercompletion_bouquetHilbert_ne_top :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} BouquetHilbert.{u}) spaces.{u} : SSet.{u + 1}) ≠ ⊤ :=
  hypercompletion_ne_top_of_retract_hilbertCube
    ⟨fun q ↦ (WeakBouquet.base, q), continuous_const.prodMk continuous_id⟩
    ⟨Prod.snd, continuous_snd⟩
    (by ext q; rfl)

/-- **Non-hypercompleteness of every stage `Shv(ULift (bouquetHilbertStage n))`**. -/
theorem hypercompletion_bouquetHilbertStage_ne_top (n : ℕ) :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} (bouquetHilbertStage.{u} n)) spaces.{u} :
      SSet.{u + 1}) ≠ ⊤ :=
  hypercompletion_ne_top_of_retract_hilbertCube
    ⟨fun q ↦ ⟨(WeakBouquet.base, q), ⟨trivial, trivial⟩⟩,
      (continuous_const.prodMk continuous_id).subtype_mk _⟩
    ⟨fun x ↦ x.1.2, continuous_snd.comp continuous_subtype_val⟩
    (by ext q; rfl)

/-- **Unconditional HTT Remark `7.1.5.10` (successive closed-embedding form) on non-hypercomplete
`BouquetHilbert.{u}`**: simultaneously proves `ParacompactSpace`, `T2Space`, `LTop` limit,
`largeCatInfinity` limit, and `rTop` colimit without hypercompleteness, covering dimension, or
interior cover! -/
example :
    ParacompactSpace BouquetHilbert.{u} ∧ T2Space BouquetHilbert.{u} ∧
      IsLimitDiagram (strictClosedExhaustionLTopCone bouquetHilbertStage.{u}
        isSequentialDirectLimit_bouquetHilbertStage.mono) ∧
      IsLimitDiagram (strictClosedExhaustionLTopCone bouquetHilbertStage.{u}
        isSequentialDirectLimit_bouquetHilbertStage.mono ≫ LTop.{u}.ι) ∧
      IsColimitDiagram (strictClosedExhaustionRTopCocone bouquetHilbertStage.{u}
        isSequentialDirectLimit_bouquetHilbertStage.mono) :=
  isLimitDiagram_and_isColimitDiagram_of_sequential_retract_filtration_closedSucc
    isSequentialDirectLimit_bouquetHilbertStage
    isClosed_succ_bouquetHilbertStage
    (fun _ ↦ inferInstance)
    (fun _ ↦ inferInstance)
    bouquetHilbertSequentialRetractions

/-- **Unconditional HTT Proposition `7.1.5.8` and comparison equivalence on non-hypercomplete
`BouquetHilbert.{u}`**. -/
example :
    let E := strictClosedExhaustionTower bouquetHilbertStage.{u}
      isSequentialDirectLimit_bouquetHilbertStage.mono
    letI : (Limits.limit E).Quasicategory :=
      quasicategory_limit_strictClosedExhaustionTower bouquetHilbertStage.{u}
        isSequentialDirectLimit_bouquetHilbertStage.mono
    (∃ (φ : GeometricMorphism.{u, u + 1} (Limits.limit E)
        (sheavesOfSpace (ULift.{u + 1} BouquetHilbert.{u}) spaces.{u} : SSet.{u + 1})),
      (∀ m : ℕ, AreHomotopic
        (φ.inverseImage ≫ Limits.limit.π E (towerStage m))
        (sheafPullback (stageIncl bouquetHilbertStage.{u} m) ≫
          strictClosedExhaustionStageEquiv bouquetHilbertStage.{u}
            isSequentialDirectLimit_bouquetHilbertStage.mono m)) ∧
      SSet.categoricalEquivalences φ.inverseImage ∧
      SSet.categoricalEquivalences φ.pushforward) ∧
    IsLimitDiagram (strictClosedExhaustionLTopCone bouquetHilbertStage.{u}
      isSequentialDirectLimit_bouquetHilbertStage.mono) ∧
    IsLimitDiagram (strictClosedExhaustionLTopCone bouquetHilbertStage.{u}
      isSequentialDirectLimit_bouquetHilbertStage.mono ≫ LTop.{u}.ι) ∧
    IsColimitDiagram (strictClosedExhaustionRTopCocone bouquetHilbertStage.{u}
      isSequentialDirectLimit_bouquetHilbertStage.mono) := by
  obtain ⟨hPara, _, _⟩ :=
    isLimitDiagram_and_isColimitDiagram_of_sequential_retract_filtration
      isSequentialDirectLimit_bouquetHilbertStage
      isClosed_bouquetHilbertStage
      (fun _ ↦ inferInstance)
      (fun _ ↦ inferInstance)
      bouquetHilbertSequentialRetractions
  let : ParacompactSpace BouquetHilbert.{u} := hPara
  exact ⟨exists_closedExhaustionEquivalence_geometricMorphism
      isSequentialDirectLimit_bouquetHilbertStage isClosed_bouquetHilbertStage,
    isLimitDiagram_and_isColimitDiagram_closedExhaustion
      isSequentialDirectLimit_bouquetHilbertStage isClosed_bouquetHilbertStage⟩

/-! ### Part 2: Non-monotone countable closed cover witness (`ULift.{u} ℕ`) -/

/-- Pairwise disjoint singleton closed cover of discrete `ULift.{u} ℕ`: NOT monotone, yet
`isIso_of_forall_isIso_sheafPullback_closedCover` applies directly. -/
private def natSingletons : ℕ → Set (ULift.{u} ℕ) := fun n ↦ {ULift.up n}

theorem not_monotone_natSingletons : ¬ Monotone natSingletons.{u} := fun h ↦ by
  have h01 : ULift.up 0 ∈ natSingletons.{u} 1 := h (Nat.zero_le 1) rfl
  exact Nat.zero_ne_one (congrArg ULift.down h01)

/-- Closed-cover global section existence, global-section equivalence, and sheaf equivalence
detection instantiated on the non-monotone singleton cover of `ULift.{u} ℕ`. -/
example
    (H : (sheavesOfSpace (ULift.{u + 1} (ULift.{u} ℕ)) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (hH : ∀ n, IsFinal (sheavesOfSpace (ULift.{u + 1} (natSingletons.{u} n)) spaces.{u})
      ((sheafPullback (stageIncl natSingletons.{u} n)).app (op ⦋0⦌) H))
    {F G : (sheavesOfSpace (ULift.{u + 1} (ULift.{u} ℕ)) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (f : Edge F G)
    (hf : ∀ n, IsIso (homMk (f.map (sheafPullback (stageIncl natSingletons.{u} n))))) :
    Nonempty ((spaces.vertexEquiv ((sheafGlobalSections (ULift.{u + 1} (ULift.{u} ℕ)) spaces.{u}).app
        (op ⦋0⦌) H)).obj _⦋0⦌) ∧
      IsIso (homMk (f.map (sheafGlobalSections (ULift.{u + 1} (ULift.{u} ℕ)) spaces.{u}))) ∧
      IsIso (homMk f) := by
  have hClosed (n : ℕ) : IsClosed (natSingletons.{u} n) := isClosed_discrete _
  have hCov : (⋃ n, natSingletons.{u} n) = Set.univ := by
    ext ⟨n⟩; exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.2 ⟨n, rfl⟩⟩
  exact ⟨exists_globalSection_of_isFinal_sheafPullback_closedCover hClosed hCov H hH,
    isIso_sheafGlobalSections_of_forall_isIso_sheafPullback_closedCover hClosed hCov f hf,
    isIso_of_forall_isIso_sheafPullback_closedCover hClosed hCov f hf⟩

/-! ### Part 3: Negative contrast (dropping the covering condition `hCov` breaks detection) -/

/-- Constant closed family `A _ = {ULift.up false}` on compact Hausdorff discrete `ULift.{u} Bool`:
closed, monotone, paracompact Hausdorff, but missing `ULift.up true`. -/
private def boolFalseOnly : ℕ → Set (ULift.{u} Bool) := fun _ ↦ {ULift.up false}

/-- **Negative contrast**: without the covering condition `(⋃ n, A n) = Set.univ`, there exists a
sheaf `F` and morphism `f : Edge F G` on compact Hausdorff `ULift.{u} Bool` such that:
1. `sheafPullback (stageIncl boolFalseOnly n) F` is terminal for every `n : ℕ`,
2. `f.map (sheafPullback (stageIncl boolFalseOnly n))` is an equivalence for every `n : ℕ`, yet
3. `F` has NO global section (`IsEmpty`), and
4. `¬ IsIso (homMk f)`! -/
theorem nonCovering_closed_family_refutes_detection :
    (∀ n, IsClosed (boolFalseOnly.{u} n)) ∧
    (⋃ n, boolFalseOnly.{u} n) ≠ Set.univ ∧
    ∃ (F G : (sheavesOfSpace (ULift.{u + 1} (ULift.{u} Bool)) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
      (f : Edge F G),
      (∀ n, IsFinal (sheavesOfSpace (ULift.{u + 1} (boolFalseOnly.{u} n)) spaces.{u})
        ((sheafPullback (stageIncl boolFalseOnly.{u} n)).app (op ⦋0⦌) F)) ∧
      (∀ n, IsIso (homMk (f.map (sheafPullback (stageIncl boolFalseOnly.{u} n))))) ∧
      IsEmpty ((spaces.vertexEquiv ((sheafGlobalSections (ULift.{u + 1} (ULift.{u} Bool))
        spaces.{u}).app (op ⦋0⦌) F)).obj _⦋0⦌) ∧
      ¬ IsIso (homMk f) := by
  refine ⟨fun _ ↦ isClosed_discrete _, ?_, ?_⟩
  · intro hEq
    have hMem : ULift.up true ∈ ⋃ n, boolFalseOnly.{u} n := hEq.symm ▸ Set.mem_univ _
    obtain ⟨_, hFalse⟩ := Set.mem_iUnion.1 hMem
    have : true = false := congrArg ULift.down hFalse
    cases this
  -- Build `F = (jTrue)_* (cF(∅))` and `G = cF(*)` on `ULift (ULift Bool)`.
  let trueSet : Set (ULift.{u} Bool) := {ULift.up true}
  let jTrue : C(ULift.{u + 1} trueSet, ULift.{u + 1} (ULift.{u} Bool)) := uliftSubtypeIncl trueSet
  let emptySpace : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan PEmpty.{u + 1})
  let E₀ : (sheavesOfSpace (ULift.{u + 1} trueSet) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    (constantSheafFunctor (ULift.{u + 1} trueSet)).app (op ⦋0⦌) emptySpace
  let F : (sheavesOfSpace (ULift.{u + 1} (ULift.{u} Bool)) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    (sheafDirectImage jTrue spaces.{u}).app (op ⦋0⦌) E₀
  let G : (sheavesOfSpace (ULift.{u + 1} (ULift.{u} Bool)) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    (constantSheafFunctor (ULift.{u + 1} (ULift.{u} Bool))).app (op ⦋0⦌) (spaces.ofKan onePointSpace)
  have hGFinal : IsFinal (sheavesOfSpace (ULift.{u + 1} (ULift.{u} Bool)) spaces.{u}) G :=
    SliceClassification.isFinal_app_of_isLeftExact
      (isLeftExact_constantSheafFunctor _) isFinal_onePointSpace
  obtain ⟨e, he₀, he₁⟩ := hGFinal.exists_hom F
  let f : Edge F G := Edge.mk e he₀ he₁
  -- Step 1: `F` has empty global sections (since `Γ(F) = Γ(E₀) ≃ emptySpace` on the 1-point space `trueSet`).
  have hSubTrue : Subsingleton (ULift.{u + 1} trueSet) :=
    ⟨fun ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ ↦ by
      have ha' : a = ULift.up true := ha
      have hb' : b = ULift.up true := hb
      subst ha' hb'; rfl⟩
  have hNonemptyTrue : Nonempty (ULift.{u + 1} trueSet) := ⟨ULift.up ⟨ULift.up true, rfl⟩⟩
  have hΓTrueEq : SimplicialMap.IsCategoricalEquivalence
      (sheafGlobalSections (ULift.{u + 1} trueSet) spaces.{u}) :=
    isCategoricalEquivalence_sheafGlobalSections
  have hAdjTrue := constantSheafFunctor_isLeftAdjoint (ULift.{u + 1} trueSet)
  let adjTrue := hAdjTrue.nonempty_adjunction.some
  let : (mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} trueSet) spaces.{u})).IsEquivalence :=
    SimplicialMap.IsCategoricalEquivalence.isEquivalence_mapHomotopyCategory hΓTrueEq
  let R := mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} trueSet) spaces.{u})
  let eEquiv := R.asEquivalence
  let gToEmpty : HomotopyCategory.mk ((sheafGlobalSections (ULift.{u + 1} trueSet) spaces.{u}).app (op ⦋0⦌) E₀) ⟶
      HomotopyCategory.mk emptySpace :=
    R.map ((adjTrue.homEquiv (HomotopyCategory.mk emptySpace) (eEquiv.inverse.obj (HomotopyCategory.mk emptySpace))).symm
      (eEquiv.counitIso.inv.app (HomotopyCategory.mk emptySpace))) ≫
      eEquiv.counitIso.hom.app (HomotopyCategory.mk emptySpace)
  have hΓF_eq : (sheafGlobalSections (ULift.{u + 1} (ULift.{u} Bool)) spaces.{u}).app (op ⦋0⦌) F =
      (sheafGlobalSections (ULift.{u + 1} trueSet) spaces.{u}).app (op ⦋0⦌) E₀ :=
    congrArg (fun k : (sheavesOfSpace (ULift.{u + 1} trueSet) spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
      k.app (op ⦋0⦌) E₀) (sheafDirectImage_sheafGlobalSections jTrue spaces.{u})
  have hΓF_empty : IsEmpty ((spaces.vertexEquiv
      ((sheafGlobalSections (ULift.{u + 1} (ULift.{u} Bool)) spaces.{u}).app (op ⦋0⦌) F)).obj _⦋0⦌) := by
    rw [hΓF_eq]
    refine ⟨fun v ↦ ?_⟩
    obtain ⟨z, _⟩ := π₀.mk_surjective (spacesπ₀.map gToEmpty (π₀.mk v))
    exact z.elim
  -- Step 2: `sheafPullback (stageIncl boolFalseOnly n) F` is final (since `boolFalseOnly n` is open
  -- and disjoint from `trueSet`, so `sheafOpenRestriction F` evaluates to `E₀(⊥) = final` everywhere).
  have hFFinal (n : ℕ) :
      IsFinal (sheavesOfSpace (ULift.{u + 1} (boolFalseOnly.{u} n)) spaces.{u})
        ((sheafPullback (stageIncl boolFalseOnly.{u} n)).app (op ⦋0⦌) F) := by
    let jF := stageIncl boolFalseOnly.{u} n
    have hjF : IsOpenEmbedding jF :=
      Homeomorph.ulift.symm.isOpenEmbedding.comp
        ((isOpen_discrete _).isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding)
    have hOpenFinal : IsFinal (sheavesOfSpace (ULift.{u + 1} (boolFalseOnly.{u} n)) spaces.{u})
        ((sheafOpenRestriction hjF spaces.{u}).app (op ⦋0⦌) F) := by
      refine (isFinal_sheavesOfSpace_iff ⟨spaces.ofKan onePointSpace, isFinal_onePointSpace⟩ _).2 fun V ↦ ?_
      have hEv1 : (sheafEvaluation spaces.{u} V).app (op ⦋0⦌)
            ((sheafOpenRestriction hjF spaces.{u}).app (op ⦋0⦌) F) =
          (sheafEvaluation spaces.{u} (imageOpens hjF V)).app (op ⦋0⦌) F :=
        congrArg (fun k : (sheavesOfSpace (ULift.{u + 1} (ULift.{u} Bool)) spaces.{u} :
          SSet.{u + 1}) ⟶ _ ↦ k.app (op ⦋0⦌) F) (sheafOpenRestriction_sheafEvaluation hjF spaces.{u} V)
      have hPreBot : preimageOpens jTrue (imageOpens hjF V) = ⊥ := by
        ext ⟨⟨x, hxTrue⟩⟩
        constructor
        · rintro ⟨⟨⟨y, hyFalse⟩⟩, -, hEq⟩
          have hxy : y = x := congrArg ULift.down hEq
          have hx' : x = ULift.up true := hxTrue
          have hy' : y = ULift.up false := hyFalse
          have : false = true := congrArg ULift.down (hy'.symm.trans (hxy.trans hx'))
          cases this
        · intro h
          exact False.elim h
      have hEv2 : (sheafEvaluation spaces.{u} (imageOpens hjF V)).app (op ⦋0⦌) F =
          (sheafEvaluation spaces.{u} ⊥).app (op ⦋0⦌) E₀ := by
        rw [← hPreBot]
        exact congrArg (fun k : (sheavesOfSpace (ULift.{u + 1} trueSet) spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
          k.app (op ⦋0⦌) E₀) (sheafDirectImage_sheafEvaluation jTrue spaces.{u} (imageOpens hjF V))
      rw [hEv1, hEv2]
      have hBotFinal := (isSheaf_sheafDiagram E₀).isFinal_bot
      rwa [sheafEvaluation_app_vertex E₀ ⊥]
    have hOpenEq : AreHomotopic (sheafOpenRestriction hjF spaces.{u}) (sheafPullback jF) :=
      IsQuasicategoryLeftAdjoint.areHomotopic_leftAdjoint_of_universe
        (sheafOpenRestriction_isLeftAdjoint hjF spaces.{u}) (sheafPullback_isLeftAdjoint jF)
    obtain ⟨θ⟩ := hOpenEq.nonempty_mapHomotopyCategory_iso
    have htx : IsTruncatedObject (-2) ((sheafOpenRestriction hjF spaces.{u}).app (op ⦋0⦌) F) :=
      (isTruncatedObject_neg_two_iff_isFinal _).2 hOpenFinal
    obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom (θ.inv.app (HomotopyCategory.mk F))
    have hgIso : IsIso (homMk g) := by rw [hg]; infer_instance
    exact (isTruncatedObject_neg_two_iff_isFinal _).1
      ((isTruncatedObject_source_iff_isTruncatedMorphism htx g).2
        ((isTruncatedMorphism_neg_two_iff_isIso g).2 hgIso))
  -- Step 3: `f.map (sheafPullback (stageIncl boolFalseOnly n))` is an iso between final objects.
  have hfStageIso (n : ℕ) : IsIso (homMk (f.map (sheafPullback (stageIncl boolFalseOnly.{u} n)))) := by
    have hGN := SliceClassification.isFinal_app_of_isLeftExact
      (isLeftExact_sheafPullback (stageIncl boolFalseOnly.{u} n)) hGFinal
    exact (isTruncatedMorphism_neg_two_iff_isIso _).1
      ((isTruncatedObject_source_iff_isTruncatedMorphism
        ((isTruncatedObject_neg_two_iff_isFinal _).2 hGN) _).1
        ((isTruncatedObject_neg_two_iff_isFinal _).2 (hFFinal n)))
  -- Step 4: `f` is NOT an isomorphism (since `Γ F` is empty while `Γ G` is final/nonempty).
  have hNotIso : ¬ IsIso (homMk f) := by
    intro hIso
    have hΓIso : IsIso (homMk (f.map (sheafGlobalSections (ULift.{u + 1} (ULift.{u} Bool)) spaces.{u}))) := by
      have h := (mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} (ULift.{u} Bool)) spaces.{u})).map_isIso
        (homMk f)
      rwa [mapHomotopyCategory_map_homMk] at h
    have hΓGFinal : IsFinal spaces.{u}
        ((sheafGlobalSections (ULift.{u + 1} (ULift.{u} Bool)) spaces.{u}).app (op ⦋0⦌) G) :=
      SliceClassification.isFinal_app_of_isLeftExact
        (isLeftExact_sheafEvaluation admitsFiniteColimits_op_spaces ⊤) hGFinal
    obtain ⟨v⟩ := nonempty_vertex_of_isFinal_spaces hΓGFinal
    have hBij := (CategoryTheory.isIso_iff_bijective _).1
      (spacesπ₀.map_isIso (homMk (f.map (sheafGlobalSections (ULift.{u + 1} (ULift.{u} Bool)) spaces.{u}))))
    obtain ⟨w, _⟩ := hBij.2 (π₀.mk v)
    obtain ⟨z, _⟩ := π₀.mk_surjective w
    exact hΓF_empty.elim z
  exact ⟨F, G, f, hFFinal, hfStageIso, hΓF_empty, hNotIso⟩

end

end Examples.ClosedCoverEquivalenceDetection
