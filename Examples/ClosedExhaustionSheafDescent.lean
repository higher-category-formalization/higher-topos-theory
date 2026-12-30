module

import HigherToposTheory.Chapter7.ClosedExhaustionSheafDescent

/-!
# Moving non-interior-exhausted witness and negative control for weak closed-exhaustion descent

Concrete witnesses at a symbolic universe `u` for
`HigherToposTheory.Chapter7.ClosedExhaustionSheafDescent` (toward HTT Proposition `7.1.5.8` and
Remark `7.1.5.10`), following `@Yonoha`'s constructions on Hub `#3583`:
- [Hub `#3583#issuecomment-7953577208`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3583#issuecomment-7953577208)
  (countable weak bouquet `Option (ℕ × ℕ)`, non-interior-exhaustiveness, and paracompact
  Hausdorffness),
- [Hub `#3583#issuecomment-8027368841`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3583#issuecomment-8027368841)
  (all-finite-truncation weak closed-exhaustion descent),
- [Hub `#3583#issuecomment-8031669527`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3583#issuecomment-8031669527)
  (Postnikov-completion comparison, finite-covering-dimension hypercompleteness, and the
  one-point compactification `Option ℕ` negative countable-limit preservation control).

## Contents

1. **Positive non-interior-exhausted moving witness (`WeakBouquet.{u}`):**
   The weak bouquet of countably many convergent sequences `WeakBouquet.{u}` (carrier
   `ULift.{u, 0} (Option (ℕ × ℕ))`) with closed filtration
   `bouquetStage n = {base} ∪ {spike k m | k ≤ n}` satisfies:
   * `IsSequentialDirectLimit bouquetStage` and `∀ n, IsClosed (bouquetStage n)`,
   * `∀ n, bouquetStage n ⊂ bouquetStage (n + 1)` (strictly moving),
   * **`∀ n, ¬ (bouquetStage n ⊆ interior (bouquetStage (n + 1)))`** (strictly outside the
     open-interior exhaustion regime of `HigherToposTheory.Chapter7.ExhaustionSheafColimit`),
   * explicit continuous stage retractions `HasSequentialRetractions bouquetStage _`,
   * compact Hausdorff stages `CompactSpace (bouquetStage n)` and `T2Space (bouquetStage n)`,
   * zero covering dimension `HasCoveringDimLE WeakBouquet 0`.
   We instantiate:
   * `exists_closedExhaustionComparison_geometricMorphism`,
   * `exists_closedExhaustion_postnikovPretowers_equivalence`,
   * `isLimitDiagram_and_isColimitDiagram_closedExhaustion_of_hasCoveringDimLE`,
   * `exists_closedExhaustionComparison_of_sequential_retract_filtration` (HTT Remark `7.1.5.10`),
   * `isLimitDiagram_and_isColimitDiagram_of_sequential_retract_filtration_hasCoveringDimLE`
     (HTT Remark `7.1.5.10`).
2. **Negative limit-preservation control (`OnePointNat.{u}`):**
   On the one-point compactification `OnePointNat.{u}` (carrier `ULift.{u, 0} (Option ℕ)`), the
   descending open neighborhoods `onePointTailOpen n = {∞} ∪ {m | n ≤ m}` satisfy
   `interior (⋂ n, onePointTailOpen n) = ∅` while their pullbacks to the closed point `{∞}` are
   all `Set.univ`, illustrating why `Shv(X) → Shv(A₀)` does not preserve countable limits of
   subterminals.
-/

open CategoryTheory SSet Set TopologicalSpace Topology
open scoped Simplicial
open HigherToposTheory HigherToposTheory.OpenCoverSheafTower
open HigherToposTheory.ClosedExhaustionSheafDescent

universe u

namespace Examples.ClosedExhaustionSheafDescent

/-! ### Part 1: Countable weak bouquet `WeakBouquet.{u}` (positive witness, no interior cover) -/

/-- Countable weak bouquet of convergent sequences at universe `u`. -/
@[ext]
structure WeakBouquet : Type u where
  val : ULift.{u, 0} (Option (ℕ × ℕ))

/-- The wedge basepoint of `WeakBouquet.{u}`. -/
def WeakBouquet.base : WeakBouquet.{u} := ⟨ULift.up none⟩

/-- The `m`-th point on the `k`-th convergent sequence of `WeakBouquet.{u}`. -/
def WeakBouquet.spike (k m : ℕ) : WeakBouquet.{u} := ⟨ULift.up (some (k, m))⟩

private theorem WeakBouquet.base_ne_spike (k m : ℕ) :
    WeakBouquet.base.{u} ≠ WeakBouquet.spike.{u} k m := by
  intro h
  have := congrArg (fun x : WeakBouquet.{u} ↦ x.val.down) h
  cases this

private theorem WeakBouquet.spike_inj {k₁ m₁ k₂ m₂ : ℕ}
    (h : WeakBouquet.spike.{u} k₁ m₁ = WeakBouquet.spike.{u} k₂ m₂) :
    k₁ = k₂ ∧ m₁ = m₂ := by
  have h1 := congrArg (fun x : WeakBouquet.{u} ↦ x.val.down) h
  cases h1
  exact ⟨rfl, rfl⟩

/-- The sequential direct-limit topology on `WeakBouquet.{u}`: a subset `U` is open iff whenever
it contains `base`, it contains a tail of every sequence `m ↦ spike k m`. -/
instance instTopologicalSpaceWeakBouquet : TopologicalSpace WeakBouquet.{u} where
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

private theorem isOpen_singleton_spike (k m : ℕ) :
    IsOpen ({WeakBouquet.spike.{u} k m} : Set WeakBouquet.{u}) :=
  isOpen_weakBouquet_iff.2 fun h ↦ False.elim (WeakBouquet.base_ne_spike k m h)

private theorem isOpen_compl_singleton_spike (k₀ m₀ : ℕ) :
    IsOpen (({WeakBouquet.spike.{u} k₀ m₀} : Set WeakBouquet.{u})ᶜ) := by
  rw [isOpen_weakBouquet_iff]
  intro _ k
  by_cases hk : k = k₀
  · subst hk
    refine ⟨m₀ + 1, fun m hm hEq ↦ ?_⟩
    have hmEq := (WeakBouquet.spike_inj hEq).2
    omega
  · exact ⟨0, fun m _ hEq ↦ hk (WeakBouquet.spike_inj hEq).1⟩

instance instT2SpaceWeakBouquet : T2Space WeakBouquet.{u} where
  t2 := by
    intro x y hxy
    rcases x with ⟨⟨_ | ⟨kx, mx⟩⟩⟩ <;> rcases y with ⟨⟨_ | ⟨ky, my⟩⟩⟩
    · exact False.elim (hxy rfl)
    · exact ⟨({WeakBouquet.spike ky my} : Set WeakBouquet.{u})ᶜ,
        {WeakBouquet.spike ky my},
        isOpen_compl_singleton_spike ky my,
        isOpen_singleton_spike ky my,
        fun h ↦ WeakBouquet.base_ne_spike ky my h,
        rfl,
        disjoint_compl_left⟩
    · exact ⟨{WeakBouquet.spike kx mx},
        ({WeakBouquet.spike kx mx} : Set WeakBouquet.{u})ᶜ,
        isOpen_singleton_spike kx mx,
        isOpen_compl_singleton_spike kx mx,
        rfl,
        fun h ↦ WeakBouquet.base_ne_spike kx mx h,
        disjoint_compl_right⟩
    · exact ⟨{WeakBouquet.spike kx mx},
        {WeakBouquet.spike ky my},
        isOpen_singleton_spike kx mx,
        isOpen_singleton_spike ky my,
        rfl,
        rfl,
        Set.disjoint_singleton.2 hxy⟩

/-- The `n`-th closed stage `A n = {base} ∪ {spike k m | k ≤ n}` of `WeakBouquet.{u}`. -/
def bouquetStage (n : ℕ) : Set WeakBouquet.{u} :=
  {x | match x.val.down with
    | none => True
    | some (k, _) => k ≤ n}

private theorem base_mem_bouquetStage (n : ℕ) :
    WeakBouquet.base.{u} ∈ bouquetStage.{u} n := trivial

private theorem spike_mem_bouquetStage_iff (n k m : ℕ) :
    WeakBouquet.spike.{u} k m ∈ bouquetStage.{u} n ↔ k ≤ n := Iff.rfl

theorem monotone_bouquetStage : Monotone bouquetStage.{u} := by
  intro m n hmn x hx
  rcases x with ⟨⟨_ | ⟨k, j⟩⟩⟩
  · trivial
  · exact le_trans hx hmn

theorem strictlyMoving_bouquetStage (n : ℕ) :
    bouquetStage.{u} n ⊂ bouquetStage.{u} (n + 1) := by
  refine Set.ssubset_iff_subset_ne.2 ⟨monotone_bouquetStage (Nat.le_succ n), fun h ↦ ?_⟩
  have hMem : WeakBouquet.spike.{u} (n + 1) 0 ∈ bouquetStage.{u} (n + 1) :=
    (spike_mem_bouquetStage_iff _ _ _).2 le_rfl
  rw [← h] at hMem
  exact Nat.not_succ_le_self n ((spike_mem_bouquetStage_iff _ _ _).1 hMem)

theorem isClosed_bouquetStage (n : ℕ) : IsClosed (bouquetStage.{u} n) := by
  rw [← isOpen_compl_iff, isOpen_weakBouquet_iff]
  intro hBase
  exact False.elim (hBase (base_mem_bouquetStage.{u} n))

/-- Every stage `bouquetStage n` fails to contain `base` in its interior, so the filtration
strictly violates the open-interior exhaustion condition `A n ⊆ interior (A (n + 1))`. -/
theorem not_mem_interior_bouquetStage (n : ℕ) :
    WeakBouquet.base.{u} ∉ interior (bouquetStage.{u} n) := by
  intro hMem
  obtain ⟨N, hN⟩ := (isOpen_weakBouquet_iff.1 isOpen_interior) hMem (n + 1)
  have hIn : WeakBouquet.spike.{u} (n + 1) N ∈ bouquetStage.{u} n :=
    interior_subset (hN N le_rfl)
  exact Nat.not_succ_le_self n ((spike_mem_bouquetStage_iff.{u} _ _ _).1 hIn)

theorem not_subset_interior_succ_bouquetStage (n : ℕ) :
    ¬ (bouquetStage.{u} n ⊆ interior (bouquetStage.{u} (n + 1))) :=
  fun hSub ↦ not_mem_interior_bouquetStage (n + 1) (hSub (base_mem_bouquetStage.{u} n))

theorem isSequentialDirectLimit_bouquetStage :
    IsSequentialDirectLimit bouquetStage.{u} where
  mono := monotone_bouquetStage
  iUnion_eq := by
    ext ⟨⟨x⟩⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    cases x with
    | none => exact ⟨0, base_mem_bouquetStage.{u} 0⟩
    | some km => exact ⟨km.1, (spike_mem_bouquetStage_iff.{u} km.1 km.1 km.2).2 le_rfl⟩
  isOpen_iff U := by
    refine ⟨fun hU n ↦ hU.preimage continuous_subtype_val, fun hOpen ↦ ?_⟩
    rw [isOpen_weakBouquet_iff]
    intro hBase k
    obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.1 (hOpen k)
    have hBaseV : WeakBouquet.base.{u} ∈ V := by
      have h1 : (⟨WeakBouquet.base.{u}, base_mem_bouquetStage.{u} k⟩ : bouquetStage.{u} k) ∈
          (Subtype.val : bouquetStage.{u} k → WeakBouquet.{u}) ⁻¹' U := hBase
      rw [← hVeq] at h1
      exact h1
    obtain ⟨N, hN⟩ := (isOpen_weakBouquet_iff.1 hVopen) hBaseV k
    refine ⟨N, fun m hm ↦ ?_⟩
    have hInV : (⟨WeakBouquet.spike.{u} k m, (spike_mem_bouquetStage_iff.{u} k k m).2 le_rfl⟩ :
        bouquetStage.{u} k) ∈
        (Subtype.val : bouquetStage.{u} k → WeakBouquet.{u}) ⁻¹' V := hN m hm
    rw [hVeq] at hInV
    exact hInV

/-- Each closed stage `bouquetStage.{u} n` is compact (a finite bouquet of `n + 1` convergent
sequences). -/
instance instCompactSpaceBouquetStage (n : ℕ) : CompactSpace (bouquetStage.{u} n) := by
  refine ⟨isCompact_iff_finite_subcover.2 fun {ι} U hUopen hUcov ↦ ?_⟩
  have hBaseCov : (⟨WeakBouquet.base.{u}, base_mem_bouquetStage.{u} n⟩ : bouquetStage.{u} n) ∈
      ⋃ i, U i :=
    hUcov (Set.mem_univ _)
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.1 hBaseCov
  obtain ⟨V₀, hV₀open, hV₀eq⟩ := isOpen_induced_iff.1 (hUopen i₀)
  have hBaseV₀ : WeakBouquet.base.{u} ∈ V₀ := by
    have : (⟨WeakBouquet.base.{u}, base_mem_bouquetStage.{u} n⟩ : bouquetStage.{u} n) ∈
        (Subtype.val : bouquetStage.{u} n → WeakBouquet.{u}) ⁻¹' V₀ := by
      rw [hV₀eq]; exact hi₀
    exact this
  choose N hN using fun k : Fin (n + 1) ↦ (isOpen_weakBouquet_iff.1 hV₀open) hBaseV₀ k.1
  let bad : Set (bouquetStage.{u} n) :=
    ⋃ k : Fin (n + 1), ⋃ m : Fin (N k),
      ({⟨WeakBouquet.spike.{u} k.1 m.1,
        (spike_mem_bouquetStage_iff.{u} n k.1 m.1).2 (Nat.lt_succ_iff.1 k.2)⟩} :
        Set (bouquetStage.{u} n))
  have hBadFin : bad.Finite :=
    Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦ Set.finite_singleton _
  have hSub : (Set.univ \ U i₀) ⊆ bad := by
    intro ⟨⟨⟨x⟩⟩, hx⟩ hNot
    cases x with
    | none => exact False.elim (hNot.2 hi₀)
    | some km =>
      rcases km with ⟨k, m⟩
      have hk : k < n + 1 := Nat.lt_succ_iff.2 ((spike_mem_bouquetStage_iff.{u} n k m).1 hx)
      by_cases hm : N ⟨k, hk⟩ ≤ m
      · have hInV₀ : WeakBouquet.spike.{u} k m ∈ V₀ := hN ⟨k, hk⟩ m hm
        have hInU : (⟨WeakBouquet.spike.{u} k m, hx⟩ : bouquetStage.{u} n) ∈ U i₀ := by
          rw [← hV₀eq]; exact hInV₀
        exact False.elim (hNot.2 hInU)
      · have hm' : m < N ⟨k, hk⟩ := Nat.lt_of_not_ge hm
        exact Set.mem_iUnion.2 ⟨⟨k, hk⟩, Set.mem_iUnion.2 ⟨⟨m, hm'⟩, rfl⟩⟩
  have hCovBad : ∀ x : bad, ∃ i : ι, (x : bouquetStage.{u} n) ∈ U i :=
    fun x ↦ Set.mem_iUnion.1 (hUcov (Set.mem_univ _))
  choose f hf using hCovBad
  classical
  let s : Finset ι :=
    insert i₀ (hBadFin.toFinset.attach.image fun x ↦ f ⟨x.1, hBadFin.mem_toFinset.1 x.2⟩)
  refine ⟨s, fun x _ ↦ ?_⟩
  by_cases hx : x ∈ U i₀
  · exact Set.mem_iUnion₂.2 ⟨i₀, Finset.mem_insert_self _ _, hx⟩
  · have hxBad : x ∈ bad := hSub ⟨trivial, hx⟩
    have hxFin : x ∈ hBadFin.toFinset := hBadFin.mem_toFinset.2 hxBad
    refine Set.mem_iUnion₂.2 ⟨f ⟨x, hxBad⟩, Finset.mem_insert_of_mem ?_, hf ⟨x, hxBad⟩⟩
    exact Finset.mem_image.2 ⟨⟨x, hxFin⟩, Finset.mem_attach _ _, rfl⟩

/-- Explicit continuous stage retraction collapsing the `(n + 1)`-th spike to `base`. -/
private def bouquetRetractFun (n : ℕ)
    (x : (Set.univ : Set (bouquetStage.{u} (n + 1)))) : bouquetStage.{u} n :=
  match x.1.1.val.down with
  | none => ⟨WeakBouquet.base.{u}, base_mem_bouquetStage.{u} n⟩
  | some (k, m) =>
    if hk : k ≤ n then ⟨WeakBouquet.spike.{u} k m, (spike_mem_bouquetStage_iff.{u} n k m).2 hk⟩
    else ⟨WeakBouquet.base.{u}, base_mem_bouquetStage.{u} n⟩

private theorem continuous_bouquetRetractFun (n : ℕ) :
    Continuous (bouquetRetractFun.{u} n) := by
  rw [continuous_def]
  intro U hU
  obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.1 hU
  let U1 : Set (bouquetStage.{u} (n + 1)) := Set.univ
  by_cases hBase : WeakBouquet.base.{u} ∈ V
  · let W : Set WeakBouquet.{u} :=
      V ∪ {x | ∃ m : ℕ, x = WeakBouquet.spike (n + 1) m}
    have hWopen : IsOpen W := isOpen_weakBouquet_iff.2 fun _ k ↦ by
      obtain ⟨N, hN⟩ := (isOpen_weakBouquet_iff.1 hVopen) hBase k
      exact ⟨N, fun m hm ↦ Or.inl (hN m hm)⟩
    have hPre :
        bouquetRetractFun.{u} n ⁻¹' U =
        (Subtype.val : U1 → bouquetStage.{u} (n + 1)) ⁻¹'
          ((Subtype.val : bouquetStage.{u} (n + 1) → WeakBouquet.{u}) ⁻¹' W) := by
      ext ⟨⟨⟨⟨x⟩⟩, hx⟩, _⟩
      cases x with
      | none =>
        simp only [Set.mem_preimage, bouquetRetractFun, ← hVeq, W, Set.mem_union]
        exact ⟨fun h ↦ Or.inl h, fun _ ↦ hBase⟩
      | some km =>
        rcases km with ⟨k, m⟩
        by_cases hk : k ≤ n
        · simp only [Set.mem_preimage, bouquetRetractFun, hk, ↓reduceDIte, ← hVeq, W, Set.mem_union]
          refine ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun ⟨m', hm'⟩ ↦ ?_⟩
          have hk' := (WeakBouquet.spike_inj hm').1
          omega
        · have hkEq : k = n + 1 := by
            have hle : k ≤ n + 1 := (spike_mem_bouquetStage_iff.{u} (n + 1) k m).1 hx
            omega
          subst hkEq
          simp only [Set.mem_preimage, bouquetRetractFun, hk, ↓reduceDIte, ← hVeq, W, Set.mem_union]
          exact ⟨fun _ ↦ Or.inr ⟨m, rfl⟩, fun _ ↦ hBase⟩
    rw [hPre]
    exact (hWopen.preimage continuous_subtype_val).preimage continuous_subtype_val
  · let W : Set WeakBouquet.{u} := V ∩ bouquetStage.{u} n
    have hWopen : IsOpen W := isOpen_weakBouquet_iff.2 fun h ↦ False.elim (hBase h.1)
    have hPre :
        bouquetRetractFun.{u} n ⁻¹' U =
        (Subtype.val : U1 → bouquetStage.{u} (n + 1)) ⁻¹'
          ((Subtype.val : bouquetStage.{u} (n + 1) → WeakBouquet.{u}) ⁻¹' W) := by
      ext ⟨⟨⟨⟨x⟩⟩, hx⟩, _⟩
      cases x with
      | none =>
        simp only [Set.mem_preimage, bouquetRetractFun, ← hVeq, W, Set.mem_inter_iff]
        exact ⟨fun h ↦ False.elim (hBase h), fun h ↦ False.elim (hBase h.1)⟩
      | some km =>
        rcases km with ⟨k, m⟩
        by_cases hk : k ≤ n
        · simp only [Set.mem_preimage, bouquetRetractFun, hk, ↓reduceDIte, ← hVeq, W,
            Set.mem_inter_iff]
          exact ⟨fun h ↦ ⟨h, (spike_mem_bouquetStage_iff.{u} n k m).2 hk⟩, fun h ↦ h.1⟩
        · simp only [Set.mem_preimage, bouquetRetractFun, hk, ↓reduceDIte, ← hVeq, W,
            Set.mem_inter_iff]
          exact ⟨fun h ↦ False.elim (hBase h),
            fun h ↦ False.elim (hk ((spike_mem_bouquetStage_iff.{u} n k m).1 h.2))⟩
    rw [hPre]
    exact (hWopen.preimage continuous_subtype_val).preimage continuous_subtype_val

/-- Explicit continuous stage retractions `bouquetStage (n + 1) → bouquetStage n` (witnessing
`HasSequentialRetractions` for HTT Remark `7.1.5.10`). -/
noncomputable def bouquetSequentialRetractions :
    HasSequentialRetractions bouquetStage.{u} monotone_bouquetStage where
  nbhd _ := Set.univ
  isOpen_nbhd _ := isOpen_univ
  subset_nbhd _ _ := trivial
  retract n := ⟨bouquetRetractFun.{u} n, continuous_bouquetRetractFun.{u} n⟩
  retract_self n x := by
    rcases x with ⟨⟨⟨_ | ⟨k, m⟩⟩⟩, hx⟩
    · rfl
    · have hk : k ≤ n := (spike_mem_bouquetStage_iff.{u} n k m).1 hx
      simp [bouquetRetractFun, hk, WeakBouquet.spike]

/-- `WeakBouquet.{u}` is paracompact Hausdorff by HTT Remark `7.1.5.10`. -/
theorem paracompactSpace_and_t2Space_weakBouquet :
    ParacompactSpace WeakBouquet.{u} ∧ T2Space WeakBouquet.{u} :=
  paracompactSpace_and_t2Space_of_sequential_retract_filtration
    isSequentialDirectLimit_bouquetStage isClosed_bouquetStage
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) bouquetSequentialRetractions

/-- `WeakBouquet.{u}` has covering dimension `≤ 0` (every open covering admits a pairwise disjoint
open refinement around `base` and isolated singletons `{spike k m}`). -/
theorem hasCoveringDimLE_zero_weakBouquet : HasCoveringDimLE WeakBouquet.{u} 0 := by
  classical
  intro α U hUopen hUcov
  have hBaseCov : WeakBouquet.base.{u} ∈ ⋃ a, U a := by
    rw [hUcov]; trivial
  obtain ⟨a₀, ha₀⟩ := Set.mem_iUnion.1 hBaseCov
  have hSomeCov : ∀ p : ℕ × ℕ, ∃ a : α, WeakBouquet.spike.{u} p.1 p.2 ∈ U a :=
    fun p ↦ Set.mem_iUnion.1 (by rw [hUcov]; trivial)
  choose aOf haOf using hSomeCov
  let V : α → Set WeakBouquet.{u} := fun a ↦
    (if a = a₀ then U a₀ else ∅) ∪
      {x | ∃ p : ℕ × ℕ, WeakBouquet.spike.{u} p.1 p.2 ∉ U a₀ ∧
        a = aOf p ∧ x = WeakBouquet.spike p.1 p.2}
  refine ⟨V, fun a ↦ ?_, ?_, fun a x hx ↦ ?_, fun f hf ↦ ?_⟩
  · refine IsOpen.union (by split_ifs; exact hUopen a₀; exact isOpen_empty) ?_
    rw [isOpen_weakBouquet_iff]
    rintro ⟨p, _, _, hEq⟩
    exact False.elim (WeakBouquet.base_ne_spike p.1 p.2 hEq)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx0 : x ∈ U a₀
    · exact ⟨a₀, Or.inl (by simp [hx0])⟩
    · rcases x with ⟨⟨_ | ⟨k, m⟩⟩⟩
      · exact False.elim (hx0 ha₀)
      · exact ⟨aOf (k, m), Or.inr ⟨(k, m), hx0, rfl, rfl⟩⟩
  · rcases hx with hL | ⟨p, _, rfl, rfl⟩
    · by_cases ha : a = a₀
      · subst ha; simpa using hL
      · simp [ha] at hL
    · exact haOf p
  · ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hx0 := hx 0
    have hx1 := hx 1
    have hEq : f 0 = f 1 := by
      by_cases hMem : x ∈ U a₀
      · have hA (i : Fin 2) : f i = a₀ := by
          rcases hx i with hL | ⟨p, hpNot, _, rfl⟩
          · by_contra hne; simp [hne] at hL
          · exact False.elim (hpNot hMem)
        exact (hA 0).trans (hA 1).symm
      · rcases x with ⟨⟨_ | ⟨k, m⟩⟩⟩
        · exact False.elim (hMem ha₀)
        · have hA (i : Fin 2) : f i = aOf (k, m) := by
            rcases hx i with hL | ⟨q, _, hfa, hEqSp⟩
            · by_cases hfi : f i = a₀
              · rw [hfi] at hL; simp [hMem] at hL
              · simp [hfi] at hL
            · obtain ⟨hk, hm⟩ := WeakBouquet.spike_inj hEqSp
              have hq : q = (k, m) := Prod.ext hk.symm hm.symm
              rw [hfa, hq]
          exact (hA 0).trans (hA 1).symm
    exact Fin.zero_ne_one (hf hEq)

/-- **HTT Proposition `7.1.5.8` (unconditional all-finite-truncation descent) on `WeakBouquet.{u}`:**
counit equivalence, `∞`-connective unit, and `k`-truncated equivalences for every `k : ℤ` on a
weak closed exhaustion with **no** open-interior cover. -/
example :
    let E := strictClosedExhaustionTower bouquetStage.{u} isSequentialDirectLimit_bouquetStage.mono
    letI : (Limits.limit E).Quasicategory :=
      quasicategory_limit_strictClosedExhaustionTower bouquetStage.{u}
        isSequentialDirectLimit_bouquetStage.mono
    ∃ (φ : GeometricMorphism.{u, u + 1} (Limits.limit E)
        (sheavesOfSpace (ULift.{u + 1} WeakBouquet.{u}) spaces.{u} : SSet.{u + 1})),
      (∀ m : ℕ, AreHomotopic
        (φ.inverseImage ≫ Limits.limit.π E (towerStage m))
        (sheafPullback (stageIncl bouquetStage.{u} m) ≫
          strictClosedExhaustionStageEquiv bouquetStage.{u}
            isSequentialDirectLimit_bouquetStage.mono m)) ∧
      (∀ (adj : mapHomotopyCategory φ.inverseImage ⊣ mapHomotopyCategory φ.pushforward)
        (x : (Limits.limit E) _⦋0⦌), IsIso (adj.counit.app (HomotopyCategory.mk x))) ∧
      (∀ k : ℤ,
        SSet.categoricalEquivalences
          (truncatedObjectsMap φ.inverseImage k (φ.isTruncatedObject_inverseImage k)) ∧
        SSet.categoricalEquivalences
          (truncatedObjectsMap φ.pushforward k (φ.isTruncatedObject_pushforward k))) := by
  let : ParacompactSpace WeakBouquet.{u} := paracompactSpace_and_t2Space_weakBouquet.1
  obtain ⟨φ, hComp, hCounit, _, hTrunc, _, _, _⟩ :=
    exists_closedExhaustionComparison_geometricMorphism
      isSequentialDirectLimit_bouquetStage isClosed_bouquetStage
  exact ⟨φ, hComp, hCounit, hTrunc⟩

/-- **Unconditional Postnikov-completion comparison** `Post(Shv(ULift WeakBouquet)) ≃ Post(limit E)`
on `WeakBouquet.{u}`. -/
example :
    let E := strictClosedExhaustionTower bouquetStage.{u} isSequentialDirectLimit_bouquetStage.mono
    letI : (Limits.limit E).Quasicategory :=
      quasicategory_limit_strictClosedExhaustionTower bouquetStage.{u}
        isSequentialDirectLimit_bouquetStage.mono
    ∃ (_φ : GeometricMorphism.{u, u + 1} (Limits.limit E)
        (sheavesOfSpace (ULift.{u + 1} WeakBouquet.{u}) spaces.{u} : SSet.{u + 1}))
      (postL : (PostnikovTowers.postnikovPretowers
          (sheavesOfSpace (ULift.{u + 1} WeakBouquet.{u}) spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) ⟶
        (PostnikovTowers.postnikovPretowers (Limits.limit E) : SSet.{u + 1}))
      (postR : (PostnikovTowers.postnikovPretowers (Limits.limit E) : SSet.{u + 1}) ⟶
        (PostnikovTowers.postnikovPretowers
          (sheavesOfSpace (ULift.{u + 1} WeakBouquet.{u}) spaces.{u} : SSet.{u + 1}) : SSet.{u + 1})),
      SSet.categoricalEquivalences postL ∧ SSet.categoricalEquivalences postR := by
  let : ParacompactSpace WeakBouquet.{u} := paracompactSpace_and_t2Space_weakBouquet.1
  obtain ⟨φ, postL, postR, _, _, hL, hR⟩ :=
    exists_closedExhaustion_postnikovPretowers_equivalence
      isSequentialDirectLimit_bouquetStage isClosed_bouquetStage
  exact ⟨φ, postL, postR, hL, hR⟩

/-- **Full `LTop`, `largeCatInfinity`, and `rTop` weak closed-exhaustion descent** on
`WeakBouquet.{u}` (via finite covering dimension `0`, with **no** open-interior cover!). -/
example :
    IsLimitDiagram
        (strictClosedExhaustionLTopCone bouquetStage.{u}
          isSequentialDirectLimit_bouquetStage.mono) ∧
      IsLimitDiagram
        (strictClosedExhaustionLTopCone bouquetStage.{u}
          isSequentialDirectLimit_bouquetStage.mono ≫ LTop.{u}.ι) ∧
      IsColimitDiagram
        (strictClosedExhaustionRTopCocone bouquetStage.{u}
          isSequentialDirectLimit_bouquetStage.mono) := by
  let : ParacompactSpace WeakBouquet.{u} := paracompactSpace_and_t2Space_weakBouquet.1
  exact isLimitDiagram_and_isColimitDiagram_closedExhaustion_of_hasCoveringDimLE
    isSequentialDirectLimit_bouquetStage isClosed_bouquetStage hasCoveringDimLE_zero_weakBouquet

/-- **HTT Remark `7.1.5.10` (unconditional all-finite-truncation descent from sequential retract
filtration)** instantiated directly on `WeakBouquet.{u}` without pre-assuming paracompactness. -/
example :
    let E := strictClosedExhaustionTower bouquetStage.{u} isSequentialDirectLimit_bouquetStage.mono
    letI : (Limits.limit E).Quasicategory :=
      quasicategory_limit_strictClosedExhaustionTower bouquetStage.{u}
        isSequentialDirectLimit_bouquetStage.mono
    ParacompactSpace WeakBouquet.{u} ∧ T2Space WeakBouquet.{u} ∧
    ∃ (φ : GeometricMorphism.{u, u + 1} (Limits.limit E)
        (sheavesOfSpace (ULift.{u + 1} WeakBouquet.{u}) spaces.{u} : SSet.{u + 1})),
      (∀ m : ℕ, AreHomotopic
        (φ.inverseImage ≫ Limits.limit.π E (towerStage m))
        (sheafPullback (stageIncl bouquetStage.{u} m) ≫
          strictClosedExhaustionStageEquiv bouquetStage.{u}
            isSequentialDirectLimit_bouquetStage.mono m)) ∧
      (∀ k : ℤ,
        SSet.categoricalEquivalences
          (truncatedObjectsMap φ.inverseImage k (φ.isTruncatedObject_inverseImage k)) ∧
        SSet.categoricalEquivalences
          (truncatedObjectsMap φ.pushforward k (φ.isTruncatedObject_pushforward k))) :=
  exists_closedExhaustionComparison_of_sequential_retract_filtration
    isSequentialDirectLimit_bouquetStage isClosed_bouquetStage
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) bouquetSequentialRetractions

/-- **HTT Remark `7.1.5.10` (full `LTop`/`Cat̂∞`/`rTop` descent from sequential retract filtration)**
instantiated directly on `WeakBouquet.{u}` without pre-assuming paracompactness of `WeakBouquet`. -/
example :
    IsLimitDiagram
        (strictClosedExhaustionLTopCone bouquetStage.{u}
          isSequentialDirectLimit_bouquetStage.mono) ∧
      IsLimitDiagram
        (strictClosedExhaustionLTopCone bouquetStage.{u}
          isSequentialDirectLimit_bouquetStage.mono ≫ LTop.{u}.ι) ∧
      IsColimitDiagram
        (strictClosedExhaustionRTopCocone bouquetStage.{u}
          isSequentialDirectLimit_bouquetStage.mono) :=
  isLimitDiagram_and_isColimitDiagram_of_sequential_retract_filtration_hasCoveringDimLE
    isSequentialDirectLimit_bouquetStage isClosed_bouquetStage
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    bouquetSequentialRetractions hasCoveringDimLE_zero_weakBouquet

/-! ### Part 2: Negative countable-limit preservation control (`OnePointNat.{u}`) -/

/-- One-point compactification of `ℕ` at universe `u` (from `@Yonoha`,
`#3583#issuecomment-8031669527`). -/
@[ext]
structure OnePointNat : Type u where
  val : ULift.{u, 0} (Option ℕ)

/-- Point at infinity `∞` of `OnePointNat.{u}`. -/
def OnePointNat.infty : OnePointNat.{u} := ⟨ULift.up none⟩

/-- Finite point `m ∈ ℕ` of `OnePointNat.{u}`. -/
def OnePointNat.fin (m : ℕ) : OnePointNat.{u} := ⟨ULift.up (some m)⟩

private theorem OnePointNat.infty_ne_fin (m : ℕ) :
    OnePointNat.infty.{u} ≠ OnePointNat.fin.{u} m := by
  intro h
  have := congrArg (fun x : OnePointNat.{u} ↦ x.val.down) h
  cases this

instance instTopologicalSpaceOnePointNat : TopologicalSpace OnePointNat.{u} where
  IsOpen U := OnePointNat.infty ∈ U → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → OnePointNat.fin m ∈ U
  isOpen_univ := fun _ ↦ ⟨0, fun _ _ ↦ trivial⟩
  isOpen_inter s t hs ht := fun h ↦ by
    obtain ⟨Ns, hNs⟩ := hs h.1
    obtain ⟨Nt, hNt⟩ := ht h.2
    exact ⟨max Ns Nt, fun m hm ↦
      ⟨hNs m (le_trans (le_max_left _ _) hm), hNt m (le_trans (le_max_right _ _) hm)⟩⟩
  isOpen_sUnion S hS := fun ⟨U, hUS, hInftyU⟩ ↦ by
    obtain ⟨N, hN⟩ := hS U hUS hInftyU
    exact ⟨N, fun m hm ↦ ⟨U, hUS, hN m hm⟩⟩

private theorem isOpen_onePointNat_iff {U : Set OnePointNat.{u}} :
    IsOpen U ↔ (OnePointNat.infty ∈ U → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → OnePointNat.fin m ∈ U) :=
  Iff.rfl

/-- Closed basepoint `{∞}` in `OnePointNat.{u}`. -/
def onePointClosed : Set OnePointNat.{u} := {OnePointNat.infty}

/-- Descending open neighborhoods `U n = {∞} ∪ {m | n ≤ m}` of `{∞}`. -/
def onePointTailOpen (n : ℕ) : Set OnePointNat.{u} :=
  {x | match x.val.down with
    | none => True
    | some m => n ≤ m}

theorem isClosed_onePointClosed : IsClosed onePointClosed.{u} := by
  rw [← isOpen_compl_iff, isOpen_onePointNat_iff]
  intro h
  exact False.elim (h rfl)

theorem isOpen_onePointTailOpen (n : ℕ) : IsOpen (onePointTailOpen.{u} n) :=
  isOpen_onePointNat_iff.2 fun _ ↦ ⟨n, fun _ hm ↦ hm⟩

/-- **Negative control (`#3583#issuecomment-8031669527`):** The descending open sets `U n` have
intersection `{∞}` with **empty interior** in `OnePointNat.{u}` (so their countable limit as
subterminals in `Shv(OnePointNat)` is `∅`), yet their pullbacks to the closed subspace `{∞}` are
all `Set.univ` (so their countable limit in `Shv({∞})` is `Set.univ ≠ ∅`). Thus closed-subspace
pullback `Shv(X) → Shv(A₀)` does not preserve countable limits of subterminals. -/
theorem onePointTailOpen_negative_countable_limit_control :
    (⋂ n : ℕ, onePointTailOpen.{u} n) = onePointClosed.{u} ∧
    interior (⋂ n : ℕ, onePointTailOpen.{u} n) = ∅ ∧
    (∀ n : ℕ, (Subtype.val : onePointClosed.{u} → OnePointNat.{u}) ⁻¹'
      onePointTailOpen.{u} n = Set.univ) ∧
    (⋂ n : ℕ, (Subtype.val : onePointClosed.{u} → OnePointNat.{u}) ⁻¹'
      onePointTailOpen.{u} n).Nonempty := by
  have hInter : (⋂ n : ℕ, onePointTailOpen.{u} n) = onePointClosed.{u} := by
    ext ⟨⟨x⟩⟩
    cases x with
    | none =>
      refine ⟨fun _ ↦ rfl, fun _ ↦ Set.mem_iInter.2 fun _ ↦ trivial⟩
    | some m =>
      refine ⟨fun h ↦ ?_, fun h ↦ False.elim (OnePointNat.infty_ne_fin m h.symm)⟩
      have hbad : m + 1 ≤ m := Set.mem_iInter.1 h (m + 1)
      omega
  refine ⟨hInter, ?_, fun n ↦ ?_, ?_⟩
  · rw [hInter]
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hxEq : x = OnePointNat.infty := interior_subset hx
    subst hxEq
    obtain ⟨N, hN⟩ := (isOpen_onePointNat_iff.1 isOpen_interior) hx
    have hBad : OnePointNat.fin.{u} N = OnePointNat.infty :=
      interior_subset (hN N le_rfl)
    exact OnePointNat.infty_ne_fin N hBad.symm
  · ext ⟨x, hx⟩
    have hxEq : x = OnePointNat.infty := hx
    simp only [Set.mem_preimage, Set.mem_univ, iff_true, hxEq]
    trivial
  · refine ⟨⟨OnePointNat.infty, rfl⟩, Set.mem_iInter.2 fun _ ↦ trivial⟩

end Examples.ClosedExhaustionSheafDescent
