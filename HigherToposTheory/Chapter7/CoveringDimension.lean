module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.UrysohnsLemma

/-!
# Covering Dimension and Refinement Lemmas (HTT §7.2.3)

Formalization of **HTT §7.2.3** (`7.2.3.1`, `7.2.3.2`, `7.2.3.5`; April 9, 2017,
[PDF pp. 755–756](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=755),
printed pp. 737–738):

- **Definition `7.2.3.1` (Covering dimension)**:
  - `HasCoveringDimLE X n`: every open covering `{U α}` of `X` has a same-index open refinement
    `{V α}` (`V a ⊆ U a`) such that every `(n + 2)`-fold intersection of distinct members
    `V (f 0) ∩ ... ∩ V (f (n+1))` is empty (`HasCoverOrderLE V n`, order `≤ n + 1`).
  - `hasCoveringDimLE_iff_exists_refinement`: equivalence with arbitrary index-set refinements
    `(β, V, π)`.
  - `HasCoveringDimLE.exists_refinement` and `HasCoveringDimLE.sameIndex_univ_poly`: invariance
    under arbitrary index universes `α : Type v`.
  - `HasFiniteCoveringDimLE X n`: the corresponding predicate for finite open coverings, together
    with `hasFiniteCoveringDimLE_iff_fintype` and closed-subspace heredity
    `HasFiniteCoveringDimLE.of_isClosed`.
  - `coveringDim X : WithBot ℕ∞`: the covering dimension (`⊥` iff `IsEmpty X`, `≤ ↑n` iff
    `HasCoveringDimLE X n`), with monotonicity, homeomorphism invariance, and base evaluations
    (`Empty`, `Subsingleton`, discrete spaces, and compact totally disconnected Hausdorff spaces).
- **Remark `7.2.3.2` (Finite covers and Stone–Čech compactification)**:
  - `hasCoveringDimLE_iff_hasFiniteCoveringDimLE` (Dowker's theorem): for every paracompact normal
    (in particular paracompact Hausdorff) space `X`, `HasCoveringDimLE X n ↔ HasFiniteCoveringDimLE X n`.
  - `hasFiniteCoveringDimLE_iff_stoneCech` and `hasFiniteCoveringDimLE_iff_coveringDim_stoneCech`:
    for every normal space `X`, `HasFiniteCoveringDimLE X n ↔ HasFiniteCoveringDimLE (StoneCech X) n
    ↔ HasCoveringDimLE (StoneCech X) n`.
- **Lemma `7.2.3.5` (Refinement subordinated to covers of `(k + 1)`-fold intersections)**:
  - `exists_refinement_of_inter_covers`: given a paracompact normal (in particular paracompact
    Hausdorff) space `X`, `k : ℕ`, an open cover `{U α}` of `X`, and open covers `{V A₀ β}` of
    each `(k + 1)`-fold intersection `⋂ α ∈ A₀, U α`, constructs an open cover `{W α̃}` with
    projection `π : α̃ → A` satisfying:
    1. `W α̃ ⊆ U (π α̃)` for all `α̃`;
    2. for every `(k + 1)`-tuple with pairwise distinct projections `π (f i)` forming `A₀`,
       either `⋂ i, W (f i) = ∅` or `∃ β, ⋂ i, W (f i) ⊆ V A₀ β`.
  - `exists_refinement_of_inter_covers_nonempty`: the unconditional existential form when every
    `B A₀` is nonempty (including covers of empty intersections by `{∅}`).
-/

public section

open Filter Set TopologicalSpace Topology

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Covering dimension (HTT Definition 7.2.3.1) -/

/-- A family `V : β → Set X` has *order `≤ n + 1`* (HTT Definition `7.2.3.1`) if every `(n + 2)`-fold
intersection of members with pairwise distinct indices is empty. -/
@[expose]
def HasCoverOrderLE {X : Type u} {β : Type v} (V : β → Set X) (n : ℕ) : Prop :=
  ∀ f : Fin (n + 2) → β, Function.Injective f → (⋂ i : Fin (n + 2), V (f i)) = ∅

theorem hasCoverOrderLE_iff_forall_notMem {X : Type u} {β : Type v} {V : β → Set X} {n : ℕ} :
    HasCoverOrderLE V n ↔
      ∀ (x : X) (f : Fin (n + 2) → β), Function.Injective f → ¬ ∀ i : Fin (n + 2), x ∈ V (f i) := by
  constructor
  · intro h x f hf hMem
    have hx : x ∈ ⋂ i : Fin (n + 2), V (f i) := Set.mem_iInter.mpr hMem
    rw [h f hf] at hx
    exact hx
  · intro h f hf
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    exact h x f hf (Set.mem_iInter.mp hx)

theorem HasCoverOrderLE.mono {X : Type u} {β : Type v} {V : β → Set X} {n m : ℕ}
    (h : HasCoverOrderLE V n) (hnm : n ≤ m) : HasCoverOrderLE V m := by
  intro f hf
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  have hSub : ∀ i : Fin (n + 2), x ∈ V (f (Fin.castLE (Nat.add_le_add_right hnm 2) i)) :=
    fun i ↦ Set.mem_iInter.mp hx _
  have hInj : Function.Injective (f ∘ Fin.castLE (Nat.add_le_add_right hnm 2)) :=
    hf.comp (Fin.castLE_injective _)
  exact hasCoverOrderLE_iff_forall_notMem.1 h x _ hInj hSub

theorem HasCoverOrderLE.subset {X : Type u} {β : Type v} {V W : β → Set X} {n : ℕ}
    (h : HasCoverOrderLE V n) (hWV : ∀ b, W b ⊆ V b) : HasCoverOrderLE W n := by
  intro f hf
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  have hxV : x ∈ ⋂ i, V (f i) := Set.mem_iInter.mpr fun i ↦ hWV (f i) (Set.mem_iInter.mp hx i)
  rw [h f hf] at hxV
  exact hxV

theorem HasCoverOrderLE.preimage {X : Type u} {Y : Type v} {β : Type w}
    {V : β → Set Y} {n : ℕ} (h : HasCoverOrderLE V n) (g : X → Y) :
    HasCoverOrderLE (fun b ↦ g ⁻¹' V b) n := by
  intro f hf
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  have hxV : g x ∈ ⋂ i, V (f i) := Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mp hx i
  rw [h f hf] at hxV
  exact hxV

/-- Collapsing an open refinement `(β, V, π)` of order `≤ n + 1` along `π : β → α` produces a
same-index refinement `W a = ⋃ (b) (_ : π b = a), V b` still of order `≤ n + 1`. -/
theorem hasCoverOrderLE_collapse {X : Type u} {α : Type v} {β : Type w}
    {V : β → Set X} {n : ℕ} (π : β → α) (hOrder : HasCoverOrderLE V n) :
    HasCoverOrderLE (fun a ↦ ⋃ (b : β) (_ : π b = a), V b) n := by
  rw [hasCoverOrderLE_iff_forall_notMem] at hOrder ⊢
  intro x f hf hMem
  have hPick : ∀ i : Fin (n + 2), ∃ b : β, π b = f i ∧ x ∈ V b := fun i ↦ by
    simpa only [Set.mem_iUnion, exists_prop] using hMem i
  choose g hgEq hgMem using hPick
  have hgInj : Function.Injective g := fun i j hij ↦ hf (by rw [← hgEq i, ← hgEq j, hij])
  exact hOrder x g hgInj hgMem

/-- **HTT Definition 7.2.3.1.** A topological space `X` has *covering dimension `≤ n`* if every open
covering `{U a}` of `X` (indexed in the same universe as `X`, equivalently in any universe) has an
open refinement `{V a}` (indexed by the same set, equivalently by any index set) of order
`≤ n + 1`. -/
@[expose]
def HasCoveringDimLE (X : Type u) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ (α : Type u) (U : α → Set X), (∀ a, IsOpen (U a)) → (⋃ a, U a) = Set.univ →
    ∃ V : α → Set X, (∀ a, IsOpen (V a)) ∧ (⋃ a, V a) = Set.univ ∧
      (∀ a, V a ⊆ U a) ∧ HasCoverOrderLE V n

/-- Finite-cover variant of covering dimension (HTT Remark `7.2.3.2`): every finite open covering
`{U a}` of `X` has a same-index open refinement `{V a}` of order `≤ n + 1`. -/
@[expose]
def HasFiniteCoveringDimLE (X : Type u) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ (m : ℕ) (U : Fin m → Set X), (∀ a, IsOpen (U a)) → (⋃ a, U a) = Set.univ →
    ∃ V : Fin m → Set X, (∀ a, IsOpen (V a)) ∧ (⋃ a, V a) = Set.univ ∧
      (∀ a, V a ⊆ U a) ∧ HasCoverOrderLE V n

/-- Any space with `HasCoveringDimLE X n` admits an open refinement of order `≤ n + 1` for open
coverings indexed by any universe `v`. -/
theorem HasCoveringDimLE.exists_refinement {X : Type u} [TopologicalSpace X] {n : ℕ}
    (hDim : HasCoveringDimLE X n) {α : Type v} (U : α → Set X)
    (hUo : ∀ a, IsOpen (U a)) (hCover : (⋃ a, U a) = Set.univ) :
    ∃ (β : Type u) (V : β → Set X) (π : β → α),
      (∀ b, IsOpen (V b)) ∧ (⋃ b, V b) = Set.univ ∧
        (∀ b, V b ⊆ U (π b)) ∧ HasCoverOrderLE V n := by
  let R := Set.range U
  have hRo : ∀ r : R, IsOpen r.1 := fun ⟨_, a, ha⟩ ↦ ha ▸ hUo a
  have hRCover : (⋃ r : R, r.1) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ a, U a := by rw [hCover]; trivial
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨U a, a, rfl⟩, ha⟩
  obtain ⟨V, hVo, hVCover, hVSub, hVOrder⟩ := hDim R (fun r ↦ r.1) hRo hRCover
  refine ⟨R, V, fun r ↦ r.2.choose, hVo, hVCover, fun r ↦ ?_, hVOrder⟩
  exact (hVSub r).trans (by rw [r.2.choose_spec])

/-- Equivalence between same-index refinements (HTT Definition `7.2.3.1` verbatim) and arbitrary
index-set refinements. -/
theorem hasCoveringDimLE_iff_exists_refinement {X : Type u} [TopologicalSpace X] {n : ℕ} :
    HasCoveringDimLE X n ↔
      ∀ (α : Type u) (U : α → Set X), (∀ a, IsOpen (U a)) → (⋃ a, U a) = Set.univ →
        ∃ (β : Type u) (V : β → Set X) (π : β → α),
          (∀ b, IsOpen (V b)) ∧ (⋃ b, V b) = Set.univ ∧
            (∀ b, V b ⊆ U (π b)) ∧ HasCoverOrderLE V n := by
  constructor
  · intro hDim α U hUo hCover
    exact hDim.exists_refinement U hUo hCover
  · intro hRef α U hUo hCover
    obtain ⟨β, V, π, hVo, hVCover, hVSub, hVOrder⟩ := hRef α U hUo hCover
    refine ⟨fun a ↦ ⋃ (b : β) (_ : π b = a), V b,
      fun a ↦ isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦ hVo b, ?_, ?_,
      hasCoverOrderLE_collapse π hVOrder⟩
    · apply Set.Subset.antisymm (Set.subset_univ _)
      intro x _
      have hx : x ∈ ⋃ b, V b := by rw [hVCover]; trivial
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨π b, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨rfl, hb⟩⟩⟩
    · intro a x hx
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
      obtain ⟨rfl, hxb⟩ := Set.mem_iUnion.mp hb
      exact hVSub b hxb

/-- `HasCoveringDimLE X n` implies same-index refinement for covers indexed by any universe `v`. -/
theorem HasCoveringDimLE.sameIndex_univ_poly {X : Type u} [TopologicalSpace X] {n : ℕ}
    (hDim : HasCoveringDimLE X n) {α : Type v} (U : α → Set X)
    (hUo : ∀ a, IsOpen (U a)) (hCover : (⋃ a, U a) = Set.univ) :
    ∃ V : α → Set X, (∀ a, IsOpen (V a)) ∧ (⋃ a, V a) = Set.univ ∧
      (∀ a, V a ⊆ U a) ∧ HasCoverOrderLE V n := by
  obtain ⟨β, V, π, hVo, hVCover, hVSub, hVOrder⟩ := hDim.exists_refinement U hUo hCover
  refine ⟨fun a ↦ ⋃ (b : β) (_ : π b = a), V b,
    fun a ↦ isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦ hVo b, ?_, ?_,
    hasCoverOrderLE_collapse π hVOrder⟩
  · apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    have hx : x ∈ ⋃ b, V b := by rw [hVCover]; trivial
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨π b, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨rfl, hb⟩⟩⟩
  · intro a x hx
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
    obtain ⟨rfl, hxb⟩ := Set.mem_iUnion.mp hb
    exact hVSub b hxb

/-- `HasFiniteCoveringDimLE X n` is equivalent to same-index refinement for any `Fintype`-indexed
open cover. -/
theorem hasFiniteCoveringDimLE_iff_fintype {X : Type u} [TopologicalSpace X] {n : ℕ} :
    HasFiniteCoveringDimLE X n ↔
      ∀ (α : Type v) [Fintype α] (U : α → Set X), (∀ a, IsOpen (U a)) → (⋃ a, U a) = Set.univ →
        ∃ V : α → Set X, (∀ a, IsOpen (V a)) ∧ (⋃ a, V a) = Set.univ ∧
          (∀ a, V a ⊆ U a) ∧ HasCoverOrderLE V n := by
  constructor
  · intro hFin α _ U hUo hCover
    let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
    obtain ⟨V, hVo, hVCover, hVSub, hVOrder⟩ :=
      hFin (Fintype.card α) (fun i ↦ U (e.symm i)) (fun i ↦ hUo _) (by
        ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hx : x ∈ ⋃ a, U a := by rw [hCover]; trivial
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
        exact ⟨e a, by simpa only [Equiv.symm_apply_apply] using ha⟩)
    refine ⟨fun a ↦ V (e a), fun a ↦ hVo (e a), ?_, ?_, ?_⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx : x ∈ ⋃ i, V i := by rw [hVCover]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨e.symm i, by simpa only [Equiv.apply_symm_apply] using hi⟩
    · intro a
      simpa only [Equiv.symm_apply_apply] using hVSub (e a)
    · intro f hf
      exact hVOrder (e ∘ f) (e.injective.comp hf)
  · intro h m U hUo hCover
    obtain ⟨V, hVo, hVCover, hVSub, hVOrder⟩ :=
      h (ULift.{v} (Fin m)) (fun i ↦ U i.down) (fun i ↦ hUo i.down) (by
        ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hx : x ∈ ⋃ a, U a := by rw [hCover]; trivial
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
        exact ⟨ULift.up a, ha⟩)
    refine ⟨fun i ↦ V (ULift.up i), fun i ↦ hVo _, ?_, fun i ↦ hVSub _, ?_⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx : x ∈ ⋃ i : ULift.{v} (Fin m), V i := by rw [hVCover]; trivial
      obtain ⟨⟨i⟩, hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨i, hi⟩
    · intro f hf
      exact hVOrder (ULift.up ∘ f) (ULift.up_injective.comp hf)

/-- `HasCoveringDimLE X n` implies `HasFiniteCoveringDimLE X n`. -/
theorem HasCoveringDimLE.toFinite {X : Type u} [TopologicalSpace X] {n : ℕ}
    (h : HasCoveringDimLE X n) : HasFiniteCoveringDimLE X n :=
  fun _ U hUo hCover ↦ h.sameIndex_univ_poly U hUo hCover

theorem HasCoveringDimLE.mono {X : Type u} [TopologicalSpace X] {n m : ℕ}
    (h : HasCoveringDimLE X n) (hnm : n ≤ m) : HasCoveringDimLE X m := by
  intro α U hUo hCover
  obtain ⟨V, hVo, hVCover, hVSub, hVOrder⟩ := h α U hUo hCover
  exact ⟨V, hVo, hVCover, hVSub, hVOrder.mono hnm⟩

theorem HasFiniteCoveringDimLE.mono {X : Type u} [TopologicalSpace X] {n m : ℕ}
    (h : HasFiniteCoveringDimLE X n) (hnm : n ≤ m) : HasFiniteCoveringDimLE X m := by
  intro k U hUo hCover
  obtain ⟨V, hVo, hVCover, hVSub, hVOrder⟩ := h k U hUo hCover
  exact ⟨V, hVo, hVCover, hVSub, hVOrder.mono hnm⟩

theorem HasCoveringDimLE.of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (hX : HasCoveringDimLE X n) (e : X ≃ₜ Y) : HasCoveringDimLE Y n := by
  intro α U hUo hCover
  obtain ⟨V, hVo, hVCover, hVSub, hVOrder⟩ :=
    hX.sameIndex_univ_poly (fun a ↦ e ⁻¹' U a) (fun a ↦ (hUo a).preimage e.continuous) (by
      rw [← Set.preimage_iUnion, hCover, Set.preimage_univ])
  refine ⟨fun a ↦ e.symm ⁻¹' V a, fun a ↦ (hVo a).preimage e.symm.continuous, ?_, ?_,
    hVOrder.preimage e.symm⟩
  · rw [← Set.preimage_iUnion, hVCover, Set.preimage_univ]
  · intro a y hy
    have hy' := hVSub a hy
    simpa only [Set.mem_preimage, e.apply_symm_apply] using hy'

theorem HasFiniteCoveringDimLE.of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (hX : HasFiniteCoveringDimLE X n) (e : X ≃ₜ Y) : HasFiniteCoveringDimLE Y n := by
  intro m U hUo hCover
  obtain ⟨V, hVo, hVCover, hVSub, hVOrder⟩ :=
    hX m (fun a ↦ e ⁻¹' U a) (fun a ↦ (hUo a).preimage e.continuous) (by
      rw [← Set.preimage_iUnion, hCover, Set.preimage_univ])
  refine ⟨fun a ↦ e.symm ⁻¹' V a, fun a ↦ (hVo a).preimage e.symm.continuous, ?_, ?_,
    hVOrder.preimage e.symm⟩
  · rw [← Set.preimage_iUnion, hVCover, Set.preimage_univ]
  · intro a y hy
    have hy' := hVSub a hy
    simpa only [Set.mem_preimage, e.apply_symm_apply] using hy'

/-- Closed subspaces inherit `HasFiniteCoveringDimLE`. -/
theorem HasFiniteCoveringDimLE.of_isClosed {X : Type u} [TopologicalSpace X] {n : ℕ}
    (hX : HasFiniteCoveringDimLE X n) {F : Set X} (hF : IsClosed F) :
    HasFiniteCoveringDimLE F n := by
  intro m U hUo hCover
  have hLift : ∀ i : Fin m, ∃ U' : Set X, IsOpen U' ∧ (↑) ⁻¹' U' = U i := fun i ↦
    isOpen_induced_iff.mp (hUo i)
  choose U' hU'o hU'eq using hLift
  let Uext : Option (Fin m) → Set X := Option.elim' Fᶜ U'
  have hExto : ∀ i, IsOpen (Uext i) := Option.forall.2 ⟨hF.isOpen_compl, hU'o⟩
  have hExtCover : (⋃ i, Uext i) = Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    by_cases hxF : x ∈ F
    · have hx : (⟨x, hxF⟩ : F) ∈ ⋃ i, U i := by rw [hCover]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      rw [← hU'eq i] at hi
      exact Set.mem_iUnion.mpr ⟨some i, hi⟩
    · exact Set.mem_iUnion.mpr ⟨none, hxF⟩
  obtain ⟨Vext, hVexto, hVextCover, hVextSub, hVextOrder⟩ :=
    (hasFiniteCoveringDimLE_iff_fintype.{u, 0}).1 hX (Option (Fin m)) Uext hExto hExtCover
  refine ⟨fun i ↦ (↑) ⁻¹' Vext (some i), fun i ↦ (hVexto (some i)).preimage continuous_subtype_val,
    ?_, ?_, ?_⟩
  · apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    have hx : (x : X) ∈ ⋃ i, Vext i := by rw [hVextCover]; trivial
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    cases j with
    | none => exact (hVextSub none hj x.2).elim
    | some i => exact Set.mem_iUnion.mpr ⟨i, hj⟩
  · intro i x hx
    rw [← hU'eq i]
    exact hVextSub (some i) hx
  · intro f hf
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have hxV : (x : X) ∈ ⋂ i, Vext (some (f i)) := Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mp hx i
    have hEmpty : (⋂ i, Vext (some (f i))) = ∅ := hVextOrder (some ∘ f) ((Option.some_injective _).comp hf)
    rw [hEmpty] at hxV
    exact hxV

/-- Closed subspaces inherit `HasCoveringDimLE`. -/
theorem HasCoveringDimLE.of_isClosed {X : Type u} [TopologicalSpace X] {n : ℕ}
    (hX : HasCoveringDimLE X n) {F : Set X} (hF : IsClosed F) :
    HasCoveringDimLE F n := by
  intro α U hUo hCover
  have hLift : ∀ a : α, ∃ U' : Set X, IsOpen U' ∧ (↑) ⁻¹' U' = U a := fun a ↦
    isOpen_induced_iff.mp (hUo a)
  choose U' hU'o hU'eq using hLift
  let Uext : Option α → Set X := Option.elim' Fᶜ U'
  have hExto : ∀ i, IsOpen (Uext i) := Option.forall.2 ⟨hF.isOpen_compl, hU'o⟩
  have hExtCover : (⋃ i, Uext i) = Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    by_cases hxF : x ∈ F
    · have hx : (⟨x, hxF⟩ : F) ∈ ⋃ a, U a := by rw [hCover]; trivial
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
      rw [← hU'eq a] at ha
      exact Set.mem_iUnion.mpr ⟨some a, ha⟩
    · exact Set.mem_iUnion.mpr ⟨none, hxF⟩
  obtain ⟨Vext, hVexto, hVextCover, hVextSub, hVextOrder⟩ :=
    hX (Option α) Uext hExto hExtCover
  refine ⟨fun a ↦ (↑) ⁻¹' Vext (some a), fun a ↦ (hVexto (some a)).preimage continuous_subtype_val,
    ?_, ?_, ?_⟩
  · apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    have hx : (x : X) ∈ ⋃ i, Vext i := by rw [hVextCover]; trivial
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    cases j with
    | none => exact (hVextSub none hj x.2).elim
    | some a => exact Set.mem_iUnion.mpr ⟨a, hj⟩
  · intro a x hx
    rw [← hU'eq a]
    exact hVextSub (some a) hx
  · intro f hf
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have hxV : (x : X) ∈ ⋂ i, Vext (some (f i)) := Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mp hx i
    have hEmpty : (⋂ i, Vext (some (f i))) = ∅ := hVextOrder (some ∘ f) ((Option.some_injective _).comp hf)
    rw [hEmpty] at hxV
    exact hxV

/-- For compact spaces, `HasFiniteCoveringDimLE` immediately implies `HasCoveringDimLE`. -/
theorem HasCoveringDimLE.of_compactSpace {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {n : ℕ} (hFin : HasFiniteCoveringDimLE X n) : HasCoveringDimLE X n := by
  intro α U hUo hCover
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo hCover.ge
  obtain ⟨V, hVo, hVCover, hVSub, hVOrder⟩ :=
    (hasFiniteCoveringDimLE_iff_fintype.{u, u}).1 hFin t (fun a ↦ U a.1) (fun a ↦ hUo a.1) (by
      apply Set.Subset.antisymm (Set.subset_univ _)
      intro x _
      obtain ⟨a, hat, hxa⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
      exact Set.mem_iUnion.mpr ⟨⟨a, hat⟩, hxa⟩)
  classical
  refine ⟨fun a ↦ if ha : a ∈ t then V ⟨a, ha⟩ else ∅,
    fun a ↦ by dsimp only; split_ifs with ha; exact hVo ⟨a, ha⟩; exact isOpen_empty, ?_, ?_, ?_⟩
  · apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    have hx : x ∈ ⋃ a : t, V a := by rw [hVCover]; trivial
    obtain ⟨⟨a, hat⟩, hxa⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨a, by simp [hat, hxa]⟩
  · intro a
    dsimp only
    split_ifs with ha
    · exact hVSub ⟨a, ha⟩
    · exact Set.empty_subset _
  · intro f hf
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have hMem : ∀ i : Fin (n + 2), ∃ hi : f i ∈ t, x ∈ V ⟨f i, hi⟩ := fun i ↦ by
      have hi := Set.mem_iInter.mp hx i
      by_cases hfi : f i ∈ t
      · simp only [hfi, ↓reduceDIte] at hi
        exact ⟨hfi, hi⟩
      · simp only [hfi, ↓reduceDIte] at hi
        exact hi.elim
    let f' : Fin (n + 2) → t := fun i ↦ ⟨f i, (hMem i).1⟩
    have hf' : Function.Injective f' := fun i j hij ↦ hf (congrArg Subtype.val hij)
    exact hasCoverOrderLE_iff_forall_notMem.1 hVOrder x f' hf' fun i ↦ (hMem i).2

/-- The covering dimension `coveringDim X : WithBot ℕ∞` of a topological space `X`:
`⊥` iff `X` is empty, and `≤ ↑(n : ℕ∞)` iff `HasCoveringDimLE X n`. -/
@[expose]
def coveringDim (X : Type u) [TopologicalSpace X] : WithBot ℕ∞ :=
  sInf ({ d : WithBot ℕ∞ | (d = ⊥ ∧ IsEmpty X) ∨ ∃ n : ℕ, d = ((n : ℕ∞) : WithBot ℕ∞) ∧ HasCoveringDimLE X n })

theorem coveringDim_eq_bot_iff (X : Type u) [TopologicalSpace X] :
    coveringDim X = ⊥ ↔ IsEmpty X := by
  constructor
  · intro h
    by_contra hNotEmpty
    rw [not_isEmpty_iff] at hNotEmpty
    have hZeroLe : ((0 : ℕ∞) : WithBot ℕ∞) ≤ coveringDim X := by
      refine le_sInf ?_
      rintro d (⟨rfl, hE⟩ | ⟨n, rfl, _⟩)
      · exact (hE.false hNotEmpty.some).elim
      · exact WithBot.coe_le_coe.mpr (Nat.cast_nonneg n)
    rw [h] at hZeroLe
    exact not_le.mpr (WithBot.bot_lt_coe (0 : ℕ∞)) hZeroLe
  · intro hEmpty
    exact le_bot_iff.mp (sInf_le (Or.inl ⟨rfl, hEmpty⟩))

theorem coveringDim_le_nat_iff (X : Type u) [TopologicalSpace X] (n : ℕ) :
    coveringDim X ≤ ((n : ℕ∞) : WithBot ℕ∞) ↔ HasCoveringDimLE X n := by
  constructor
  · intro hLe
    by_contra hNot
    have hSuccLe : (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ coveringDim X := by
      refine le_sInf ?_
      rintro d (⟨rfl, hE⟩ | ⟨m, rfl, hDim⟩)
      · exact (hNot fun α U _ _ ↦ ⟨fun _ ↦ ∅, fun _ ↦ isOpen_empty,
          by ext x; exact (hE.false x).elim, fun _ ↦ Set.empty_subset _,
          fun _ _ ↦ by ext x; exact (hE.false x).elim⟩).elim
      · have hgt : n < m := by
          by_contra hle
          exact hNot (hDim.mono (not_lt.mp hle))
        exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hgt)
    have hContr : (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞) :=
      hSuccLe.trans hLe
    have hNat : n + 1 ≤ n := by exact_mod_cast WithBot.coe_le_coe.mp hContr
    exact Nat.not_succ_le_self n hNat
  · intro hDim
    exact sInf_le (Or.inr ⟨n, rfl, hDim⟩)

/-- Every discrete space has covering dimension `≤ 0`. -/
theorem hasCoveringDimLE_zero_of_discrete (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    HasCoveringDimLE X 0 := by
  rw [hasCoveringDimLE_iff_exists_refinement]
  intro α U _ hCover
  have hEx : ∀ x : X, ∃ a : α, x ∈ U a := fun x ↦
    Set.mem_iUnion.mp (by rw [hCover]; trivial)
  choose π hπ using hEx
  refine ⟨X, fun x ↦ {x}, π, fun _ ↦ isOpen_discrete _, ?_, fun x _ h ↦ h ▸ hπ x, ?_⟩
  · ext x; simp
  · rw [hasCoverOrderLE_iff_forall_notMem]
    intro x f hf hMem
    have h0 : x = f 0 := hMem 0
    have h1 : x = f 1 := hMem 1
    exact Fin.zero_ne_one (hf (h0.symm.trans h1))

/-- Every `Subsingleton` space has covering dimension `≤ 0`. -/
theorem hasCoveringDimLE_zero_of_subsingleton (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    HasCoveringDimLE X 0 := by
  have : DiscreteTopology X := inferInstance
  exact hasCoveringDimLE_zero_of_discrete X

/-- Every compact totally disconnected Hausdorff space has covering dimension `≤ 0`
(connecting HTT Definition `7.2.3.1` with HTT Remark `7.2.4.4`). -/
theorem hasCoveringDimLE_zero_of_compact_t2_totallyDisconnected (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] :
    HasCoveringDimLE X 0 := by
  have : ZeroDimensionalSpace X := inferInstance
  apply HasCoveringDimLE.of_compactSpace
  intro m U hUo hCover
  have hEx : ∀ x : X, ∃ (i : Fin m) (W : Set X), IsClopen W ∧ x ∈ W ∧ W ⊆ U i := by
    intro x
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (by rw [hCover]; trivial : x ∈ ⋃ i, U i)
    obtain ⟨W, hWCl, hxW, hWU⟩ := exists_isClopen_mem_of_isOpen (hUo i) hxi
    exact ⟨i, W, hWCl, hxW, hWU⟩
  choose idx W hWCl hxW hWU using hEx
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W (fun x ↦ (hWCl x).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxW x⟩)
  classical
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let W' : Fin t.card → Set X := fun k ↦ W (e k).1
  let r : Fin t.card → Fin m := fun k ↦ idx (e k).1
  let P : Fin t.card → Set X := fun k ↦ W' k \ ⋃ (j : Fin t.card) (_ : j < k), W' j
  have hPo : ∀ k, IsOpen (P k) := fun k ↦
    ((hWCl (e k).1).isOpen).sdiff
      (isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦ (hWCl (e j).1).isClosed)
  have hPCover : (⋃ k, P k) = Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    have hxMem : ∃ k : Fin t.card, x ∈ W' k := by
      obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
      exact ⟨e.symm ⟨y, hyt⟩, by simpa only [W', Equiv.apply_symm_apply] using hxy⟩
    let k₀ : Fin t.card := WellFounded.min wellFounded_lt { k | x ∈ W' k } hxMem
    have hk₀ : x ∈ W' k₀ := WellFounded.min_mem wellFounded_lt { k | x ∈ W' k } hxMem
    refine Set.mem_iUnion.mpr ⟨k₀, hk₀, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro j hjk hxj
    exact WellFounded.not_lt_min wellFounded_lt { k | x ∈ W' k } hxj hjk
  have hPOrder : HasCoverOrderLE P 0 := by
    rw [hasCoverOrderLE_iff_forall_notMem]
    intro x f hf hMem
    have hne : f 0 ≠ f 1 := fun h ↦ Fin.zero_ne_one (hf h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hMem 1).2 (Set.mem_iUnion.mpr ⟨f 0, Set.mem_iUnion.mpr ⟨hlt, (hMem 0).1⟩⟩)
    · exact (hMem 0).2 (Set.mem_iUnion.mpr ⟨f 1, Set.mem_iUnion.mpr ⟨hgt, (hMem 1).1⟩⟩)
  refine ⟨fun i ↦ ⋃ (k : Fin t.card) (_ : r k = i), P k,
    fun i ↦ isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ hPo k, ?_, ?_,
    hasCoverOrderLE_collapse r hPOrder⟩
  · apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (by rw [hPCover]; trivial : x ∈ ⋃ k, P k)
    exact Set.mem_iUnion.mpr ⟨r k, Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨rfl, hxk⟩⟩⟩
  · intro i x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    obtain ⟨rfl, hxk⟩ := Set.mem_iUnion.mp hk
    exact hWU (e k).1 hxk.1

/-! ### Section 2: Dowker's theorem and Stone–Čech equality (HTT Remark 7.2.3.2) -/

/-- Helper for Dowker's theorem: in a paracompact normal space with `HasFiniteCoveringDimLE X n`,
every countable open covering `{G k}` of `X` has a same-index open refinement of order `≤ n + 1`. -/
private theorem hasCoveringDimLE_countable_of_finite {X : Type u} [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X] {n : ℕ}
    (hFin : HasFiniteCoveringDimLE X n)
    (G : ℕ → Set X) (hGo : ∀ k, IsOpen (G k)) (hGCover : (⋃ k, G k) = Set.univ) :
    ∃ H : ℕ → Set X, (∀ k, IsOpen (H k)) ∧ (⋃ k, H k) = Set.univ ∧
      (∀ k, H k ⊆ G k) ∧ HasCoverOrderLE H n := by
  obtain ⟨ψ, hψSub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ G hGo hGCover.ge
  let s : ℕ → X → ℝ := fun m x ↦ ∑ i ∈ Finset.range (m + 1), ψ i x
  let t : ℕ → X → ℝ := fun m x ↦ max (0 : ℝ) (1 - 2 * s m x)
  have hsCont (m : ℕ) : Continuous (s m) := by
    exact continuous_finsetSum (Finset.range (m + 1)) (fun i _ ↦ (ψ i).continuous)
  have htCont (m : ℕ) : Continuous (t m) :=
    continuous_const.max (continuous_const.sub (continuous_const.mul (hsCont m)))
  have htNonneg (m : ℕ) (x : X) : 0 ≤ t m x := le_max_left 0 _
  have htLF : LocallyFinite fun m ↦ Function.support (t m) := by
    intro x
    obtain ⟨N, hN, hFinN⟩ := ψ.locallyFinite x
    let S : Finset ℕ := hFinN.toFinset
    let M : ℕ := S.sup id
    refine ⟨N, hN, (Finset.range (M + 1)).finite_toSet.subset ?_⟩
    rintro m ⟨y, hmy, hyN⟩
    by_contra hmNot
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hmNot
    have hSuppSub : Function.support (fun i ↦ ψ i y) ⊆ Finset.range (m + 1) := by
      intro i hi
      have hiS : i ∈ S := hFinN.mem_toFinset.mpr ⟨y, hi, hyN⟩
      have hiLe : i ≤ M := Finset.le_sup (f := id) hiS
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hiLe.trans (Nat.le_of_succ_le hmNot)))
    have hSumOne : s m y = 1 := by
      have hEq : s m y = ∑ᶠ i, ψ i y :=
        (finsum_eq_sum_of_support_subset (fun i ↦ ψ i y) hSuppSub).symm
      rw [hEq, ψ.sum_eq_one (Set.mem_univ y)]
    have hZero : t m y = 0 := by
      simp only [t, hSumOne, mul_one]
      norm_num
    exact hmy hZero
  let g : X → ℝ := fun x ↦ ∑ᶠ m, t m x
  have hgCont : Continuous g := continuous_finsum htCont htLF
  have hgNonneg (x : X) : 0 ≤ g x := finsum_nonneg fun m ↦ htNonneg m x
  have hgBound (M : ℕ) (x : X) (hx : g x ≤ (M : ℝ)) :
      ∃ k < 2 * M + 1, x ∈ G k := by
    have hSumPos : (1 / 4 : ℝ) ≤ s (2 * M) x := by
      by_contra hLt
      push Not at hLt
      have hTerm : ∀ m ∈ Finset.range (2 * M + 1), (1 / 2 : ℝ) ≤ t m x := fun m hm ↦ by
        have hmLe : m ≤ 2 * M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hsLe : s m x ≤ s (2 * M) x := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.add_le_add_right hmLe 1)) (fun i _ _ ↦ ψ.nonneg i x)
        have h1 : (1 / 2 : ℝ) ≤ 1 - 2 * s m x := by linarith
        exact h1.trans (le_max_right 0 _)
      have hFinSupp : (Function.support (fun m ↦ t m x)).Finite := htLF.point_finite x
      have hSumLe : (∑ m ∈ Finset.range (2 * M + 1), t m x) ≤ g x := by
        let F : Finset ℕ := hFinSupp.toFinset ∪ Finset.range (2 * M + 1)
        have hEq : g x = ∑ m ∈ F, t m x := finsum_eq_sum_of_support_subset _ (by
          intro m hm
          exact Finset.mem_union_left _ (hFinSupp.mem_toFinset.mpr hm))
        rw [hEq]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          fun m _ _ ↦ htNonneg m x
      have hLower : ((2 * M + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ ∑ m ∈ Finset.range (2 * M + 1), t m x := by
        calc
          ((2 * M + 1 : ℕ) : ℝ) * (1 / 2 : ℝ)
              = ∑ _m ∈ Finset.range (2 * M + 1), (1 / 2 : ℝ) := by simp
          _ ≤ ∑ m ∈ Finset.range (2 * M + 1), t m x := Finset.sum_le_sum hTerm
      have hBig : (M : ℝ) + 1 / 2 ≤ g x := by
        have hCast : ((2 * M + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) = (M : ℝ) + 1 / 2 := by push_cast; ring
        linarith
      linarith
    have hExPos : ∃ k ∈ Finset.range (2 * M + 1), 0 < ψ k x := by
      by_contra hAll
      push Not at hAll
      have hZero : s (2 * M) x ≤ 0 := Finset.sum_nonpos fun k hk ↦ hAll k hk
      linarith
    obtain ⟨k, hkRange, hkPos⟩ := hExPos
    exact ⟨k, Finset.mem_range.mp hkRange, hψSub k (subset_tsupport (ψ k) hkPos.ne')⟩
  -- Closed bands `E j` (even) and `O j` (odd), and their open interiors `Ueven j`, `Uodd j`:
  let E (j : ℕ) : Set X := { x | (2 * j : ℝ) - 1 / 3 ≤ g x ∧ g x ≤ (2 * j : ℝ) + 4 / 3 }
  let Ueven (j : ℕ) : Set X := { x | (2 * j : ℝ) - 1 / 3 < g x ∧ g x < (2 * j : ℝ) + 4 / 3 }
  let O (j : ℕ) : Set X := { x | (2 * j : ℝ) + 1 ≤ g x ∧ g x ≤ (2 * j : ℝ) + 2 }
  let Uodd (j : ℕ) : Set X := { x | (2 * j : ℝ) + 1 < g x ∧ g x < (2 * j : ℝ) + 2 }
  have hEClosed (j : ℕ) : IsClosed (E j) :=
    (isClosed_le continuous_const hgCont).inter (isClosed_le hgCont continuous_const)
  have hOClosed (j : ℕ) : IsClosed (O j) :=
    (isClosed_le continuous_const hgCont).inter (isClosed_le hgCont continuous_const)
  have hUevenOpen (j : ℕ) : IsOpen (Ueven j) :=
    (isOpen_lt continuous_const hgCont).inter (isOpen_lt hgCont continuous_const)
  have hUoddOpen (j : ℕ) : IsOpen (Uodd j) :=
    (isOpen_lt continuous_const hgCont).inter (isOpen_lt hgCont continuous_const)
  -- Step 1: On each closed even band `E j`, refine `{G k}_{k < 4j+5}` to order `≤ n+1` and lift
  -- open sets `Aext j k ⊆ G k` in `X` whose restriction to `E j` covers `E j` with order `≤ n+1`.
  have hEvenStep (j : ℕ) : ∃ Aext : Fin (4 * j + 5) → Set X,
      (∀ k, IsOpen (Aext k)) ∧
      (∀ k, Aext k ⊆ G k.1) ∧
      (E j ⊆ ⋃ k, Aext k) ∧
      HasCoverOrderLE (fun k ↦ Aext k ∩ E j) n := by
    have hEFin : HasFiniteCoveringDimLE (E j) n := hFin.of_isClosed (hEClosed j)
    have hECover : (⋃ k : Fin (4 * j + 5), ((↑) ⁻¹' G k.1 : Set (E j))) = Set.univ := by
      apply Set.Subset.antisymm (Set.subset_univ _)
      intro x _
      have hLe : g x.1 ≤ ((2 * j + 2 : ℕ) : ℝ) := by push_cast; linarith [x.2.2]
      obtain ⟨k, hk, hxG⟩ := hgBound (2 * j + 2) x.1 hLe
      exact Set.mem_iUnion.mpr ⟨⟨k, by omega⟩, hxG⟩
    obtain ⟨V, hVo, hVCover, hVSub, hVOrder⟩ :=
      hEFin (4 * j + 5) (fun k ↦ (↑) ⁻¹' G k.1) (fun k ↦ (hGo k.1).preimage continuous_subtype_val)
        hECover
    have hLift : ∀ k : Fin (4 * j + 5), ∃ A : Set X, IsOpen A ∧ (↑) ⁻¹' A = V k := fun k ↦
      isOpen_induced_iff.mp (hVo k)
    choose A hAo hAeq using hLift
    refine ⟨fun k ↦ A k ∩ G k.1, fun k ↦ (hAo k).inter (hGo k.1), fun _ ↦ Set.inter_subset_right,
      ?_, ?_⟩
    · intro x hxE
      have hx : (⟨x, hxE⟩ : E j) ∈ ⋃ k, V k := by rw [hVCover]; trivial
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      have hxA : x ∈ A k := by rw [← hAeq k] at hk; exact hk
      exact Set.mem_iUnion.mpr ⟨k, hxA, hVSub k hk⟩
    · rw [hasCoverOrderLE_iff_forall_notMem] at hVOrder ⊢
      intro x f hf hMem
      have hxE : x ∈ E j := (hMem 0).2
      exact hVOrder ⟨x, hxE⟩ f hf fun i ↦ by
        rw [← hAeq (f i)]
        exact (hMem i).1.1
  choose Aext hAextOpen hAextSub hAextCover hAextOrder using hEvenStep
  -- Extend `Aext j` by `∅` to all `k : ℕ`:
  let Afull (j k : ℕ) : Set X := if hk : k < 4 * j + 5 then Aext j ⟨k, hk⟩ else ∅
  have hAfullOpen (j k : ℕ) : IsOpen (Afull j k) := by
    dsimp only [Afull]; split_ifs with hk; exact hAextOpen j ⟨k, hk⟩; exact isOpen_empty
  have hAfullSub (j k : ℕ) : Afull j k ⊆ G k := by
    dsimp only [Afull]; split_ifs with hk; exact hAextSub j ⟨k, hk⟩; exact Set.empty_subset _
  -- Step 2: On each closed odd band `O j`, refine the overlap-compatible finite cover of size
  -- `4j + 9` to order `≤ n + 1`:
  have hOddStep (j : ℕ) : ∃ B : Fin (4 * j + 9) → Set X,
      (∀ k, IsOpen (B k)) ∧
      (∀ k, B k ⊆ G k.1 ∩ Uodd j) ∧
      (Uodd j ⊆ ⋃ k, B k) ∧
      (∀ k x, x ∈ B k → g x < (2 * j : ℝ) + 4 / 3 → x ∈ Afull j k.1) ∧
      (∀ k x, x ∈ B k → (2 * j : ℝ) + 5 / 3 < g x → x ∈ Afull (j + 1) k.1) ∧
      HasCoverOrderLE B n := by
    have hOFin : HasFiniteCoveringDimLE (O j) n := hFin.of_isClosed (hOClosed j)
    let W (k : Fin (4 * j + 9)) : Set X :=
      (Afull j k.1 ∪ (G k.1 ∩ { x | (2 * j : ℝ) + 4 / 3 < g x })) ∩
      (Afull (j + 1) k.1 ∪ (G k.1 ∩ { x | g x < (2 * j : ℝ) + 5 / 3 })) ∩ G k.1
    have hWo (k : Fin (4 * j + 9)) : IsOpen (W k) :=
      (((hAfullOpen j k.1).union ((hGo k.1).inter (isOpen_lt continuous_const hgCont))).inter
        ((hAfullOpen (j + 1) k.1).union ((hGo k.1).inter (isOpen_lt hgCont continuous_const)))).inter
        (hGo k.1)
    have hOCover : (⋃ k : Fin (4 * j + 9), ((↑) ⁻¹' W k : Set (O j))) = Set.univ := by
      apply Set.Subset.antisymm (Set.subset_univ _)
      intro ⟨x, hxO⟩ _
      by_cases hLeft : g x ≤ (2 * j : ℝ) + 4 / 3
      · have hxE : x ∈ E j := ⟨by linarith [hxO.1], hLeft⟩
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hAextCover j hxE)
        have hkLt : k.1 < 4 * j + 9 := by omega
        refine Set.mem_iUnion.mpr ⟨⟨k.1, hkLt⟩, ?_⟩
        have hA : x ∈ Afull j k.1 := by simp only [Afull, k.2, ↓reduceDIte]; exact hk
        have hG : x ∈ G k.1 := hAextSub j k hk
        exact ⟨⟨Or.inl hA, Or.inr ⟨hG, show g x < (2 * j : ℝ) + 5 / 3 by linarith⟩⟩, hG⟩
      · by_cases hRight : (2 * j : ℝ) + 5 / 3 ≤ g x
        · have hxE1 : x ∈ E (j + 1) := by
            refine ⟨?_, ?_⟩ <;> (push_cast; linarith [hxO.2])
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hAextCover (j + 1) hxE1)
          have hkLt : k.1 < 4 * j + 9 := by omega
          refine Set.mem_iUnion.mpr ⟨⟨k.1, hkLt⟩, ?_⟩
          have hA1 : x ∈ Afull (j + 1) k.1 := by simp only [Afull, k.2, ↓reduceDIte]; exact hk
          have hG : x ∈ G k.1 := hAextSub (j + 1) k hk
          exact ⟨⟨Or.inr ⟨hG, show (2 * j : ℝ) + 4 / 3 < g x by linarith⟩, Or.inl hA1⟩, hG⟩
        · have hLe : g x ≤ ((2 * j + 2 : ℕ) : ℝ) := by push_cast; linarith [hxO.2]
          obtain ⟨k, hk, hxG⟩ := hgBound (2 * j + 2) x hLe
          refine Set.mem_iUnion.mpr ⟨⟨k, by omega⟩, ?_⟩
          exact ⟨⟨Or.inr ⟨hxG, show (2 * j : ℝ) + 4 / 3 < g x by linarith⟩,
            Or.inr ⟨hxG, show g x < (2 * j : ℝ) + 5 / 3 by linarith⟩⟩, hxG⟩
    obtain ⟨V, hVo, hVCover, hVSub, hVOrder⟩ :=
      hOFin (4 * j + 9) (fun k ↦ (↑) ⁻¹' W k) (fun k ↦ (hWo k).preimage continuous_subtype_val)
        hOCover
    have hLift : ∀ k : Fin (4 * j + 9), ∃ B' : Set X, IsOpen B' ∧ (↑) ⁻¹' B' = V k := fun k ↦
      isOpen_induced_iff.mp (hVo k)
    choose B' hB'o hB'eq using hLift
    refine ⟨fun k ↦ B' k ∩ W k ∩ Uodd j,
      fun k ↦ ((hB'o k).inter (hWo k)).inter (hUoddOpen j),
      fun k x hx ↦ ⟨hx.1.2.2, hx.2⟩,
      ?_, ?_, ?_, ?_⟩
    · intro x hxU
      have hxO : x ∈ O j := ⟨hxU.1.le, hxU.2.le⟩
      have hx : (⟨x, hxO⟩ : O j) ∈ ⋃ k, V k := by rw [hVCover]; trivial
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      have hxB' : x ∈ B' k := by rw [← hB'eq k] at hk; exact hk
      exact Set.mem_iUnion.mpr ⟨k, ⟨hxB', hVSub k hk⟩, hxU⟩
    · intro k x hx hLt
      rcases hx.1.2.1.1 with hA | ⟨_, hGt⟩
      · exact hA
      · change (2 * j : ℝ) + 4 / 3 < g x at hGt; linarith
    · intro k x hx hGt
      rcases hx.1.2.1.2 with hA1 | ⟨_, hLt⟩
      · exact hA1
      · change g x < (2 * j : ℝ) + 5 / 3 at hLt; linarith
    · rw [hasCoverOrderLE_iff_forall_notMem] at hVOrder ⊢
      intro x f hf hMem
      have hxU : x ∈ Uodd j := (hMem 0).2
      have hxO : x ∈ O j := ⟨hxU.1.le, hxU.2.le⟩
      exact hVOrder ⟨x, hxO⟩ f hf fun i ↦ by
        rw [← hB'eq (f i)]
        exact (hMem i).1.1
  choose B hBOpen hBSub hBCover hBLeft hBRight hBOrder using hOddStep
  -- Extend `A` and `B` to `ℕ → Set X`:
  let A (j k : ℕ) : Set X := Afull j k ∩ Ueven j
  let Bfull (j k : ℕ) : Set X := if hk : k < 4 * j + 9 then B j ⟨k, hk⟩ else ∅
  let H (k : ℕ) : Set X := (⋃ j : ℕ, A j k) ∪ (⋃ j : ℕ, Bfull j k)
  have hAOpen (j k : ℕ) : IsOpen (A j k) := (hAfullOpen j k).inter (hUevenOpen j)
  have hBfullOpen (j k : ℕ) : IsOpen (Bfull j k) := by
    dsimp only [Bfull]; split_ifs with hk; exact hBOpen j ⟨k, hk⟩; exact isOpen_empty
  have hAUnique (j₁ j₂ k : ℕ) (x : X) (h1 : x ∈ Ueven j₁) (h2 : x ∈ Ueven j₂) : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
      linarith [h1.2, h2.1]
    · have hle : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
      linarith [h2.2, h1.1]
  have hBUnique (j₁ j₂ : ℕ) (x : X) (h1 : x ∈ Uodd j₁) (h2 : x ∈ Uodd j₂) : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
      linarith [h1.2, h2.1]
    · have hle : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
      linarith [h2.2, h1.1]
  refine ⟨H, fun k ↦ (isOpen_iUnion fun j ↦ hAOpen j k).union (isOpen_iUnion fun j ↦ hBfullOpen j k),
    ?_, ?_, ?_⟩
  · -- Covering:
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    let j : ℕ := Nat.floor (g x / 2)
    have hjLo : (2 * j : ℝ) ≤ g x := by
      have h := Nat.floor_le (div_nonneg (hgNonneg x) (by norm_num : (0 : ℝ) ≤ 2))
      change (j : ℝ) ≤ g x / 2 at h
      linarith
    have hjHi : g x < (2 * j : ℝ) + 2 := by
      have h : g x / 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one (g x / 2)
      linarith
    by_cases h1 : g x ≤ (2 * j : ℝ) + 1
    · have hxE : x ∈ E j := ⟨by linarith, by linarith⟩
      have hxU : x ∈ Ueven j := ⟨by linarith, by linarith⟩
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hAextCover j hxE)
      refine Set.mem_iUnion.mpr ⟨k.1, Or.inl (Set.mem_iUnion.mpr ⟨j, ?_, hxU⟩)⟩
      simp only [Afull, k.2, ↓reduceDIte]
      exact hk
    · have hxU : x ∈ Uodd j := ⟨by linarith, hjHi⟩
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hBCover j hxU)
      refine Set.mem_iUnion.mpr ⟨k.1, Or.inr (Set.mem_iUnion.mpr ⟨j, ?_⟩)⟩
      simp only [Bfull, k.2, ↓reduceDIte]
      exact hk
  · -- Refinement `H k ⊆ G k`:
    intro k x hx
    rcases hx with hxA | hxB
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxA
      exact hAfullSub j k hj.1
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxB
      dsimp only [Bfull] at hj
      split_ifs at hj with hk
      · exact (hBSub j ⟨k, hk⟩ hj).1
      · exact hj.elim
  · -- Order `≤ n + 1`:
    rw [hasCoverOrderLE_iff_forall_notMem]
    intro x f hf hMem
    -- Helper: if `x ∈ H k` implies `x ∈ Afull j k` for a fixed `j` with `x ∈ E j`, contradict `hAextOrder j`:
    have hContraEven (j : ℕ) (hxE : x ∈ E j) (hImp : ∀ k, x ∈ H k → x ∈ Afull j k) : False := by
      have hMemA : ∀ i : Fin (n + 2), ∃ hi : f i < 4 * j + 5, x ∈ Aext j ⟨f i, hi⟩ := fun i ↦ by
        have hi := hImp (f i) (hMem i)
        dsimp only [Afull] at hi
        split_ifs at hi with hlt
        · exact ⟨hlt, hi⟩
        · exact hi.elim
      let f' : Fin (n + 2) → Fin (4 * j + 5) := fun i ↦ ⟨f i, (hMemA i).1⟩
      have hf' : Function.Injective f' := fun i₁ i₂ h ↦ hf (congrArg Fin.val h)
      exact hasCoverOrderLE_iff_forall_notMem.1 (hAextOrder j) x f' hf' fun i ↦ ⟨(hMemA i).2, hxE⟩
    have hContraOdd (j : ℕ) (hImp : ∀ k, x ∈ H k → x ∈ Bfull j k) : False := by
      have hMemB : ∀ i : Fin (n + 2), ∃ hi : f i < 4 * j + 9, x ∈ B j ⟨f i, hi⟩ := fun i ↦ by
        have hi := hImp (f i) (hMem i)
        dsimp only [Bfull] at hi
        split_ifs at hi with hlt
        · exact ⟨hlt, hi⟩
        · exact hi.elim
      let f' : Fin (n + 2) → Fin (4 * j + 9) := fun i ↦ ⟨f i, (hMemB i).1⟩
      have hf' : Function.Injective f' := fun i₁ i₂ h ↦ hf (congrArg Fin.val h)
      exact hasCoverOrderLE_iff_forall_notMem.1 (hBOrder j) x f' hf' fun i ↦ (hMemB i).2
    let j : ℕ := Nat.floor (g x / 2)
    have hjLo : (2 * j : ℝ) ≤ g x := by
      have h := Nat.floor_le (div_nonneg (hgNonneg x) (by norm_num : (0 : ℝ) ≤ 2))
      change (j : ℝ) ≤ g x / 2 at h
      linarith
    have hjHi : g x < (2 * j : ℝ) + 2 := by
      have h : g x / 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one (g x / 2)
      linarith
    by_cases h1 : g x ≤ (2 * j : ℝ) + 1
    · -- Region 1: `g x ∈ [2j, 2j + 1]` (only `Ueven j`, no `Uodd j'`)
      refine hContraEven j ⟨by linarith, by linarith⟩ fun k hxH ↦ ?_
      rcases hxH with hxA | hxB
      · obtain ⟨j', hj'⟩ := Set.mem_iUnion.mp hxA
        have hjEq : j' = j := hAUnique j' j k x hj'.2 ⟨by linarith, by linarith⟩
        subst hjEq; exact hj'.1
      · obtain ⟨j', hj'⟩ := Set.mem_iUnion.mp hxB
        dsimp only [Bfull] at hj'
        split_ifs at hj' with hk
        · have hxOdd := (hBSub j' ⟨k, hk⟩ hj').2
          rcases lt_or_ge j' j with hlt | hge
          · have hle : (j' : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
            linarith [hxOdd.2]
          · have hle : (j : ℝ) ≤ (j' : ℝ) := by exact_mod_cast hge
            linarith [hxOdd.1]
        · exact hj'.elim
    · by_cases h2 : g x < (2 * j : ℝ) + 4 / 3
      · -- Region 2: `g x ∈ (2j + 1, 2j + 4/3)` (`Ueven j` and `Uodd j`, with `B j ⊆ Afull j`)
        refine hContraEven j ⟨by linarith, by linarith⟩ fun k hxH ↦ ?_
        rcases hxH with hxA | hxB
        · obtain ⟨j', hj'⟩ := Set.mem_iUnion.mp hxA
          have hjEq : j' = j := hAUnique j' j k x hj'.2 ⟨by linarith, h2⟩
          subst hjEq; exact hj'.1
        · obtain ⟨j', hj'⟩ := Set.mem_iUnion.mp hxB
          dsimp only [Bfull] at hj'
          split_ifs at hj' with hk
          · have hjEq : j' = j := hBUnique j' j x (hBSub j' ⟨k, hk⟩ hj').2 ⟨by linarith, hjHi⟩
            subst hjEq
            exact hBLeft j ⟨k, hk⟩ x hj' h2
          · exact hj'.elim
      · by_cases h3 : g x ≤ (2 * j : ℝ) + 5 / 3
        · -- Region 3: `g x ∈ [2j + 4/3, 2j + 5/3]` (only `Uodd j`, no `Ueven j'`)
          refine hContraOdd j fun k hxH ↦ ?_
          rcases hxH with hxA | hxB
          · obtain ⟨j', hj'⟩ := Set.mem_iUnion.mp hxA
            rcases le_or_gt j' j with hle | hgt
            · have hle' : (j' : ℝ) ≤ (j : ℝ) := by exact_mod_cast hle
              linarith [hj'.2.2]
            · have hge' : (j : ℝ) + 1 ≤ (j' : ℝ) := by exact_mod_cast hgt
              linarith [hj'.2.1]
          · obtain ⟨j', hj'⟩ := Set.mem_iUnion.mp hxB
            dsimp only [Bfull] at hj'
            split_ifs at hj' with hk
            · have hjEq : j' = j := hBUnique j' j x (hBSub j' ⟨k, hk⟩ hj').2 ⟨by linarith, hjHi⟩
              subst hjEq
              simp only [Bfull, hk, ↓reduceDIte]
              exact hj'
            · exact hj'.elim
        · -- Region 4: `g x ∈ (2j + 5/3, 2j + 2)` (`Uodd j` and `Ueven (j + 1)`, with `B j ⊆ Afull (j+1)`)
          have hxE1 : x ∈ E (j + 1) := by
            refine ⟨?_, ?_⟩ <;> (push_cast; linarith)
          have hxU1 : x ∈ Ueven (j + 1) := by
            refine ⟨?_, ?_⟩ <;> (push_cast; linarith)
          refine hContraEven (j + 1) hxE1 fun k hxH ↦ ?_
          rcases hxH with hxA | hxB
          · obtain ⟨j', hj'⟩ := Set.mem_iUnion.mp hxA
            have hjEq : j' = j + 1 := hAUnique j' (j + 1) k x hj'.2 hxU1
            subst hjEq; exact hj'.1
          · obtain ⟨j', hj'⟩ := Set.mem_iUnion.mp hxB
            dsimp only [Bfull] at hj'
            split_ifs at hj' with hk
            · have hjEq : j' = j := hBUnique j' j x (hBSub j' ⟨k, hk⟩ hj').2 ⟨by linarith, hjHi⟩
              subst hjEq
              exact hBRight j ⟨k, hk⟩ x hj' (by linarith)
            · exact hj'.elim

/-- **HTT Remark 7.2.3.2 (part 1, Dowker's theorem).** For any paracompact normal space `X` (in
particular any paracompact Hausdorff space), covering dimension `≤ n` (Definition `7.2.3.1`) is
equivalent to the finite-cover condition `HasFiniteCoveringDimLE X n`. -/
theorem hasCoveringDimLE_iff_hasFiniteCoveringDimLE {X : Type u} [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X] {n : ℕ} :
    HasCoveringDimLE X n ↔ HasFiniteCoveringDimLE X n := by
  refine ⟨HasCoveringDimLE.toFinite, fun hFin ↦ ?_⟩
  rw [hasCoveringDimLE_iff_exists_refinement]
  intro α U hUo hCover
  by_cases hFinAlpha : Finite α
  · have : Fintype α := Fintype.ofFinite α
    obtain ⟨V, hVo, hVCover, hVSub, hVOrder⟩ :=
      (hasFiniteCoveringDimLE_iff_fintype.{u, u}).1 hFin α U hUo hCover
    exact ⟨α, V, id, hVo, hVCover, hVSub, hVOrder⟩
  · have : Infinite α := not_finite_iff_infinite.mp hFinAlpha
    classical
    obtain ⟨φ, hφSub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hUo hCover.ge
    -- For each `r : ℕ` (`1/(r+1)`) and nonempty finite `F : Finset α`:
    let W (r : ℕ) (F : Finset α) : Set X :=
      { x | ∀ a ∈ F, ∀ b, b ∉ F → φ b x + 1 / ((r + 1 : ℕ) : ℝ) < φ a x }
    have hWOpen (r : ℕ) (F : Finset α) : IsOpen (W r F) := by
      rw [isOpen_iff_forall_mem_open]
      intro x hxW
      obtain ⟨N, hN, hFinN⟩ := φ.locallyFinite x
      obtain ⟨O, hON, hOo, hxO⟩ := mem_nhds_iff.mp hN
      let S : Finset α := hFinN.toFinset
      -- Pick some `b₀ ∉ F` (exists since `Infinite α`):
      obtain ⟨b₀, hb₀⟩ := Infinite.exists_notMem_finset F
      let N' : Set X := O ∩
        (⋂ a ∈ F, { y | 1 / ((r + 1 : ℕ) : ℝ) < φ a y }) ∩
        (⋂ a ∈ F, ⋂ b ∈ S \ F, { y | φ b y + 1 / ((r + 1 : ℕ) : ℝ) < φ a y })
      have hN'Open : IsOpen N' :=
        (hOo.inter (isOpen_biInter_finset fun a _ ↦ isOpen_lt continuous_const (φ a).continuous)).inter
          (isOpen_biInter_finset fun a _ ↦ isOpen_biInter_finset fun b _ ↦
            isOpen_lt ((φ b).continuous.add continuous_const) (φ a).continuous)
      refine ⟨N', ?_, hN'Open, ?_⟩
      · intro y ⟨⟨hyO, hyPos⟩, hyDiff⟩ a haF b hbNotF
        by_cases hbS : b ∈ S
        · exact Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hyDiff a haF) b
            (Finset.mem_sdiff.mpr ⟨hbS, hbNotF⟩)
        · have hbZero : φ b y = 0 := by
            by_contra hne
            exact hbS (hFinN.mem_toFinset.mpr ⟨y, hne, hON hyO⟩)
          have haGt : 1 / ((r + 1 : ℕ) : ℝ) < φ a y := Set.mem_iInter₂.mp hyPos a haF
          linarith
      · refine ⟨⟨hxO, Set.mem_iInter₂.mpr fun a haF ↦ ?_⟩,
          Set.mem_iInter₂.mpr fun a haF ↦ Set.mem_iInter₂.mpr fun b hb ↦
            hxW a haF b (Finset.mem_sdiff.mp hb).2⟩
        have h1 := hxW a haF b₀ hb₀
        have h2 := φ.nonneg b₀ x
        show 1 / ((r + 1 : ℕ) : ℝ) < φ a x
        linarith
    have hWSub (r : ℕ) (F : Finset α) (a : α) (haF : a ∈ F) : W r F ⊆ U a := by
      intro x hxW
      obtain ⟨b₀, hb₀⟩ := Infinite.exists_notMem_finset F
      have h1 := hxW a haF b₀ hb₀
      have h2 := φ.nonneg b₀ x
      have h3 : (0 : ℝ) < 1 / ((r + 1 : ℕ) : ℝ) := by positivity
      have haPos : 0 < φ a x := by linarith
      exact hφSub a (subset_tsupport (φ a) haPos.ne')
    have hWDisj (r k : ℕ) (F₁ F₂ : Finset α) (h1 : F₁.card = k) (h2 : F₂.card = k) (hne : F₁ ≠ F₂) :
        Disjoint (W r F₁) (W r F₂) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hNotSub : ¬ F₁ ⊆ F₂ := fun hSub ↦ hne (Finset.eq_of_subset_of_card_le hSub (by omega))
      obtain ⟨a, ha1, ha2⟩ := Finset.not_subset.mp hNotSub
      have hNotSub2 : ¬ F₂ ⊆ F₁ := fun hSub ↦ hne (Finset.eq_of_subset_of_card_le hSub (by omega)).symm
      obtain ⟨b, hb2, hb1⟩ := Finset.not_subset.mp hNotSub2
      have hlt1 := hx1 a ha1 b hb1
      have hlt2 := hx2 b hb2 a ha2
      have hPos : (0 : ℝ) < 1 / ((r + 1 : ℕ) : ℝ) := by positivity
      linarith
    -- Pack `(r, k)` into `m : ℕ` via `Nat.unpair`:
    let G (m : ℕ) : Set X :=
      ⋃ (F : Finset α) (_ : F.card = (Nat.unpair m).2 + 1), W (Nat.unpair m).1 F
    have hGo (m : ℕ) : IsOpen (G m) :=
      isOpen_iUnion fun F ↦ isOpen_iUnion fun _ ↦ hWOpen _ F
    have hGCover : (⋃ m : ℕ, G m) = Set.univ := by
      apply Set.Subset.antisymm (Set.subset_univ _)
      intro x _
      let Fx : Finset α := (φ.locallyFinite.point_finite x).toFinset
      have hFxNonempty : Fx.Nonempty := by
        by_contra hEmpty
        rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
        have hSumZero : ∑ᶠ a, φ a x = 0 := by
          apply finsum_eq_zero_of_forall_eq_zero
          intro a
          by_contra hne
          have ha : a ∈ Fx := (φ.locallyFinite.point_finite x).mem_toFinset.mpr hne
          rw [hEmpty] at ha
          exact Finset.notMem_empty a ha
        have hOne := φ.sum_eq_one (Set.mem_univ x)
        linarith
      have hPosMin : ∀ a ∈ Fx, 0 < φ a x := fun a ha ↦ by
        have hne : φ a x ≠ 0 := (φ.locallyFinite.point_finite x).mem_toFinset.mp ha
        exact lt_of_le_of_ne (φ.nonneg a x) hne.symm
      obtain ⟨aMin, haMinMem, haMinLe⟩ := Fx.exists_min_image (fun a ↦ φ a x) hFxNonempty
      obtain ⟨r, hr⟩ := exists_nat_one_div_lt (hPosMin aMin haMinMem)
      have hCardPos : 1 ≤ Fx.card := Finset.one_le_card.mpr hFxNonempty
      let m : ℕ := Nat.pair r (Fx.card - 1)
      refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨Fx, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩⟩
      · rw [Nat.unpair_pair]; omega
      · rw [Nat.unpair_pair]
        intro a haFx b hbNotFx
        have hbZero : φ b x = 0 := by
          by_contra hne
          exact hbNotFx ((φ.locallyFinite.point_finite x).mem_toFinset.mpr hne)
        have haLe : φ aMin x ≤ φ a x := haMinLe a haFx
        rw [hbZero, zero_add]
        have hr' : 1 / (((r + 1 : ℕ) : ℝ)) < φ aMin x := by
          simpa only [Nat.cast_add, Nat.cast_one] using hr
        exact lt_of_lt_of_le hr' haLe
    obtain ⟨H, hHo, hHCover, hHSub, hHOrder⟩ :=
      hasCoveringDimLE_countable_of_finite hFin G hGo hGCover
    -- Index the refinement by `β := { p : ℕ × Finset α // p.2.card = (Nat.unpair p.1).2 + 1 }`:
    let β : Type u := { p : ℕ × Finset α // p.2.card = (Nat.unpair p.1).2 + 1 }
    have hNonemptyF (b : β) : b.1.2.Nonempty :=
      Finset.card_pos.mp (by omega)
    let V (b : β) : Set X := H b.1.1 ∩ W (Nat.unpair b.1.1).1 b.1.2
    let π (b : β) : α := (hNonemptyF b).choose
    refine ⟨β, V, π, fun b ↦ (hHo b.1.1).inter (hWOpen _ _), ?_, ?_, ?_⟩
    · apply Set.Subset.antisymm (Set.subset_univ _)
      intro x _
      obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp (by rw [hHCover]; trivial : x ∈ ⋃ m, H m)
      have hxG := hHSub m hxm
      obtain ⟨F, hF⟩ := Set.mem_iUnion.mp hxG
      obtain ⟨hFCard, hxW⟩ := Set.mem_iUnion.mp hF
      exact Set.mem_iUnion.mpr ⟨⟨(m, F), hFCard⟩, hxm, hxW⟩
    · intro b x hx
      exact hWSub _ _ (π b) (hNonemptyF b).choose_spec hx.2
    · rw [hasCoverOrderLE_iff_forall_notMem] at hHOrder ⊢
      intro x f hf hMem
      have hProjInj : Function.Injective (fun i : Fin (n + 2) ↦ (f i).1.1) := by
        intro i j hij
        dsimp only at hij
        by_contra hne
        have hFne : (f i).1.2 ≠ (f j).1.2 := fun hFeq ↦
          hne (hf (Subtype.ext (Prod.ext hij hFeq)))
        have hCardEq : (f i).1.2.card = (Nat.unpair (f i).1.1).2 + 1 := (f i).2
        have hCardEq' : (f j).1.2.card = (Nat.unpair (f i).1.1).2 + 1 := by
          rw [hij]; exact (f j).2
        have hDisj := hWDisj (Nat.unpair (f i).1.1).1 ((Nat.unpair (f i).1.1).2 + 1)
          (f i).1.2 (f j).1.2 hCardEq hCardEq' hFne
        have hxi : x ∈ W (Nat.unpair (f i).1.1).1 (f i).1.2 := (hMem i).2
        have hxj : x ∈ W (Nat.unpair (f i).1.1).1 (f j).1.2 := by
          rw [hij]; exact (hMem j).2
        exact Set.disjoint_left.mp hDisj hxi hxj
      exact hHOrder x (fun i ↦ (f i).1.1) hProjInj fun i ↦ (hMem i).1

/-- Corollary for paracompact Hausdorff spaces (`T2Space` + `ParacompactSpace` implies `NormalSpace`). -/
theorem hasCoveringDimLE_iff_hasFiniteCoveringDimLE_t2 {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] {n : ℕ} :
    HasCoveringDimLE X n ↔ HasFiniteCoveringDimLE X n :=
  hasCoveringDimLE_iff_hasFiniteCoveringDimLE

/-- Helper for Stone–Čech equality: in any `NormalSpace X`, if finitely many closed subsets
`F : Fin k → Set X` have empty intersection, then their closures under `stoneCechUnit` in
`StoneCech X` also have empty intersection. -/
private theorem iInter_closure_stoneCechUnit_eq_empty {X : Type u} [TopologicalSpace X]
    [NormalSpace X] {k : ℕ} {F : Fin k → Set X}
    (hFClosed : ∀ i, IsClosed (F i)) (hEmpty : (⋂ i, F i) = ∅) :
    (⋂ i, closure (stoneCechUnit '' F i)) = ∅ := by
  have hComplCover : (⋃ i, (F i)ᶜ) = Set.univ := by
    rw [← Set.compl_iInter, hEmpty, Set.compl_empty]
  obtain ⟨G, hGCover, hGo, hGClSub⟩ := exists_iUnion_eq_closure_subset
    (fun i ↦ (hFClosed i).isOpen_compl) (fun _ ↦ Set.toFinite _) hComplCover
  have hUry : ∀ i : Fin k, ∃ f : C(X, Icc (0 : ℝ) 1),
      (∀ x ∈ F i, (f x : ℝ) = 0) ∧ (∀ x ∈ closure (G i), (f x : ℝ) = 1) := by
    intro i
    have hDisj : Disjoint (F i) (closure (G i)) :=
      Set.disjoint_left.mpr fun x hxF hxG ↦ hGClSub i hxG hxF
    obtain ⟨f, hf0, hf1, hRange⟩ :=
      exists_continuous_zero_one_of_isClosed (hFClosed i) isClosed_closure hDisj
    exact ⟨⟨fun x ↦ ⟨f x, hRange x⟩, f.continuous.subtype_mk hRange⟩,
      fun x hx ↦ hf0 hx, fun x hx ↦ hf1 hx⟩
  choose f hf0 hf1 using hUry
  let fExt (i : Fin k) : StoneCech X → Icc (0 : ℝ) 1 := stoneCechExtend (f i).continuous
  have hfExtCont (i : Fin k) : Continuous (fun z : StoneCech X ↦ (fExt i z : ℝ)) :=
    continuous_subtype_val.comp (continuous_stoneCechExtend (f i).continuous)
  let sumExt : StoneCech X → ℝ := fun z ↦ ∑ i : Fin k, (fExt i z : ℝ)
  have hSumCont : Continuous sumExt := by
    exact continuous_finsetSum Finset.univ (fun i _ ↦ hfExtCont i)
  have hSumGeOne : ∀ z : StoneCech X, (1 : ℝ) ≤ sumExt z := by
    have hClosed : IsClosed { z : StoneCech X | (1 : ℝ) ≤ sumExt z } :=
      isClosed_le continuous_const hSumCont
    have hOnImg : Set.range (stoneCechUnit (α := X)) ⊆ { z | (1 : ℝ) ≤ sumExt z } := by
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ ⋃ i, G i := by rw [hGCover]; trivial
      obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hx
      have hTerm : (1 : ℝ) = (fExt i₀ (stoneCechUnit x) : ℝ) := by
        simp only [fExt, stoneCechExtend_stoneCechUnit]
        exact (hf1 i₀ x (subset_closure hi₀)).symm
      rw [hTerm]
      exact Finset.single_le_sum (fun i _ ↦ (fExt i (stoneCechUnit x)).2.1) (Finset.mem_univ i₀)
    intro z
    have hUniv : Set.univ ⊆ { z : StoneCech X | (1 : ℝ) ≤ sumExt z } := by
      rw [← denseRange_stoneCechUnit.closure_eq]
      exact closure_minimal hOnImg hClosed
    exact hUniv (Set.mem_univ z)
  apply Set.eq_empty_of_forall_notMem
  intro z hz
  have hEachZero : ∀ i : Fin k, (fExt i z : ℝ) = 0 := fun i ↦ by
    have hZ : IsClosed { w : StoneCech X | (fExt i w : ℝ) = 0 } :=
      isClosed_eq (hfExtCont i) continuous_const
    have hSub : stoneCechUnit '' F i ⊆ { w | (fExt i w : ℝ) = 0 } := by
      rintro _ ⟨x, hxF, rfl⟩
      simp only [Set.mem_ofPred_eq, fExt, stoneCechExtend_stoneCechUnit]
      exact hf0 i x hxF
    exact closure_minimal hSub hZ (Set.mem_iInter.mp hz i)
  have hSumZero : sumExt z = 0 := Finset.sum_eq_zero fun i _ ↦ hEachZero i
  linarith [hSumGeOne z]

/-- Helper (finite closed-cover thickening in any `NormalSpace`): given a finite closed cover
`K : Fin m → Set Y` refined into open sets `U : Fin m → Set Y` with `HasCoverOrderLE K n`, there
exist open sets `O : Fin m → Set Y` with `K i ⊆ O i ⊆ U i` and `HasCoverOrderLE O n`. -/
private theorem exists_open_thickening_of_closed_cover {Y : Type u} [TopologicalSpace Y]
    [NormalSpace Y] {m n : ℕ} {K U : Fin m → Set Y}
    (hKClosed : ∀ i, IsClosed (K i)) (hUo : ∀ i, IsOpen (U i))
    (hKU : ∀ i, K i ⊆ U i) (hOrder : HasCoverOrderLE K n) :
    ∃ O : Fin m → Set Y, (∀ i, IsOpen (O i)) ∧ (∀ i, K i ⊆ O i) ∧ (∀ i, O i ⊆ U i) ∧
      HasCoverOrderLE O n := by
  -- Thicken indices `< r` to closed neighborhoods `closure (O i)` by induction on `r ≤ m`:
  suffices hStep : ∀ r ≤ m, ∃ (O : Fin m → Set Y),
      (∀ i, i.1 < r → IsOpen (O i) ∧ K i ⊆ O i ∧ closure (O i) ⊆ U i) ∧
      (∀ i, r ≤ i.1 → O i = K i) ∧
      HasCoverOrderLE (fun i ↦ if i.1 < r then closure (O i) else K i) n by
    obtain ⟨O, hO, _, hOrderCl⟩ := hStep m le_rfl
    refine ⟨O, fun i ↦ (hO i i.2).1, fun i ↦ (hO i i.2).2.1,
      fun i ↦ subset_closure.trans (hO i i.2).2.2, ?_⟩
    refine hOrderCl.subset fun i ↦ ?_
    simp only [i.2, ↓reduceIte]
    exact subset_closure
  intro r hr
  induction r with
  | zero =>
    refine ⟨K, fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ _ ↦ rfl, ?_⟩
    simpa only [Nat.not_lt_zero, ↓reduceIte] using hOrder
  | succ r ih =>
    obtain ⟨O, hO, hOeq, hOrd⟩ := ih (Nat.le_of_succ_le hr)
    let L (i : Fin m) : Set Y := if i.1 < r then closure (O i) else K i
    have hLClosed (i : Fin m) : IsClosed (L i) := by
      dsimp only [L]; split_ifs; exact isClosed_closure; exact hKClosed i
    let idx : Fin m := ⟨r, hr⟩
    -- Bad set `B`: union of all `(n + 1)`-fold intersections of `L` disjoint from `K idx`
    -- (and not using `idx`):
    let BadTuples : Set (Fin (n + 1) → Fin m) :=
      { g | Function.Injective g ∧ (∀ j, g j ≠ idx) ∧
          Disjoint (K idx) (⋂ j : Fin (n + 1), L (g j)) }
    let B : Set Y := ⋃ g ∈ BadTuples, ⋂ j : Fin (n + 1), L (g j)
    have hBClosed : IsClosed B :=
      (Set.toFinite BadTuples).isClosed_biUnion fun g _ ↦ isClosed_iInter fun j ↦ hLClosed (g j)
    have hKSub : K idx ⊆ U idx ∩ Bᶜ := by
      refine Set.subset_inter (hKU idx) ?_
      intro x hxK hxB
      obtain ⟨g, hgBad, hxg⟩ := Set.mem_iUnion₂.mp hxB
      exact Set.disjoint_left.mp hgBad.2.2 hxK hxg
    obtain ⟨W, hWo, hKW, hWClSub⟩ := normal_exists_closure_subset (hKClosed idx)
      ((hUo idx).inter hBClosed.isOpen_compl) hKSub
    let O' (i : Fin m) : Set Y := if i = idx then W else O i
    refine ⟨O', ?_, ?_, ?_⟩
    · intro i hi
      by_cases hEq : i = idx
      · subst hEq
        simp only [O', ↓reduceIte]
        exact ⟨hWo, hKW, hWClSub.trans Set.inter_subset_left⟩
      · have hLt : i.1 < r := lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) fun h ↦ hEq (Fin.ext h)
        simp only [O', hEq, ↓reduceIte]
        exact hO i hLt
    · intro i hi
      have hne : i ≠ idx := fun h ↦ by subst h; exact Nat.not_succ_le_self r hi
      simp only [O', hne, ↓reduceIte]
      exact hOeq i (Nat.le_of_succ_le hi)
    · rw [hasCoverOrderLE_iff_forall_notMem]
      intro x f hf hMem
      by_cases hHit : ∃ j₀ : Fin (n + 2), f j₀ = idx
      · obtain ⟨j₀, hj₀⟩ := hHit
        let g : Fin (n + 1) → Fin m := fun j ↦ f (j₀.succAbove j)
        have hgInj : Function.Injective g := hf.comp (Fin.succAbove_right_injective)
        have hgNe : ∀ j, g j ≠ idx := fun j hEq ↦
          Fin.succAbove_ne j₀ j (hf (hEq.trans hj₀.symm))
        have hgDisj : Disjoint (K idx) (⋂ j : Fin (n + 1), L (g j)) := by
          rw [Set.disjoint_left]
          intro y hyK hyg
          refine hasCoverOrderLE_iff_forall_notMem.1 hOrd y f hf fun j ↦ ?_
          by_cases hjj₀ : j = j₀
          · subst hjj₀
            rw [hj₀]
            simpa only [L, idx, lt_irrefl, ↓reduceIte] using hyK
          · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjj₀
            exact Set.mem_iInter.mp hyg j'
        have hxW : x ∈ closure W := by
          have h := hMem j₀
          rw [hj₀] at h
          have hlt : idx.1 < r + 1 := Nat.lt_succ_self r
          simpa only [hlt, ↓reduceIte, O'] using h
        have hxNotB : x ∉ B := (hWClSub hxW).2
        refine hxNotB (Set.mem_iUnion₂.mpr ⟨g, ⟨hgInj, hgNe, hgDisj⟩, Set.mem_iInter.mpr fun j ↦ ?_⟩)
        have h := hMem (j₀.succAbove j)
        have hNe : g j ≠ idx := hgNe j
        have hNeVal : (g j).1 ≠ r := fun hv ↦ hNe (Fin.ext hv)
        by_cases hlt : (g j).1 < r
        · have hlt' : (g j).1 < r + 1 := Nat.lt_succ_of_lt hlt
          simpa only [L, g, hlt, hlt', ↓reduceIte, O', hNe] using h
        · have hlt' : ¬ (g j).1 < r + 1 := by omega
          simpa only [L, g, hlt, hlt', ↓reduceIte] using h
      · push Not at hHit
        refine hasCoverOrderLE_iff_forall_notMem.1 hOrd x f hf fun j ↦ ?_
        have h := hMem j
        have hNe : f j ≠ idx := hHit j
        have hNeVal : (f j).1 ≠ r := fun hv ↦ hNe (Fin.ext hv)
        by_cases hlt : (f j).1 < r
        · have hlt' : (f j).1 < r + 1 := Nat.lt_succ_of_lt hlt
          simpa only [L, hlt, hlt', ↓reduceIte, O', hNe] using h
        · have hlt' : ¬ (f j).1 < r + 1 := by omega
          simpa only [L, hlt, hlt', ↓reduceIte] using h

/-- **HTT Remark 7.2.3.2 (part 2, Stone–Čech compactification).** For every normal topological
space `X`, the finite-cover dimension of `X` coincides with the finite-cover dimension of its
Stone–Čech compactification `StoneCech X`. -/
theorem hasFiniteCoveringDimLE_iff_stoneCech {X : Type u} [TopologicalSpace X] [NormalSpace X]
    {n : ℕ} :
    HasFiniteCoveringDimLE X n ↔ HasFiniteCoveringDimLE (StoneCech X) n := by
  constructor
  · intro hFin m U hUo hCover
    -- Shrink `{U i}` on compact Hausdorff (hence normal) `StoneCech X`:
    obtain ⟨W, hWCover, hWo, hWClSub⟩ := exists_iUnion_eq_closure_subset hUo
      (fun _ ↦ Set.toFinite _) hCover
    obtain ⟨V, hVo, hVCover, hVSub, hVOrder⟩ :=
      hFin m (fun i ↦ stoneCechUnit ⁻¹' W i)
        (fun i ↦ (hWo i).preimage continuous_stoneCechUnit)
        (by rw [← Set.preimage_iUnion, hWCover, Set.preimage_univ])
    obtain ⟨V', hV'Cover, _, hV'ClSub⟩ := exists_iUnion_eq_closure_subset hVo
      (fun _ ↦ Set.toFinite _) hVCover
    let F (i : Fin m) : Set X := closure (V' i)
    let K (i : Fin m) : Set (StoneCech X) := closure (stoneCechUnit '' F i)
    have hKCover : (⋃ i, K i) = Set.univ := by
      apply Set.Subset.antisymm (Set.subset_univ _)
      have hSub : Set.range (stoneCechUnit (α := X)) ⊆ ⋃ i, K i := by
        rintro _ ⟨x, rfl⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (by rw [hV'Cover]; trivial : x ∈ ⋃ i, V' i)
        exact Set.mem_iUnion.mpr ⟨i, subset_closure ⟨x, subset_closure hi, rfl⟩⟩
      rw [← denseRange_stoneCechUnit.closure_eq]
      exact closure_minimal hSub (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
    have hKU : ∀ i, K i ⊆ U i := fun i ↦ by
      have hImgSub : stoneCechUnit '' F i ⊆ closure (W i) := by
        rintro _ ⟨x, hxF, rfl⟩
        exact subset_closure (hVSub i (hV'ClSub i hxF))
      exact (closure_minimal hImgSub isClosed_closure).trans (hWClSub i)
    have hKOrder : HasCoverOrderLE K n := by
      intro f hf
      have hFEmpty : (⋂ j : Fin (n + 2), F (f j)) = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro x hx
        have hxV : x ∈ ⋂ j, V (f j) := Set.mem_iInter.mpr fun j ↦
          hV'ClSub (f j) (Set.mem_iInter.mp hx j)
        rw [hVOrder f hf] at hxV
        exact hxV
      exact iInter_closure_stoneCechUnit_eq_empty (fun _ ↦ isClosed_closure) hFEmpty
    obtain ⟨O, hOo, hKO, hOU, hOOrder⟩ :=
      exists_open_thickening_of_closed_cover (fun _ ↦ isClosed_closure) hUo hKU hKOrder
    refine ⟨O, hOo, ?_, hOU, hOOrder⟩
    apply Set.Subset.antisymm (Set.subset_univ _)
    rw [← hKCover]
    exact Set.iUnion_mono hKO
  · intro hBeta m U hUo hCover
    obtain ⟨V, hVCover, _, hVClSub⟩ := exists_iUnion_eq_closure_subset hUo
      (fun _ ↦ Set.toFinite _) hCover
    let W (i : Fin m) : Set (StoneCech X) := (closure (stoneCechUnit '' (U i)ᶜ))ᶜ
    have hWo (i : Fin m) : IsOpen (W i) := isClosed_closure.isOpen_compl
    have hWCover : (⋃ i, W i) = Set.univ := by
      apply Set.Subset.antisymm (Set.subset_univ _)
      have hSub : ∀ i, closure (stoneCechUnit '' closure (V i)) ⊆ W i := fun i ↦ by
        have hPair : (⋂ j : Fin 2, (if j = 0 then closure (V i) else (U i)ᶜ)) = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          intro x hx
          have h0 : x ∈ closure (V i) := by simpa using Set.mem_iInter.mp hx 0
          have h1 : x ∈ (U i)ᶜ := by simpa using Set.mem_iInter.mp hx 1
          exact h1 (hVClSub i h0)
        have hBetaEmpty := iInter_closure_stoneCechUnit_eq_empty
          (F := fun j : Fin 2 ↦ if j = 0 then closure (V i) else (U i)ᶜ)
          (fun j ↦ by split_ifs; exact isClosed_closure; exact (hUo i).isClosed_compl) hPair
        intro z hzCl hzBad
        have hzInter : z ∈ ⋂ j : Fin 2, closure (stoneCechUnit ''
            (if j = 0 then closure (V i) else (U i)ᶜ)) := by
          refine Set.mem_iInter.mpr fun j ↦ ?_
          fin_cases j
          · simpa using hzCl
          · simpa using hzBad
        rw [hBetaEmpty] at hzInter
        exact hzInter
      have hImgCover : Set.range (stoneCechUnit (α := X)) ⊆
          ⋃ i, closure (stoneCechUnit '' closure (V i)) := by
        rintro _ ⟨x, rfl⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (by rw [hVCover]; trivial : x ∈ ⋃ i, V i)
        exact Set.mem_iUnion.mpr ⟨i, subset_closure ⟨x, subset_closure hi, rfl⟩⟩
      calc
        Set.univ = closure (Set.range (stoneCechUnit (α := X))) :=
          denseRange_stoneCechUnit.closure_eq.symm
        _ ⊆ ⋃ i, closure (stoneCechUnit '' closure (V i)) :=
          closure_minimal hImgCover (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
        _ ⊆ ⋃ i, W i := Set.iUnion_mono hSub
    obtain ⟨O, hOo, hOCover, hOW, hOOrder⟩ := hBeta m W hWo hWCover
    refine ⟨fun i ↦ stoneCechUnit ⁻¹' O i, fun i ↦ (hOo i).preimage continuous_stoneCechUnit,
      by rw [← Set.preimage_iUnion, hOCover, Set.preimage_univ], ?_,
      hOOrder.preimage stoneCechUnit⟩
    intro i x hx
    have hxW : stoneCechUnit x ∈ W i := hOW i hx
    by_contra hxNotU
    exact hxW (subset_closure ⟨x, hxNotU, rfl⟩)

/-- **HTT Remark 7.2.3.2 (combined form).** For any normal topological space `X`,
`HasFiniteCoveringDimLE X n ↔ HasCoveringDimLE (StoneCech X) n`. -/
theorem hasFiniteCoveringDimLE_iff_coveringDim_stoneCech {X : Type u} [TopologicalSpace X]
    [NormalSpace X] {n : ℕ} :
    HasFiniteCoveringDimLE X n ↔ HasCoveringDimLE (StoneCech X) n :=
  hasFiniteCoveringDimLE_iff_stoneCech.trans
    ⟨HasCoveringDimLE.of_compactSpace, HasCoveringDimLE.toFinite⟩

/-! ### Section 3: Intersection-cover refinement lemma (HTT Lemma 7.2.3.5) -/

open Classical in
/-- **HTT Lemma 7.2.3.5 (unconditional disjunction form).** Let `X` be a paracompact normal (in
particular paracompact Hausdorff) space, `k : ℕ`, `{U α}` an open covering of `X`, and for every
`(k + 1)`-element subset `A₀ : Finset A`, `{V A₀ β}` an open covering of `⋂ α ∈ A₀, U α`. Then
there exists an open covering `{W α̃}` of `X` (indexed by `α̃ = X`) and a projection `π : X → A`
such that:
1. `W x ⊆ U (π x)` for every `x : X`;
2. for every `(k + 1)`-tuple `f : Fin (k + 1) → X` whose projections `π ∘ f` are pairwise distinct
   (forming `A₀ = Finset.univ.image (π ∘ f)` of cardinality `k + 1`), either `⋂ i, W (f i) = ∅` or
   there exists `β : B ⟨A₀, _⟩` such that `⋂ i, W (f i) ⊆ V ⟨A₀, _⟩ β`. -/
theorem exists_refinement_of_inter_covers {X : Type u} [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X] {A : Type v} {k : ℕ}
    (U : A → Set X) (hUo : ∀ a, IsOpen (U a)) (hUCover : (⋃ a, U a) = Set.univ)
    (B : { A₀ : Finset A // A₀.card = k + 1 } → Type w)
    (V : ∀ A₀, B A₀ → Set X)
    (hVo : ∀ A₀ β, IsOpen (V A₀ β))
    (hVCover : ∀ A₀, (⋂ a ∈ A₀.1, U a) ⊆ ⋃ β, V A₀ β) :
    ∃ (W : X → Set X) (π : X → A),
      (∀ x, IsOpen (W x)) ∧ (⋃ x, W x) = Set.univ ∧
      (∀ x, W x ⊆ U (π x)) ∧
      (∀ (f : Fin (k + 1) → X) (hf : Function.Injective (π ∘ f)),
        let A₀ : { S : Finset A // S.card = k + 1 } :=
          ⟨Finset.univ.image (π ∘ f), by
            rw [Finset.card_image_of_injective _ hf, Finset.card_fin]⟩
        (⋂ i : Fin (k + 1), W (f i)) = ∅ ∨
          ∃ β : B A₀, (⋂ i : Fin (k + 1), W (f i)) ⊆ V A₀ β) := by
  classical
  -- Step 1: Take a locally finite precise open refinement `U₁` of `U`, then shrink `U₁` to `U'`
  -- with `closure (U' a) ⊆ U₁ a ⊆ U a`:
  obtain ⟨U₁, hU₁o, hU₁Cover, hU₁LF, hU₁Sub⟩ := precise_refinement U hUo hUCover
  obtain ⟨U', hU'Cover, hU'o, hU'ClSub⟩ :=
    exists_iUnion_eq_closure_subset hU₁o hU₁LF.point_finite hU₁Cover
  have hU'LF : LocallyFinite (fun a ↦ closure (U' a)) :=
    (hU₁LF.subset fun a ↦ subset_closure.trans (hU'ClSub a)).closure
  have hClSubU : ∀ a, closure (U' a) ⊆ U a := fun a ↦ (hU'ClSub a).trans (hU₁Sub a)
  -- Step 2: For each `x : X`, `F x := { a | x ∈ closure (U' a) }` is finite; pick `π x` with
  -- `x ∈ U' (π x)`, and form `O x := (⋃ a ∉ F x, closure (U' a))ᶜ` (open by local finiteness).
  have hPickU' : ∀ x : X, ∃ a : A, x ∈ U' a := fun x ↦
    Set.mem_iUnion.mp (by rw [hU'Cover]; trivial)
  choose π hπ using hPickU'
  let F (x : X) : Finset A := (hU'LF.point_finite x).toFinset
  have hMemF (x : X) (a : A) : a ∈ F x ↔ x ∈ closure (U' a) :=
    (hU'LF.point_finite x).mem_toFinset
  let O (x : X) : Set X := (⋃ (a : A) (_ : a ∉ F x), closure (U' a))ᶜ
  have hOo (x : X) : IsOpen (O x) := by
    rw [isOpen_compl_iff]
    have hLF' : LocallyFinite fun a : { a : A // a ∉ F x } ↦ closure (U' a.1) :=
      hU'LF.comp_injective Subtype.val_injective
    have hEq : (⋃ (a : A) (_ : a ∉ F x), closure (U' a)) =
        ⋃ a : { a : A // a ∉ F x }, closure (U' a.1) := by
      ext y; simp
    rw [hEq]
    exact hLF'.isClosed_iUnion fun _ ↦ isClosed_closure
  have hxO (x : X) : x ∈ O x := by
    simp only [O, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro a ha hxCl
    exact ha ((hMemF x a).2 hxCl)
  -- Step 3: For each `x : X` and every `(k + 1)`-element subset `A₀ ⊆ F x`, pick `β` with `x ∈ V A₀ β`:
  let Subsets (x : X) : Finset (Finset A) := (F x).powersetCard (k + 1)
  have hPickV (x : X) (S : Finset A) (hS : S ∈ Subsets x) :
      ∃ β : B ⟨S, (Finset.mem_powersetCard.mp hS).2⟩,
        x ∈ V ⟨S, (Finset.mem_powersetCard.mp hS).2⟩ β := by
    have hSub : S ⊆ F x := (Finset.mem_powersetCard.mp hS).1
    have hxInter : x ∈ ⋂ a ∈ S, U a := Set.mem_iInter₂.mpr fun a haS ↦
      hClSubU a ((hMemF x a).1 (hSub haS))
    exact Set.mem_iUnion.mp (hVCover ⟨S, (Finset.mem_powersetCard.mp hS).2⟩ hxInter)
  let W (x : X) : Set X :=
    U' (π x) ∩ O x ∩
      ⋂ (S : Finset A) (hS : S ∈ Subsets x),
        V ⟨S, (Finset.mem_powersetCard.mp hS).2⟩ (hPickV x S hS).choose
  refine ⟨W, π, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ((hU'o (π x)).inter (hOo x)).inter ?_
    have hEq : (⋂ (S : Finset A) (hS : S ∈ Subsets x),
          V ⟨S, (Finset.mem_powersetCard.mp hS).2⟩ (hPickV x S hS).choose) =
        ⋂ S : Subsets x, V ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩ (hPickV x S.1 S.2).choose := by
      ext y; simp
    rw [hEq]
    exact isOpen_iInter_of_finite fun S ↦ hVo _ _
  · apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    refine Set.mem_iUnion.mpr ⟨x, ⟨hπ x, hxO x⟩, Set.mem_iInter₂.mpr fun S hS ↦ ?_⟩
    exact (hPickV x S hS).choose_spec
  · intro x y hy
    exact hClSubU (π x) (subset_closure hy.1.1)
  · intro f hf
    let A₀ : { S : Finset A // S.card = k + 1 } :=
      ⟨Finset.univ.image (π ∘ f), by
        rw [Finset.card_image_of_injective _ hf, Finset.card_fin]⟩
    by_cases hEmpty : (⋂ i : Fin (k + 1), W (f i)) = ∅
    · exact Or.inl hEmpty
    · right
      obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
      let x₀ : X := f 0
      -- Show `A₀.1 ⊆ F x₀`:
      have hA₀Sub : A₀.1 ⊆ F x₀ := by
        intro a haA₀
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp haA₀
        have hyi : y ∈ W (f i) := Set.mem_iInter.mp hy i
        have hyCl : y ∈ closure (U' (π (f i))) := subset_closure hyi.1.1
        have hyO₀ : y ∈ O x₀ := (Set.mem_iInter.mp hy 0).1.2
        by_contra hNotMem
        exact hyO₀ (Set.mem_iUnion.mpr ⟨π (f i), Set.mem_iUnion.mpr ⟨hNotMem, hyCl⟩⟩)
      have hA₀Mem : A₀.1 ∈ Subsets x₀ := Finset.mem_powersetCard.mpr ⟨hA₀Sub, A₀.2⟩
      refine ⟨(hPickV x₀ A₀.1 hA₀Mem).choose, fun z hz ↦ ?_⟩
      have hz₀ : z ∈ W x₀ := Set.mem_iInter.mp hz 0
      exact Set.mem_iInter₂.mp hz₀.2 A₀.1 hA₀Mem

open Classical in
/-- **HTT Lemma 7.2.3.5 (literal existential form when every `B A₀` is nonempty).**
When every cover index set `B A₀` is nonempty (for example, covering empty intersections by `{∅}`),
clause (2) holds unconditionally without an empty-intersection disjunct. -/
theorem exists_refinement_of_inter_covers_nonempty {X : Type u} [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X] {A : Type v} {k : ℕ}
    (U : A → Set X) (hUo : ∀ a, IsOpen (U a)) (hUCover : (⋃ a, U a) = Set.univ)
    (B : { A₀ : Finset A // A₀.card = k + 1 } → Type w)
    (hBNonempty : ∀ A₀, Nonempty (B A₀))
    (V : ∀ A₀, B A₀ → Set X)
    (hVo : ∀ A₀ β, IsOpen (V A₀ β))
    (hVCover : ∀ A₀, (⋂ a ∈ A₀.1, U a) ⊆ ⋃ β, V A₀ β) :
    ∃ (W : X → Set X) (π : X → A),
      (∀ x, IsOpen (W x)) ∧ (⋃ x, W x) = Set.univ ∧
      (∀ x, W x ⊆ U (π x)) ∧
      (∀ (f : Fin (k + 1) → X) (hf : Function.Injective (π ∘ f)),
        let A₀ : { S : Finset A // S.card = k + 1 } :=
          ⟨Finset.univ.image (π ∘ f), by
            rw [Finset.card_image_of_injective _ hf, Finset.card_fin]⟩
        ∃ β : B A₀, (⋂ i : Fin (k + 1), W (f i)) ⊆ V A₀ β) := by
  obtain ⟨W, π, hWo, hWCover, hWSub, hInter⟩ :=
    exists_refinement_of_inter_covers U hUo hUCover B V hVo hVCover
  refine ⟨W, π, hWo, hWCover, hWSub, fun f hf ↦ ?_⟩
  rcases hInter f hf with hEmpty | hEx
  · let A₀ : { S : Finset A // S.card = k + 1 } :=
      ⟨Finset.univ.image (π ∘ f), by
        rw [Finset.card_image_of_injective _ hf, Finset.card_fin]⟩
    exact ⟨(hBNonempty A₀).some, by rw [hEmpty]; exact Set.empty_subset _⟩
  · exact hEx

end

end HigherToposTheory
