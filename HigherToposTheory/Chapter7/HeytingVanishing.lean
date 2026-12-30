module

public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.HomotopyCartesianSquares
public import HigherToposTheory.Chapter7.HeytingDimension
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.Topology.Sets.Opens

import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Strong `k`-Connectivity and the Heyting-Dimension Vanishing Theorem (HTT §7.2.4)

Formalization of HTT §7.2.4 (`7.2.4.8`, `7.2.4.9`, `7.2.4.11`, `7.2.4.12`, `7.2.4.13`, `7.2.4.14`,
`7.2.4.15`, `7.2.4.16`, `7.2.4.17`; April 9, 2017,
[PDF pp. 762–766](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=762),
printed pp. 744–748):

- **Definition `7.2.4.8`**: `IsStronglyConnectiveIn V F k` (strong `k`-connectivity of a sheaf `F`
  of Kan complexes on a compact open subset `V ⊆ X` of a Heyting space `X`, controlled by the
  integer Heyting dimension bound `HasHeytingDimLTInt (closure ((↑) '' K)) (m - k)`), together with
  the global specialization `IsStronglyConnective F k` on `X`.
- **Remark `7.2.4.9`**: Ambient-space dependence (`sierpinskiTwo_strongConnectivity_depends_on_ambient`),
  showing on `SierpinskiTwo` that the constant sheaf `S⁰` on the compact open singleton `{1}` is
  strongly `0`-connective inside `{1}` itself but not inside `SierpinskiTwo`.
- **Remark `7.2.4.11`**: Comparison between strong `k`-connectivity and local `k`-connectivity
  (`IsLocallyKanConnective`): every strongly `k`-connective sheaf is locally `k`-connective
  (`IsStronglyConnectiveIn.isLocallyKanConnective`), and on a Heyting space of Heyting dimension
  `≤ n`, every locally `k`-connective sheaf is strongly `(k - n)`-connective
  (`IsLocallyKanConnective.isStronglyConnectiveIn_sub`).
- **Lemma `7.2.4.12`**: Extension across any monomorphism `i : A ⟶ B` of finite simplicial sets of
  dimension `≤ m` (`IsStronglyConnectiveIn.extend_mono_finite`), with the sharp Heyting dimension
  bound `< m - k` (correcting the off-by-1 typo `< m - 1 - k` in the April 9, 2017 PDF p. 763,
  printed p. 745; see Hub erratum `#3013`, with explicit counterexample in
  `Examples/HeytingVanishing.lean`).
- **Lemma `7.2.4.13`**: Stability of sheaves of Kan complexes and strong connectivity under taking
  the relative fiber `fiberSheaf F η = ∗ ×_{F^{∂Δ^m}} F^{Δ^m}`: `fiberSheaf_isHeytingKanSheaf` and
  `IsStronglyConnectiveIn.fiberSheaf_sub`.
- **Theorem `7.2.4.14`**: Equivalence of (1) global relative extension up to homotopy relative to
  `∂Δ^m`, (2) global absolute extension, and (3) strong `k`-connectivity for sheaves of Kan
  complexes on a compact open subset `W ⊆ X` of a finite-dimensional Heyting space `X`
  (`isStronglyConnectiveIn_tfae`, and the global version `isStronglyConnective_tfae`).
- **Corollary `7.2.4.15`**: Pushforward along a spectral map `π : X → Y` between finite-dimensional
  Heyting spaces preserving cocompact-closed dimension bounds preserves strong `k`-connectivity
  (`pushforwardSheaf_isStronglyConnective`).
- **Corollary `7.2.4.16`**: Global sections `F(⊤)` of a strongly `k`-connective sheaf on a
  finite-dimensional Heyting space are `k`-connective (`isKanConnective_globalSections`).
- **Corollary `7.2.4.17`**: For an `n`-connective sheaf `F` on a Heyting space `X` of Heyting
  dimension `≤ n`, the restriction map `π₀(F(⊤)) → π₀(F(U))` is surjective for every compact open
  `U ⊆ X`, and in particular `F(⊤)` is nonempty (`mapπ₀_globalSections_surjective_of_locallyConnective`,
  `nonempty_globalSections_of_locallyConnective`).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open TopologicalSpace Topology
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Cocompact closed subsets and integer Heyting dimension bounds -/

/-- A subset `K ⊆ U` is *cocompact closed in `U`* if `K ⊆ U` and `U \ K` is compact open. -/
@[expose]
def IsCocompactClosedIn {X : Type u} [TopologicalSpace X] (U K : Set X) : Prop :=
  K ⊆ U ∧ IsOpen (U \ K) ∧ IsCompact (U \ K)

theorem IsCocompactClosedIn.subset {X : Type u} [TopologicalSpace X] {U K : Set X}
    (h : IsCocompactClosedIn U K) : K ⊆ U := h.1

theorem IsCocompactClosedIn.isOpen_diff {X : Type u} [TopologicalSpace X] {U K : Set X}
    (h : IsCocompactClosedIn U K) : IsOpen (U \ K) := h.2.1

theorem IsCocompactClosedIn.isCompact_diff {X : Type u} [TopologicalSpace X] {U K : Set X}
    (h : IsCocompactClosedIn U K) : IsCompact (U \ K) := h.2.2

theorem isCocompactClosedIn_empty {X : Type u} [TopologicalSpace X] {U : Set X}
    (hUo : IsOpen U) (hUc : IsCompact U) : IsCocompactClosedIn U ∅ := by
  refine ⟨Set.empty_subset U, ?_, ?_⟩ <;> simpa only [Set.sdiff_empty]

theorem isCocompactClosedIn_self {X : Type u} [TopologicalSpace X] (U : Set X) :
    IsCocompactClosedIn U U := by
  refine ⟨Set.Subset.rfl, ?_, ?_⟩ <;> simp only [Set.sdiff_self, isOpen_empty, isCompact_empty]

theorem isCocompactClosedIn_univ_iff {X : Type u} [TopologicalSpace X] {K : Set X} :
    IsCocompactClosedIn (Set.univ : Set X) K ↔ IsCocompactClosed K := by
  simp only [IsCocompactClosedIn, IsCocompactClosed, Set.subset_univ, true_and,
    ← Set.compl_eq_univ_sdiff]

/-- If `K` is cocompact closed in `U`, then `closure K ∩ U = K`. -/
theorem IsCocompactClosedIn.closure_inter_eq {X : Type u} [TopologicalSpace X] {U K : Set X}
    (hK : IsCocompactClosedIn U K) : closure K ∩ U = K := by
  apply Set.Subset.antisymm _ (Set.subset_inter subset_closure hK.1)
  intro x ⟨hxCl, hxU⟩
  by_contra hxK
  obtain ⟨y, hyDiff, hyK⟩ := mem_closure_iff.mp hxCl (U \ K) hK.2.1 ⟨hxU, hxK⟩
  exact hyDiff.2 hyK

/-- In a Heyting space `X`, the closure of a cocompact closed subset `K` of a compact open `U` is
cocompact closed in `X`. -/
theorem IsCocompactClosedIn.isCocompactClosed_closure {X : Type u} [TopologicalSpace X]
    [hX : IsHeytingSpace X] {U K : Set X} (hUo : IsOpen U) (hUc : IsCompact U)
    (hK : IsCocompactClosedIn U K) : IsCocompactClosed (closure K) := by
  have hEq : (closure K)ᶜ = interior ((U \ K) ∪ Uᶜ) := by
    rw [← interior_compl]
    congr 1
    ext x
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]
    by_cases hxU : x ∈ U
    · simp [hxU]
    · simp only [hxU, false_and, not_false_eq_true, or_true, iff_true]
      exact fun hxK ↦ hxU (hK.1 hxK)
  rw [IsCocompactClosed, hEq]
  exact ⟨isOpen_interior, hX.isCompact_interior_union_compl hK.2.1 hK.2.2 hUo hUc⟩

/-- Intersecting a cocompact closed subset of a Heyting space with a compact open `U` gives a
cocompact closed subset of `U`. -/
theorem IsCocompactClosed.inter_compactOpen {X : Type u} [TopologicalSpace X]
    [hX : IsHeytingSpace X] {U L : Set X} (hUo : IsOpen U) (hUc : IsCompact U)
    (hL : IsCocompactClosed L) : IsCocompactClosedIn U (L ∩ U) := by
  have hDiff : U \ (L ∩ U) = U ∩ Lᶜ := by
    ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  refine ⟨Set.inter_subset_right, ?_, ?_⟩
  · rw [hDiff]; exact hUo.inter hL.1
  · rw [hDiff]; exact hX.isCompact_inter_of_isOpen hUo hUc hL.1 hL.2

/-- Binary union of cocompact closed subsets of a compact open `U` is cocompact closed in `U`. -/
theorem IsCocompactClosedIn.union {X : Type u} [TopologicalSpace X] [hX : IsHeytingSpace X]
    {U K₁ K₂ : Set X} (hK₁ : IsCocompactClosedIn U K₁) (hK₂ : IsCocompactClosedIn U K₂) :
    IsCocompactClosedIn U (K₁ ∪ K₂) := by
  have hDiff : U \ (K₁ ∪ K₂) = (U \ K₁) ∩ (U \ K₂) := by
    ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]; tauto
  refine ⟨Set.union_subset hK₁.1 hK₂.1, ?_, ?_⟩
  · rw [hDiff]; exact hK₁.2.1.inter hK₂.2.1
  · rw [hDiff]; exact hX.isCompact_inter_of_isOpen hK₁.2.1 hK₁.2.2 hK₂.2.1 hK₂.2.2

/-- Finite union of cocompact closed subsets of a compact open `U` is cocompact closed in `U`. -/
theorem isCocompactClosedIn_iUnion_of_finite {X : Type u} [TopologicalSpace X]
    [IsHeytingSpace X] {ι : Type*} [Fintype ι] {U : Set X} (hUo : IsOpen U) (hUc : IsCompact U)
    {K : ι → Set X} (hK : ∀ i, IsCocompactClosedIn U (K i)) :
    IsCocompactClosedIn U (⋃ i, K i) := by
  classical
  suffices ∀ s : Finset ι, IsCocompactClosedIn U (⋃ i ∈ s, K i) by
    simpa only [Finset.mem_univ, Set.iUnion_true] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] using
      isCocompactClosedIn_empty hUo hUc
  | @insert a t _ ih =>
    simpa only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left] using (hK a).union ih

/-- A cocompact closed subset `K` of `U` in a Heyting space satisfies that `closure K \ K` is
cocompact closed in `X`. -/
theorem IsCocompactClosedIn.isCocompactClosed_closure_diff {X : Type u} [TopologicalSpace X]
    [IsHeytingSpace X] {U K : Set X} (hUo : IsOpen U) (hUc : IsCompact U)
    (hK : IsCocompactClosedIn U K) : IsCocompactClosed (closure K \ K) := by
  have hCl : IsCocompactClosed (closure K) := hK.isCocompactClosed_closure hUo hUc
  have hCompl : (closure K \ K)ᶜ = (closure K)ᶜ ∪ U := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_union]
    constructor
    · intro h
      by_cases hxCl : x ∈ closure K
      · right
        have hxK : x ∈ K := by by_contra hxK; exact h ⟨hxCl, hxK⟩
        exact hK.1 hxK
      · exact Or.inl hxCl
    · rintro (hxNotCl | hxU) ⟨hxCl, hxNotK⟩
      · exact hxNotCl hxCl
      · exact hxNotK (hK.closure_inter_eq ▸ ⟨hxCl, hxU⟩)
  rw [IsCocompactClosed, hCompl]
  exact ⟨hCl.1.union hUo, hCl.2.union hUc⟩

/-- Integer Heyting dimension bound `dim(X) < d` for `d : ℤ`:
- for `d ≤ 0`, `X` is empty (`HasHeytingDimLE X ⊥`);
- for `d = r + 1 > 0`, `X` has Heyting dimension `≤ r` (`HasHeytingDimLE X (r : Ordinal)`). -/
@[expose]
def HasHeytingDimLTInt (X : Type u) [TopologicalSpace X] (d : ℤ) : Prop :=
  HasHeytingDimLE X (if 0 < d then (((d - 1).toNat : ℕ) : Ordinal.{u}) else ⊥)

theorem hasHeytingDimLTInt_of_nonpos {X : Type u} [TopologicalSpace X] {d : ℤ} (hd : d ≤ 0) :
    HasHeytingDimLTInt X d ↔ IsEmpty X := by
  unfold HasHeytingDimLTInt
  rw [ite_eq_right (fun h ↦ absurd h (not_lt.mpr hd)), hasHeytingDimLE_bot_iff]

theorem hasHeytingDimLTInt_nat_succ {X : Type u} [TopologicalSpace X] (n : ℕ) :
    HasHeytingDimLTInt X ((n : ℤ) + 1) ↔ HasHeytingDimLE X (n : Ordinal.{u}) := by
  unfold HasHeytingDimLTInt
  have hpos : (0 : ℤ) < (n : ℤ) + 1 := by omega
  simp only [hpos, ↓reduceIte, add_sub_cancel_right, Int.toNat_natCast]

theorem HasHeytingDimLTInt.mono {X : Type u} [TopologicalSpace X] {d₁ d₂ : ℤ}
    (h : HasHeytingDimLTInt X d₁) (hle : d₁ ≤ d₂) : HasHeytingDimLTInt X d₂ := by
  unfold HasHeytingDimLTInt at h ⊢
  refine h.mono ?_
  split_ifs with h₁ h₂
  · exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
  · omega
  · exact bot_le
  · exact le_rfl

theorem hasHeytingDimLTInt_of_isEmpty (X : Type u) [TopologicalSpace X] [IsEmpty X] (d : ℤ) :
    HasHeytingDimLTInt X d :=
  hasHeytingDimLE_of_isEmpty X _

theorem HasHeytingDimLTInt.of_homeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {d : ℤ} (h : HasHeytingDimLTInt X d) (e : X ≃ₜ Y) : HasHeytingDimLTInt Y d :=
  HasHeytingDimLE.of_homeomorph h e

theorem HasHeytingDimLTInt.of_cocompactClosed {X : Type u} [TopologicalSpace X] [IsHeytingSpace X]
    {d : ℤ} (hX : HasHeytingDimLTInt X d) {K : Set X} (hK : IsCocompactClosed K) :
    HasHeytingDimLTInt K d :=
  HasHeytingDimLE.of_cocompactClosed hX hK

/-- If `K₁ ⊆ K₂` are both cocompact closed in a Heyting space `X` and `HasHeytingDimLTInt K₂ d`,
then `HasHeytingDimLTInt K₁ d`. -/
theorem HasHeytingDimLTInt.of_cocompactClosed_subset {X : Type u} [TopologicalSpace X]
    [IsHeytingSpace X] {d : ℤ} {K₁ K₂ : Set X} (hK₁ : IsCocompactClosed K₁)
    (hK₂ : IsCocompactClosed K₂) (hSub : K₁ ⊆ K₂) (hDim : HasHeytingDimLTInt K₂ d) :
    HasHeytingDimLTInt K₁ d := by
  have : IsHeytingSpace K₂ := IsHeytingSpace.of_cocompactClosed hK₂
  let S : Set K₂ := (↑) ⁻¹' K₁
  have hS : IsCocompactClosed S := by
    refine ⟨hK₁.1.preimage continuous_subtype_val, ?_⟩
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have hEq : ((↑) '' Sᶜ : Set X) = K₁ᶜ ∩ K₂ := by
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_preimage, Set.mem_inter_iff,
        Subtype.exists, exists_and_right, exists_eq_right, S]
      tauto
    rw [hEq]
    exact hK₁.2.inter_right hK₂.isClosed
  have hDimS : HasHeytingDimLTInt S d := hDim.of_cocompactClosed hS
  let e : S ≃ₜ K₁ :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, hSub x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by
        simp only [continuous_induced_rng, Function.comp_def]
        exact continuous_subtype_val.comp continuous_subtype_val
      continuous_invFun := by
        simp only [continuous_induced_rng, Function.comp_def]
        exact continuous_subtype_val }
  exact hDimS.of_homeomorph e

/-- Finite union of cocompact closed subsets of integer Heyting dimension `< d` has integer Heyting
dimension `< d`. -/
theorem HasHeytingDimLTInt.of_finite_iUnion_cocompactClosed {X : Type u} [TopologicalSpace X]
    [hX : IsHeytingSpace X] {ι : Type*} [Fintype ι] {d : ℤ} {K : ι → Set X}
    (hK : ∀ i, IsCocompactClosed (K i)) (hDim : ∀ i, HasHeytingDimLTInt (K i) d) :
    IsCocompactClosed (⋃ i, K i) ∧ HasHeytingDimLTInt (⋃ i, K i : Set X) d := by
  have hCocomp : IsCocompactClosed (⋃ i, K i) := by
    have hEq := (isCocompactClosedIn_univ_iff (K := ⋃ i, K i)).mp
      (isCocompactClosedIn_iUnion_of_finite isOpen_univ isCompact_univ
        (fun i ↦ isCocompactClosedIn_univ_iff.mpr (hK i)))
    exact hEq
  refine ⟨hCocomp, ?_⟩
  have : IsHeytingSpace (⋃ i, K i : Set X) := IsHeytingSpace.of_cocompactClosed hCocomp
  let Ki : ι → Set (⋃ i, K i : Set X) := fun i ↦ (↑) ⁻¹' K i
  have hKiCocomp : ∀ i, IsCocompactClosed (Ki i) := fun i ↦ by
    refine ⟨(hK i).1.preimage continuous_subtype_val, ?_⟩
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have hEq : ((↑) '' (Ki i)ᶜ : Set X) = (K i)ᶜ ∩ (⋃ j, K j) := by
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_preimage, Set.mem_inter_iff,
        Subtype.exists, exists_and_right, exists_eq_right, Ki]
      tauto
    rw [hEq]
    exact (hK i).2.inter_right hCocomp.isClosed
  have hCover : (⋃ i, Ki i) = Set.univ := by
    ext ⟨x, hx⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true, Ki]
    exact Set.mem_iUnion.mp hx
  have hDimKi : ∀ i, HasHeytingDimLTInt (Ki i) d := fun i ↦ by
    let e : K i ≃ₜ Ki i :=
      { toFun := fun x ↦ ⟨⟨x.1, Set.mem_iUnion.mpr ⟨i, x.2⟩⟩, x.2⟩
        invFun := fun x ↦ ⟨x.1.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by
          simp only [continuous_induced_rng, Function.comp_def]
          exact continuous_subtype_val
        continuous_invFun := by
          simp only [continuous_induced_rng, Function.comp_def]
          exact continuous_subtype_val.comp continuous_subtype_val }
    exact (hDim i).of_homeomorph e
  exact HasHeytingDimLE.of_finite_iUnion_cocompactClosed hKiCocomp hCover hDimKi

/-- **Dimension drop for `closure K \ K`** (key topological step in HTT Theorem `7.2.4.14`):
if `K` is cocompact closed in a compact open `U` of a Heyting space `X` and `closure K` has integer
Heyting dimension `< d + 1`, then `closure K \ K` is cocompact closed in `X` of integer Heyting
dimension `< d`. -/
theorem IsCocompactClosedIn.hasHeytingDimLTInt_closure_diff {X : Type u} [TopologicalSpace X]
    [IsHeytingSpace X] {U K : Set X} (hUo : IsOpen U) (hUc : IsCompact U)
    (hK : IsCocompactClosedIn U K) {d : ℤ} (hDim : HasHeytingDimLTInt (closure K) (d + 1)) :
    HasHeytingDimLTInt (closure K \ K : Set X) d := by
  by_cases hd : 0 < d + 1
  · let r : ℕ := d.toNat
    have hr : (r : ℤ) + 1 = d + 1 := by omega
    rw [← hr, hasHeytingDimLTInt_nat_succ] at hDim
    rw [hasHeytingDimLE_coe_iff] at hDim
    let W : Set (closure K) := (↑) ⁻¹' U
    have hWo : IsOpen W := hUo.preimage continuous_subtype_val
    have hWc : IsCompact W := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have hEq : ((↑) '' W : Set X) = closure K ∩ U := by
        ext x
        simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists,
          exists_and_right, exists_eq_right, W]
        tauto
      rw [hEq]
      exact hUc.inter_left isClosed_closure
    obtain ⟨γ, hγ, hDimFr⟩ := hDim W hWo hWc
    have hFrEq : frontier W = (↑) ⁻¹' (closure K \ K) := by
      ext ⟨x, hxCl⟩
      simp only [frontier, Set.mem_sdiff, hWo.interior_eq, Set.mem_preimage, W]
      constructor
      · rintro ⟨_, hxNotU⟩
        exact ⟨hxCl, fun hxK ↦ hxNotU (hK.1 hxK)⟩
      · rintro ⟨_, hxNotK⟩
        refine ⟨?_, fun hxU ↦ hxNotK (hK.closure_inter_eq ▸ ⟨hxCl, hxU⟩)⟩
        rw [mem_closure_iff]
        intro O hOo hxO
        rw [isOpen_induced_iff] at hOo
        obtain ⟨O', hO'o, rfl⟩ := hOo
        obtain ⟨y, hyO', hyK⟩ := mem_closure_iff.mp hxCl O' hO'o hxO
        exact ⟨⟨y, subset_closure hyK⟩, hyO', hK.1 hyK⟩
    let e : frontier W ≃ₜ (closure K \ K : Set X) :=
      { toFun := fun z ↦ ⟨z.1.1, by
          have hz : z.1 ∈ (↑) ⁻¹' (closure K \ K) := hFrEq ▸ z.2
          exact hz⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, by
          rw [hFrEq]
          exact y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by
          simp only [continuous_induced_rng, Function.comp_def]
          exact continuous_subtype_val.comp continuous_subtype_val
        continuous_invFun := by
          simp only [continuous_induced_rng, Function.comp_def]
          exact continuous_subtype_val }
    have hDimDiff : HasHeytingDimLE (closure K \ K : Set X) γ := hDimFr.of_homeomorph e
    rcases hr_cases : r with _ | r'
    · have hd0 : d = 0 := by omega
      subst hd0
      have hBot : γ = ⊥ := by
        cases γ with
        | bot => rfl
        | coe δ =>
          rw [hr_cases] at hγ
          exact absurd (WithBot.coe_lt_coe.mp hγ) (not_lt.mpr zero_le)
      subst hBot
      rw [hasHeytingDimLTInt_of_nonpos le_rfl]
      exact (hasHeytingDimLE_bot_iff _).1 hDimDiff
    · have hdr : d = (r' : ℤ) + 1 := by omega
      rw [hdr, hasHeytingDimLTInt_nat_succ]
      refine hDimDiff.mono ?_
      cases γ with
      | bot => exact bot_le
      | coe δ =>
        rw [WithBot.coe_le_coe]
        rw [hr_cases] at hγ
        have hlt : δ < (r' : Ordinal.{u}) + 1 := by
          simpa only [Nat.cast_succ] using WithBot.coe_lt_coe.mp hγ
        exact Order.le_of_lt_add_one hlt
  · have hEmpty : IsEmpty (closure K) :=
      (hasHeytingDimLTInt_of_nonpos (not_lt.mp hd)).1 hDim
    have : IsEmpty (closure K \ K : Set X) := ⟨fun x ↦ hEmpty.false ⟨x.1, x.2.1⟩⟩
    exact hasHeytingDimLTInt_of_isEmpty _ d

/-! ### Section 2: Kan-complex, function-space, and homotopy-pullback helpers -/

/-- Helper: every weakly contractible Kan complex has a simplicial homotopy inverse for
`stdSimplex.isTerminalObj₀.from X`. -/
private theorem hasSimplicialHomotopyInverse_to_point_of_isWeaklyContractible
    {X : SSet.{v}} [X.KanComplex] (hX : IsWeaklyContractible X) :
    HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from X) := by
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan (stdSimplex.isTerminalObj₀.from X)).1
    ((isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map X).1 hX)

/-- Helper: if `stdSimplex.isTerminalObj₀.from X` has a simplicial homotopy inverse, then `X` is
weakly contractible. -/
private theorem isWeaklyContractible_of_hasSimplicialHomotopyInverse_to_point
    {X : SSet.{v}} (h : HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from X)) :
    IsWeaklyContractible X :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse h

/-- Every map from a boundary `∂Δ[m]` into a weakly contractible Kan complex extends to `Δ[m]`. -/
theorem exists_extension_boundary_of_isWeaklyContractible {X : SSet.{v}} [X.KanComplex]
    (hX : IsWeaklyContractible X) (m : ℕ) (ζ : (∂Δ[m] : SSet.{v}) ⟶ X) :
    ∃ η : (Δ[m] : SSet.{v}) ⟶ X, (boundary m).ι ≫ η = ζ := by
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let p : X ⟶ (Δ[0] : SSet.{v}) := stdSimplex.isTerminalObj₀.from X
  have hpFib : Fibration p := by
    let e := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
    have hpEq : p = terminal.from X ≫ e.hom := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hpEq]
    have : Fibration (terminal.from X) := inferInstance
    have : Fibration e.hom := inferInstance
    infer_instance
  obtain ⟨u, ⟨H⟩, ⟨K⟩⟩ := hasSimplicialHomotopyInverse_to_point_of_isWeaklyContractible hX
  have hTriv : (MorphismProperty.monomorphisms SSet.{v}).rlp p :=
    rlp_monomorphisms_of_fibration_of_homotopyInverse p u H K
  have hLift : HasLiftingProperty (boundary m).ι p :=
    hTriv (boundary m).ι (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq ζ (boundary m).ι p (stdSimplex.isTerminalObj₀.from Δ[m]) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨l⟩ := (hLift.sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_left⟩

/-- A weakly contractible Kan complex is nonempty. -/
theorem nonempty_obj0_of_isWeaklyContractible {X : SSet.{v}} [X.KanComplex]
    (hX : IsWeaklyContractible X) : Nonempty (X _⦋0⦌) := by
  obtain ⟨u, _, _⟩ := hasSimplicialHomotopyInverse_to_point_of_isWeaklyContractible hX
  exact ⟨SSet.yonedaEquiv u⟩

/-- Constructor for a simplicial homotopy `SSet.Homotopy f g` from a cylinder map `H : A ⊗ Δ[1] ⟶ B`
with transparent `.h` field. -/
private def mkHomotopy {A B : SSet.{v}} {f g : A ⟶ B}
    (H : A ⊗ (Δ[1] : SSet.{v}) ⟶ B) (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = g) :
    SSet.Homotopy f g where
  h := H
  h₀ := h₀
  h₁ := h₁
  rel := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, _⟩
    exact x.2.elim

/-- Helper: `yonedaEquiv` on `stdSimplex.δ i ≫ σ` computes the `i`-th face `X.δ i (yonedaEquiv σ)`. -/
private theorem yonedaEquiv_delta_comp {X : SSet.{v}} {n : ℕ} (i : Fin (n + 2))
    (σ : (Δ[n + 1] : SSet.{v}) ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.δ i ≫ σ) = X.δ i (SSet.yonedaEquiv σ) := by
  rw [SSet.yonedaEquiv_comp]
  have h1 : SSet.yonedaEquiv (stdSimplex.δ i) =
      (Δ[n + 1] : SSet.{v}).map (SimplexCategory.δ i).op (stdSimplex.objMk .id) := by
    apply stdSimplex.objEquiv.injective
    rfl
  rw [h1]
  exact NatTrans.naturality_apply σ (SimplexCategory.δ i).op (stdSimplex.objMk .id)

/-- The evaluation `Δ[0] ⊗ Δ[1] ≅ Δ[1]` identifying edges with simplicial homotopies of vertices. -/
private def edge_of_homotopy_point {X : SSet.{v}} {x y : (Δ[0] : SSet.{v}) ⟶ X}
    (H : SSet.Homotopy x y) :
    X.Edge (SSet.yonedaEquiv x) (SSet.yonedaEquiv y) := by
  let e : (Δ[1] : SSet.{v}) ⟶ X :=
    CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1]) ≫ H.h
  have hSrc : stdSimplex.δ (1 : Fin 2) ≫ e = x := by
    have hl : stdSimplex.δ (1 : Fin 2) ≫
        CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1]) = SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.ι₀_fst]
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, SSet.ι₀_snd,
          stdSimplex.δ_one_eq_const]
    rw [← Category.assoc, hl, H.h₀]
  have hTgt : stdSimplex.δ (0 : Fin 2) ≫ e = y := by
    have hl : stdSimplex.δ (0 : Fin 2) ≫
        CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1]) = SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.ι₁_fst]
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id, SSet.ι₁_snd,
          stdSimplex.δ_zero_eq_const]
    rw [← Category.assoc, hl, H.h₁]
  refine SSet.Edge.mk (SSet.yonedaEquiv e) ?_ ?_
  · rw [← yonedaEquiv_delta_comp, hSrc]
  · rw [← yonedaEquiv_delta_comp, hTgt]

/-- Conversely, an edge between two vertices of `X` gives a simplicial homotopy between the
corresponding maps `Δ[0] ⟶ X`. -/
private def homotopy_point_of_edge {X : SSet.{v}} {x y : X _⦋0⦌} (e : X.Edge x y) :
    SSet.Homotopy (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y) := by
  let σ : (Δ[1] : SSet.{v}) ⟶ X := SSet.yonedaEquiv.symm e.edge
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ σ = SSet.yonedaEquiv.symm x := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_delta_comp]
    simpa only [σ, Equiv.apply_symm_apply] using e.src_eq
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ σ = SSet.yonedaEquiv.symm y := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_delta_comp]
    simpa only [σ, Equiv.apply_symm_apply] using e.tgt_eq
  refine simplicialHomotopyOfCylinder (CartesianMonoidalCategory.snd Δ[0] Δ[1] ≫ σ) ?_ ?_
  · rw [← Category.assoc, SSet.ι₀_snd, ← stdSimplex.δ_one_eq_const, h₀]
  · rw [← Category.assoc, SSet.ι₁_snd, ← stdSimplex.δ_zero_eq_const, h₁]

/-- Two vertices of a Kan complex lie in the same `π₀`-component if and only if they are connected
by a single `1`-simplex (edge). -/
theorem piZero_mk_eq_iff_nonempty_edge {X : SSet.{v}} [X.KanComplex] (x y : X _⦋0⦌) :
    SSet.π₀.mk x = SSet.π₀.mk y ↔ Nonempty (X.Edge x y) := by
  constructor
  · intro h
    rw [SSet.π₀.mk_eq_mk_iff] at h
    have hClass : KanHomotopyCategory.classOf
        (X := ⟨Δ[0], kanComplex_standardPoint⟩) (Y := ⟨X, inferInstance⟩)
        (SSet.yonedaEquiv.symm x) =
      KanHomotopyCategory.classOf
        (X := ⟨Δ[0], kanComplex_standardPoint⟩) (Y := ⟨X, inferInstance⟩)
        (SSet.yonedaEquiv.symm y) := by
      induction h with
      | rel a b hab =>
        obtain ⟨e⟩ := hab
        exact (KanHomotopyCategory.classOf_eq_iff_homotopy _ _).2 ⟨homotopy_point_of_edge e⟩
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    obtain ⟨H⟩ := (KanHomotopyCategory.classOf_eq_iff_homotopy _ _).1 hClass
    exact ⟨by simpa only [Equiv.apply_symm_apply] using edge_of_homotopy_point H⟩
  · rintro ⟨e⟩
    exact SSet.π₀.sound e

/-- Gluing vertices across a homotopy Cartesian square of Kan complexes: if `a ∈ A₀` and `b ∈ B₀`
map to the same connected component in `S`, then there exists `p ∈ P₀` whose image in `A` lies in
the same connected component as `a`. -/
theorem exists_vertex_sameComponent_of_isHomotopyCartesian
    {P A B S : SSet.{v}} [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]
    {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}
    (hHC : IsHomotopyCartesian fst snd f g)
    (a : (Δ[0] : SSet.{v}) ⟶ A) (b : (Δ[0] : SSet.{v}) ⟶ B)
    (hSame : SSet.π₀.mk (SSet.yonedaEquiv (a ≫ f)) = SSet.π₀.mk (SSet.yonedaEquiv (b ≫ g))) :
    ∃ p : (Δ[0] : SSet.{v}) ⟶ P,
      SSet.π₀.mk (SSet.yonedaEquiv (p ≫ fst)) = SSet.π₀.mk (SSet.yonedaEquiv a) := by
  obtain ⟨R⟩ := KanFibrationReplacement.nonempty f
  have : R.obj.KanComplex := R.kanComplex_obj
  have : (pullback R.p g).KanComplex := by
    have : Fibration (pullback.snd R.p g) := kanFibration_pullback_snd R.p g
    exact isFibrant_of_fibration (pullback.snd R.p g)
  have hGap : HasSimplicialHomotopyInverse (R.gap hHC.toCommSq) :=
    hHC.hasSimplicialHomotopyInverse_gap R
  obtain ⟨e⟩ := (piZero_mk_eq_iff_nonempty_edge _ _).1 hSame
  have Hγ : SSet.Homotopy (a ≫ f) (b ≫ g) := by
    simpa only [Equiv.symm_apply_apply] using homotopy_point_of_edge e
  let sqLift : CommSq (a ≫ R.i) SSet.ι₀ R.p Hγ.h :=
    ⟨by rw [Category.assoc, R.fac, Hγ.h₀]⟩
  have hAnod : SSet.anodyneExtensions (SSet.ι₀ (X := (Δ[0] : SSet.{v}))) := by
    let e0 : (Δ[0] : SSet.{v}) ≅ (Δ[0] : SSet.{v}) ⊗ (Δ[0] : SSet.{v}) :=
      { hom := CartesianMonoidalCategory.lift (𝟙 Δ[0]) (𝟙 Δ[0])
        inv := CartesianMonoidalCategory.fst _ _
        hom_inv_id := CartesianMonoidalCategory.lift_fst _ _
        inv_hom_id := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
    have hComp : e0.hom ≫ ((Δ[0] : SSet.{v}) ◁ stdSimplex.δ (1 : Fin 2)) = SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [e0, SSet.ι₀_fst]
      · simp [e0, SSet.ι₀_snd, stdSimplex.δ_one_eq_const]
    have hHorn : SSet.anodyneExtensions (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) := by
      have hEq : (horn.{v} 1 0 : (Δ[1] : SSet.{v}).Subcomplex) = stdSimplex.face {1}ᶜ := by
        rw [horn_eq_iSup]
        apply le_antisymm
        · refine iSup_le fun j ↦ ?_
          have hj1 : j.1 = 1 := by
            have := j.2
            fin_cases j; simp_all
          rw [hj1]
        · exact le_iSup (fun j : ({0}ᶜ : Set (Fin 2)) ↦ stdSimplex.face {j.1}ᶜ) ⟨1, by decide⟩
      let eH : (Δ[0] : SSet.{v}) ≅ (horn.{v} 1 0 : SSet.{v}) :=
        (stdSimplex.faceSingletonComplIso (1 : Fin 2)) ≪≫ Subcomplex.eqToIso hEq.symm
      have hFac : eH.hom ≫ (horn.{v} 1 0).ι = stdSimplex.δ (1 : Fin 2) := by
        dsimp only [eH]
        rw [Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
        exact stdSimplex.faceSingletonComplIso_hom_ι (1 : Fin 2)
      have : IsIso eH.hom := eH.isIso_hom
      rw [← hFac]
      exact (HomotopicalAlgebra.fibrations SSet.{v}).llp.comp_mem _ _
        (MorphismProperty.llp_of_isIso _ _) (SSet.anodyneExtensions.horn_ι (n := 1) (0 : Fin 2))
    have : IsIso e0.hom := e0.isIso_hom
    rw [← hComp]
    exact (HomotopicalAlgebra.fibrations SSet.{v}).llp.comp_mem _ _
      (MorphismProperty.llp_of_isIso _ _) (hHorn.whiskerLeft (Δ[0] : SSet.{v}))
  have hLift := hAnod R.p ((HomotopicalAlgebra.fibration_iff _).1 (inferInstance : Fibration R.p))
  obtain ⟨fill⟩ := (hLift.sq_hasLift sqLift).exists_lift
  let a' : (Δ[0] : SSet.{v}) ⟶ R.obj := SSet.ι₁ ≫ fill.l
  have ha'p : a' ≫ R.p = b ≫ g := by
    dsimp only [a']
    rw [Category.assoc, fill.fac_right, Hγ.h₁]
  have hHomA : SSet.Homotopy (a ≫ R.i) a' :=
    simplicialHomotopyOfCylinder fill.l fill.fac_left rfl
  let q : (Δ[0] : SSet.{v}) ⟶ pullback R.p g := pullback.lift a' b ha'p
  obtain ⟨r, _, ⟨Kgap⟩⟩ := hGap
  let p : (Δ[0] : SSet.{v}) ⟶ P := q ≫ r
  let Pt : KanHomotopyCategory.{v} := ⟨Δ[0], kanComplex_standardPoint⟩
  let Ah : KanHomotopyCategory.{v} := ⟨A, inferInstance⟩
  let Rh : KanHomotopyCategory.{v} := ⟨R.obj, inferInstance⟩
  let Pbh : KanHomotopyCategory.{v} := ⟨pullback R.p g, inferInstance⟩
  have hIsoI : IsIso (KanHomotopyCategory.classOf (X := Ah) (Y := Rh) R.i) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      R.hasSimplicialHomotopyInverse
  have hGapClass : KanHomotopyCategory.classOf (X := Pt) (Y := Pbh) (q ≫ r ≫ R.gap hHC.toCommSq) =
      KanHomotopyCategory.classOf (X := Pt) (Y := Pbh) q := by
    refine (KanHomotopyCategory.classOf_eq_iff_homotopy _ _).2 ?_
    obtain ⟨H₁⟩ := KanHomotopyCategory.homotopy_precomp q Kgap
    simpa only [Category.assoc, Category.comp_id] using ⟨H₁⟩
  have hRClass : KanHomotopyCategory.classOf (X := Pt) (Y := Rh) (p ≫ fst ≫ R.i) =
      KanHomotopyCategory.classOf (X := Pt) (Y := Rh) (a ≫ R.i) := by
    have h1 : p ≫ fst ≫ R.i = (q ≫ r ≫ R.gap hHC.toCommSq) ≫ pullback.fst R.p g := by
      simp [p, Category.assoc]
    rw [h1, KanHomotopyCategory.classOf_comp (Y := Pbh), hGapClass,
      ← KanHomotopyCategory.classOf_comp (Y := Pbh), pullback.lift_fst]
    exact ((KanHomotopyCategory.classOf_eq_iff_homotopy _ _).2 ⟨hHomA⟩).symm
  have hAClass : KanHomotopyCategory.classOf (X := Pt) (Y := Ah) (p ≫ fst) =
      KanHomotopyCategory.classOf (X := Pt) (Y := Ah) a := by
    rw [← Category.assoc p fst R.i, KanHomotopyCategory.classOf_comp (Y := Ah),
      KanHomotopyCategory.classOf_comp (Y := Ah)] at hRClass
    exact (cancel_mono (KanHomotopyCategory.classOf (X := Ah) (Y := Rh) R.i)).1 hRClass
  obtain ⟨Hfin⟩ := (KanHomotopyCategory.classOf_eq_iff_homotopy _ _).1 hAClass
  exact ⟨p, SSet.π₀.sound (edge_of_homotopy_point Hfin)⟩

/-- Helper: postcomposition on `functionSpaceDiagramPoint`. -/
private theorem functionSpaceDiagramPoint_post {A Y Z : SSet.{v}} (ζ : A ⟶ Y) (f : Y ⟶ Z) :
    functionSpaceDiagramPoint ζ ≫ (ihom A).map f = functionSpaceDiagramPoint (ζ ≫ f) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change ((ihom A).map f).app (op ⦋0⦌) (SSet.yonedaEquiv (functionSpaceDiagramPoint ζ)) =
    SSet.yonedaEquiv (functionSpaceDiagramPoint (ζ ≫ f))
  simp only [functionSpaceDiagramPoint, Equiv.apply_symm_apply]
  exact functionSpaceVertexEquiv_post ζ f

/-- Helper: precomposition on `functionSpaceDiagramPoint`. -/
private theorem functionSpaceDiagramPoint_pre' {A B Y : SSet.{v}} (i : A ⟶ B) (g : B ⟶ Y) :
    functionSpaceDiagramPoint g ≫ (pre i).app Y = functionSpaceDiagramPoint (i ≫ g) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change ((pre i).app Y).app (op ⦋0⦌) (SSet.yonedaEquiv (functionSpaceDiagramPoint g)) =
    SSet.yonedaEquiv (functionSpaceDiagramPoint (i ≫ g))
  simp only [functionSpaceDiagramPoint, Equiv.apply_symm_apply]
  exact functionSpaceVertexEquiv_pre i g

/-- Relative fiber space `∗ ×_{Y^A} Y^B` over a fixed diagram `ζ : A ⟶ Y` along a monomorphism
`i : A ⟶ B`. -/
abbrev relFiber {A B Y : SSet.{v}} (i : A ⟶ B) (ζ : A ⟶ Y) : SSet.{v} :=
  pullback ((pre i).app Y) (functionSpaceDiagramPoint ζ)

/-- Functorial action of `relFiber i` on a morphism `f : Y ⟶ Z`. -/
@[expose]
def relFiberMap {A B Y Z : SSet.{v}} (i : A ⟶ B) (ζ : A ⟶ Y) (f : Y ⟶ Z) :
    relFiber i ζ ⟶ relFiber i (ζ ≫ f) :=
  pullback.lift
    (pullback.fst _ _ ≫ (ihom B).map f)
    (pullback.snd _ _)
    (by
      rw [Category.assoc, (pre i).naturality f, ← Category.assoc, pullback.condition,
        Category.assoc, functionSpaceDiagramPoint_post])

@[reassoc (attr := simp)]
theorem relFiberMap_fst {A B Y Z : SSet.{v}} (i : A ⟶ B) (ζ : A ⟶ Y) (f : Y ⟶ Z) :
    relFiberMap i ζ f ≫ pullback.fst ((pre i).app Z) (functionSpaceDiagramPoint (ζ ≫ f)) =
      pullback.fst ((pre i).app Y) (functionSpaceDiagramPoint ζ) ≫ (ihom B).map f :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem relFiberMap_snd {A B Y Z : SSet.{v}} (i : A ⟶ B) (ζ : A ⟶ Y) (f : Y ⟶ Z) :
    relFiberMap i ζ f ≫ pullback.snd ((pre i).app Z) (functionSpaceDiagramPoint (ζ ≫ f)) =
      pullback.snd ((pre i).app Y) (functionSpaceDiagramPoint ζ) :=
  pullback.lift_snd _ _ _

private theorem eqToHom_relFiber_fst {A B Y : SSet.{v}} (i : A ⟶ B) {ζ₁ ζ₂ : A ⟶ Y}
    (h : ζ₁ = ζ₂) (hp : relFiber i ζ₁ = relFiber i ζ₂ := congrArg (relFiber i) h) :
    eqToHom hp ≫ pullback.fst ((pre i).app Y) (functionSpaceDiagramPoint ζ₂) =
      pullback.fst ((pre i).app Y) (functionSpaceDiagramPoint ζ₁) := by
  subst h; simp

@[simp]
theorem relFiberMap_id {A B Y : SSet.{v}} (i : A ⟶ B) (ζ : A ⟶ Y) :
    relFiberMap i ζ (𝟙 Y) = eqToHom (by rw [Category.comp_id]) := by
  apply pullback.hom_ext
  · rw [relFiberMap_fst, CategoryTheory.Functor.map_id, Category.comp_id,
      eqToHom_relFiber_fst i (Category.comp_id ζ).symm]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

@[simp]
theorem relFiberMap_comp {A B Y Z W : SSet.{v}} (i : A ⟶ B) (ζ : A ⟶ Y)
    (f : Y ⟶ Z) (g : Z ⟶ W) :
    relFiberMap i ζ (f ≫ g) =
      relFiberMap i ζ f ≫ relFiberMap i (ζ ≫ f) g ≫ eqToHom (by rw [Category.assoc]) := by
  apply pullback.hom_ext
  · rw [relFiberMap_fst, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc,
      eqToHom_relFiber_fst i (Category.assoc ζ f g), relFiberMap_fst, relFiberMap_fst_assoc]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- `relFiber i ζ` is a Kan complex whenever `i` is a monomorphism and `Y` is a Kan complex. -/
theorem kanComplex_relFiber {A B Y : SSet.{v}} (i : A ⟶ B) [Mono i] [Y.KanComplex]
    (ζ : A ⟶ Y) : (relFiber i ζ).KanComplex := by
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  have : Fibration ((pre i).app Y) := inferInstance
  have : Fibration (pullback.snd ((pre i).app Y) (functionSpaceDiagramPoint ζ)) :=
    kanFibration_pullback_snd ((pre i).app Y) (functionSpaceDiagramPoint ζ)
  exact isFibrant_of_fibration (pullback.snd _ _)

/-- `relFiberMap i ζ f` is a simplicial homotopy equivalence whenever `f` is one between Kan
complexes. -/
theorem hasSimplicialHomotopyInverse_relFiberMap {A B Y Z : SSet.{v}} (i : A ⟶ B) [Mono i]
    [Y.KanComplex] [Z.KanComplex] (ζ : A ⟶ Y) (f : Y ⟶ Z)
    (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse (relFiberMap i ζ f) := by
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  have : Fibration ((pre i).app Y) := inferInstance
  have : Fibration ((pre i).app Z) := inferInstance
  have hpt : 𝟙 (Δ[0] : SSet.{v}) ≫ functionSpaceDiagramPoint (ζ ≫ f) =
      functionSpaceDiagramPoint ζ ≫ (ihom A).map f := by
    rw [Category.id_comp, functionSpaceDiagramPoint_post]
  have hMap : relFiberMap i ζ f =
      pullback.map ((pre i).app Y) (functionSpaceDiagramPoint ζ)
        ((pre i).app Z) (functionSpaceDiagramPoint (ζ ≫ f))
        ((ihom B).map f) (𝟙 Δ[0]) ((ihom A).map f)
        ((pre i).naturality f).symm hpt.symm := by
    apply pullback.hom_ext <;> simp [relFiberMap]
  rw [hMap]
  exact hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    (𝟙 Δ[0]) ((ihom B).map f) ((ihom A).map f) hpt ((pre i).naturality f).symm
    (hasSimplicialHomotopyInverse_of_isIso (𝟙 Δ[0]))
    (hasSimplicialHomotopyInverse_ihom_map B hf)
    (hasSimplicialHomotopyInverse_ihom_map A hf)

/-- `relFiberMap i ζ p` is a Kan fibration whenever `i` is a monomorphism and `p` is a Kan
fibration between Kan complexes. -/
theorem fibration_relFiberMap {A B Y Z : SSet.{v}} (i : A ⟶ B) [Mono i]
    [Y.KanComplex] [Z.KanComplex] (ζ : A ⟶ Y) (p : Y ⟶ Z) [Fibration p] :
    Fibration (relFiberMap i ζ p) := by
  let q : MonoidalClosed.internalHom.PullbackObjObj i p :=
    Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  have hqFib : Fibration q.π := SSet.fibration_pullbackObjObjπ q
  let qπ : (ihom B).obj Y ⟶ q.pt := q.π
  have hq_fst : qπ ≫ q.fst = (pre i).app Y := q.π_fst
  have hq_snd : qπ ≫ q.snd = (ihom B).map p := q.π_snd
  let k : relFiber i (ζ ≫ p) ⟶ q.pt :=
    q.isPullback.lift
      (pullback.snd ((pre i).app Z) (functionSpaceDiagramPoint (ζ ≫ p)) ≫
        functionSpaceDiagramPoint ζ)
      (pullback.fst ((pre i).app Z) (functionSpaceDiagramPoint (ζ ≫ p)))
      (by
        change (pullback.snd _ _ ≫ functionSpaceDiagramPoint ζ) ≫ (ihom A).map p =
          pullback.fst _ _ ≫ (pre i).app Z
        rw [Category.assoc, functionSpaceDiagramPoint_post, ← pullback.condition])
  have hPb : IsPullback (pullback.fst ((pre i).app Y) (functionSpaceDiagramPoint ζ))
      (relFiberMap i ζ p) qπ k := by
    have hk₁ : k ≫ q.fst =
        pullback.snd ((pre i).app Z) (functionSpaceDiagramPoint (ζ ≫ p)) ≫
          functionSpaceDiagramPoint ζ :=
      q.isPullback.lift_fst _ _ _
    have hk₂ : k ≫ q.snd = pullback.fst ((pre i).app Z) (functionSpaceDiagramPoint (ζ ≫ p)) :=
      q.isPullback.lift_snd _ _ _
    have hBot : IsPullback k (pullback.snd ((pre i).app Z) (functionSpaceDiagramPoint (ζ ≫ p)))
        q.fst (functionSpaceDiagramPoint ζ) := by
      apply IsPullback.of_right _ hk₁ q.isPullback.flip
      rw [hk₂]
      change IsPullback (pullback.fst ((pre i).app Z) (functionSpaceDiagramPoint (ζ ≫ p)))
        (pullback.snd ((pre i).app Z) (functionSpaceDiagramPoint (ζ ≫ p)))
        ((pre i).app Z) (functionSpaceDiagramPoint ζ ≫ (ihom A).map p)
      rw [functionSpaceDiagramPoint_post]
      exact IsPullback.of_hasPullback _ _
    refine IsPullback.of_bot ?_ ?_ hBot
    · rw [relFiberMap_snd, hq_fst]
      exact IsPullback.of_hasPullback _ _
    · apply q.hom_ext
      · change (pullback.fst ((pre i).app Y) (functionSpaceDiagramPoint ζ) ≫ qπ) ≫ q.fst =
          (relFiberMap i ζ p ≫ k) ≫ q.fst
        rw [Category.assoc, hq_fst, Category.assoc, hk₁]
        exact pullback.condition.trans
          ((congrArg (· ≫ functionSpaceDiagramPoint ζ) (relFiberMap_snd i ζ p).symm).trans
            (Category.assoc _ _ _))
      · change (pullback.fst ((pre i).app Y) (functionSpaceDiagramPoint ζ) ≫ qπ) ≫ q.snd =
          (relFiberMap i ζ p ≫ k) ≫ q.snd
        rw [Category.assoc, hq_snd, Category.assoc, hk₂]
        exact (relFiberMap_fst i ζ p).symm
  let hIso : relFiber i ζ ≅ pullback qπ k := hPb.isoPullback
  have hEq : relFiberMap i ζ p = hIso.hom ≫ pullback.snd qπ k := by
    dsimp only [hIso]
    exact (IsPullback.isoPullback_hom_snd hPb).symm
  rw [hEq]
  have : Fibration qπ := hqFib
  have : Fibration (pullback.snd qπ k) := kanFibration_pullback_snd qπ k
  have : Fibration hIso.hom := inferInstance
  infer_instance

/-- `relFiber i` preserves weak contractibility of Kan complexes. -/
theorem isWeaklyContractible_relFiber {A B Y : SSet.{v}} (i : A ⟶ B) [Mono i] [Y.KanComplex]
    (hY : IsWeaklyContractible Y) (ζ : A ⟶ Y) : IsWeaklyContractible (relFiber i ζ) := by
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  have hYpt : HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from Y) :=
    hasSimplicialHomotopyInverse_to_point_of_isWeaklyContractible hY
  have hB : HasSimplicialHomotopyInverse ((ihom B).map (stdSimplex.isTerminalObj₀.from Y)) :=
    hasSimplicialHomotopyInverse_ihom_map B hYpt
  have hA : HasSimplicialHomotopyInverse ((ihom A).map (stdSimplex.isTerminalObj₀.from Y)) :=
    hasSimplicialHomotopyInverse_ihom_map A hYpt
  -- `(ihom A).obj Δ[0]` and `(ihom B).obj Δ[0]` are terminal, so `(pre i).app Δ[0]` is an iso.
  have hTermB : IsTerminal ((ihom B).obj (Δ[0] : SSet.{v})) :=
    IsTerminal.isTerminalObj (ihom B) _ stdSimplex.isTerminalObj₀
  have hTermA : IsTerminal ((ihom A).obj (Δ[0] : SSet.{v})) :=
    IsTerminal.isTerminalObj (ihom A) _ stdSimplex.isTerminalObj₀
  have hIsoPre : IsIso ((pre i).app (Δ[0] : SSet.{v})) :=
    isIso_of_isTerminal hTermB hTermA _
  -- By 2-out-of-3 in `KanHomotopyCategory`, `(pre i).app Y` has a simplicial homotopy inverse.
  let BY : KanHomotopyCategory.{v} := ⟨(ihom B).obj Y, inferInstance⟩
  let AY : KanHomotopyCategory.{v} := ⟨(ihom A).obj Y, inferInstance⟩
  let B0 : KanHomotopyCategory.{v} := ⟨(ihom B).obj Δ[0], inferInstance⟩
  let A0 : KanHomotopyCategory.{v} := ⟨(ihom A).obj Δ[0], inferInstance⟩
  have : IsIso (KanHomotopyCategory.classOf (X := BY) (Y := B0)
      ((ihom B).map (stdSimplex.isTerminalObj₀.from Y))) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hB
  have : IsIso (KanHomotopyCategory.classOf (X := AY) (Y := A0)
      ((ihom A).map (stdSimplex.isTerminalObj₀.from Y))) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hA
  have : IsIso (KanHomotopyCategory.classOf (X := B0) (Y := A0)
      ((pre i).app (Δ[0] : SSet.{v}))) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_of_isIso _)
  have hNat : ((pre i).app Y) ≫ (ihom A).map (stdSimplex.isTerminalObj₀.from Y) =
      (ihom B).map (stdSimplex.isTerminalObj₀.from Y) ≫ (pre i).app (Δ[0] : SSet.{v}) :=
    ((pre i).naturality (stdSimplex.isTerminalObj₀.from Y)).symm
  have hPreIso : IsIso (KanHomotopyCategory.classOf (X := BY) (Y := AY) ((pre i).app Y)) := by
    have hComp : IsIso (KanHomotopyCategory.classOf (X := BY) (Y := AY) ((pre i).app Y) ≫
        KanHomotopyCategory.classOf (X := AY) (Y := A0)
          ((ihom A).map (stdSimplex.isTerminalObj₀.from Y))) := by
      rw [← KanHomotopyCategory.classOf_comp (Y := AY), hNat,
        KanHomotopyCategory.classOf_comp (Y := B0)]
      infer_instance
    exact IsIso.of_isIso_comp_right _
      (KanHomotopyCategory.classOf (X := AY) (Y := A0)
        ((ihom A).map (stdSimplex.isTerminalObj₀.from Y)))
  have hPreInv : HasSimplicialHomotopyInverse ((pre i).app Y) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).1 hPreIso
  have hPbInv := hasSimplicialHomotopyInverse_pullbackMap_of_kanFibrations
    (p := (pre i).app Y) (q := 𝟙 ((ihom A).obj Y))
    ((pre i).app Y) (Category.comp_id _) (functionSpaceDiagramPoint ζ) hPreInv
  have hIsoSnd : IsIso (pullback.snd (𝟙 ((ihom A).obj Y)) (functionSpaceDiagramPoint ζ)) :=
    inferInstance
  have hToPt : stdSimplex.isTerminalObj₀.from (relFiber i ζ) =
      pullback.lift (f := 𝟙 ((ihom A).obj Y)) (g := functionSpaceDiagramPoint ζ)
        (pullback.fst ((pre i).app Y) (functionSpaceDiagramPoint ζ) ≫ (pre i).app Y)
        (pullback.snd ((pre i).app Y) (functionSpaceDiagramPoint ζ))
        (by rw [Category.comp_id, pullback.condition]) ≫
        pullback.snd (𝟙 ((ihom A).obj Y)) (functionSpaceDiagramPoint ζ) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have : (relFiber i ζ).KanComplex := kanComplex_relFiber i ζ
  have : (pullback (𝟙 ((ihom A).obj Y)) (functionSpaceDiagramPoint ζ)).KanComplex := by
    have : Fibration (pullback.snd (𝟙 ((ihom A).obj Y)) (functionSpaceDiagramPoint ζ)) :=
      kanFibration_pullback_snd _ _
    exact isFibrant_of_fibration (pullback.snd _ _)
  let R₀ : KanHomotopyCategory.{v} := ⟨relFiber i ζ, inferInstance⟩
  let P₀ : KanHomotopyCategory.{v} :=
    ⟨pullback (𝟙 ((ihom A).obj Y)) (functionSpaceDiagramPoint ζ), inferInstance⟩
  let T₀ : KanHomotopyCategory.{v} := ⟨Δ[0], inferInstance⟩
  have : IsIso (KanHomotopyCategory.classOf (X := R₀) (Y := P₀) _) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hPbInv
  have : IsIso (KanHomotopyCategory.classOf (X := P₀) (Y := T₀)
      (pullback.snd (𝟙 ((ihom A).obj Y)) (functionSpaceDiagramPoint ζ))) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_of_isIso _)
  have hInv : HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from (relFiber i ζ)) := by
    rw [hToPt]
    exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := R₀) (Y := T₀)
      _).1 (by rw [KanHomotopyCategory.classOf_comp (Y := P₀)]; infer_instance)
  exact isWeaklyContractible_of_hasSimplicialHomotopyInverse_to_point hInv

/-- `relFiber i` preserves homotopy Cartesian squares of Kan complexes. -/
theorem isHomotopyCartesian_relFiber {A B P X Y S : SSet.{v}} (i : A ⟶ B) [Mono i]
    [P.KanComplex] [X.KanComplex] [Y.KanComplex] [S.KanComplex]
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (hHC : IsHomotopyCartesian fst snd f g) (ζ : A ⟶ P) :
    IsHomotopyCartesian
      (relFiberMap i ζ fst)
      (relFiberMap i ζ snd)
      (relFiberMap i (ζ ≫ fst) f)
      (relFiberMap i (ζ ≫ snd) g ≫ eqToHom (by rw [Category.assoc, Category.assoc, hHC.w])) := by
  have hw : relFiberMap i ζ fst ≫ relFiberMap i (ζ ≫ fst) f =
      relFiberMap i ζ snd ≫
        (relFiberMap i (ζ ≫ snd) g ≫ eqToHom (by rw [Category.assoc, Category.assoc, hHC.w])) := by
    apply pullback.hom_ext
    · rw [Category.assoc, relFiberMap_fst, relFiberMap_fst_assoc, ← CategoryTheory.Functor.map_comp,
        Category.assoc, Category.assoc,
        eqToHom_relFiber_fst i (by rw [Category.assoc, Category.assoc, hHC.w]),
        relFiberMap_fst, relFiberMap_fst_assoc, ← CategoryTheory.Functor.map_comp, hHC.w]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨R⟩ := KanFibrationReplacement.nonempty f
  have : R.obj.KanComplex := R.kanComplex_obj
  have : (pullback R.p g).KanComplex := by
    have : Fibration (pullback.snd R.p g) := kanFibration_pullback_snd R.p g
    exact isFibrant_of_fibration (pullback.snd R.p g)
  have hGap : HasSimplicialHomotopyInverse (R.gap hHC.toCommSq) :=
    hHC.hasSimplicialHomotopyInverse_gap R
  have hFacEq : ((ζ ≫ fst) ≫ R.i) ≫ R.p = (ζ ≫ fst) ≫ f := by rw [Category.assoc, R.fac]
  have hSqEq : (ζ ≫ snd) ≫ g = (ζ ≫ fst) ≫ f := by rw [Category.assoc, Category.assoc, hHC.w]
  let pR' : relFiber i ((ζ ≫ fst) ≫ R.i) ⟶ relFiber i ((ζ ≫ fst) ≫ f) :=
    relFiberMap i ((ζ ≫ fst) ≫ R.i) R.p ≫ eqToHom (congrArg (relFiber i) hFacEq)
  have hRpFst : pR' ≫ pullback.fst ((pre i).app S) (functionSpaceDiagramPoint ((ζ ≫ fst) ≫ f)) =
      pullback.fst ((pre i).app R.obj) (functionSpaceDiagramPoint ((ζ ≫ fst) ≫ R.i)) ≫
        (ihom B).map R.p := by
    dsimp only [pR']
    exact (Category.assoc _ _ _).trans
      ((congrArg (relFiberMap i ((ζ ≫ fst) ≫ R.i) R.p ≫ ·) (eqToHom_relFiber_fst i hFacEq)).trans
        (relFiberMap_fst i ((ζ ≫ fst) ≫ R.i) R.p))
  let R' : KanFibrationReplacement (relFiberMap i (ζ ≫ fst) f) :=
    { obj := relFiber i ((ζ ≫ fst) ≫ R.i)
      i := relFiberMap i (ζ ≫ fst) R.i
      p := pR'
      fac := by
        apply pullback.hom_ext
        · exact (Category.assoc _ _ _).trans
            ((congrArg (relFiberMap i (ζ ≫ fst) R.i ≫ ·) hRpFst).trans
              ((relFiberMap_fst_assoc i (ζ ≫ fst) R.i ((ihom B).map R.p)).trans
                (by rw [← CategoryTheory.Functor.map_comp, R.fac, relFiberMap_fst])))
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      fibration := by
        have : Fibration (relFiberMap i ((ζ ≫ fst) ≫ R.i) R.p) :=
          fibration_relFiberMap i ((ζ ≫ fst) ≫ R.i) R.p
        have : Fibration (eqToHom (congrArg (relFiber i) hFacEq)) := inferInstance
        dsimp only [pR']
        infer_instance
      hasSimplicialHomotopyInverse :=
        hasSimplicialHomotopyInverse_relFiberMap i (ζ ≫ fst) R.i R.hasSimplicialHomotopyInverse }
  refine (isHomotopyCartesian_iff_exists ⟨hw⟩).2 ⟨R', ?_⟩
  let g' : relFiber i (ζ ≫ snd) ⟶ relFiber i ((ζ ≫ fst) ≫ f) :=
    relFiberMap i (ζ ≫ snd) g ≫ eqToHom (congrArg (relFiber i) hSqEq)
  let ζPb : A ⟶ pullback R.p g := ζ ≫ R.gap hHC.toCommSq
  have hζPb₁ : ζPb ≫ pullback.fst R.p g = (ζ ≫ fst) ≫ R.i := by
    simp [ζPb, Category.assoc]
  have hζPb₂ : ζPb ≫ pullback.snd R.p g = ζ ≫ snd := by
    simp [ζPb, Category.assoc]
  let cFst : relFiber i ζPb ⟶ R'.obj :=
    relFiberMap i ζPb (pullback.fst R.p g) ≫ eqToHom (congrArg (relFiber i) hζPb₁)
  let cSnd : relFiber i ζPb ⟶ relFiber i (ζ ≫ snd) :=
    relFiberMap i ζPb (pullback.snd R.p g) ≫ eqToHom (congrArg (relFiber i) hζPb₂)
  have hgpFst : g' ≫ pullback.fst ((pre i).app S) (functionSpaceDiagramPoint ((ζ ≫ fst) ≫ f)) =
      pullback.fst ((pre i).app Y) (functionSpaceDiagramPoint (ζ ≫ snd)) ≫ (ihom B).map g := by
    dsimp only [g']
    exact (Category.assoc _ _ _).trans
      ((congrArg (relFiberMap i (ζ ≫ snd) g ≫ ·) (eqToHom_relFiber_fst i hSqEq)).trans
        (relFiberMap_fst i (ζ ≫ snd) g))
  have hcFstFst : cFst ≫ pullback.fst ((pre i).app R.obj) (functionSpaceDiagramPoint ((ζ ≫ fst) ≫ R.i)) =
      pullback.fst ((pre i).app (pullback R.p g)) (functionSpaceDiagramPoint ζPb) ≫
        (ihom B).map (pullback.fst R.p g) := by
    dsimp only [cFst]
    exact (Category.assoc _ _ _).trans
      ((congrArg (relFiberMap i ζPb (pullback.fst R.p g) ≫ ·) (eqToHom_relFiber_fst i hζPb₁)).trans
        (relFiberMap_fst i ζPb (pullback.fst R.p g)))
  have hcSndFst : cSnd ≫ pullback.fst ((pre i).app Y) (functionSpaceDiagramPoint (ζ ≫ snd)) =
      pullback.fst ((pre i).app (pullback R.p g)) (functionSpaceDiagramPoint ζPb) ≫
        (ihom B).map (pullback.snd R.p g) := by
    dsimp only [cSnd]
    exact (Category.assoc _ _ _).trans
      ((congrArg (relFiberMap i ζPb (pullback.snd R.p g) ≫ ·) (eqToHom_relFiber_fst i hζPb₂)).trans
        (relFiberMap_fst i ζPb (pullback.snd R.p g)))
  have hcComm : cFst ≫ R'.p = cSnd ≫ g' := by
    apply pullback.hom_ext
    · calc (cFst ≫ R'.p) ≫ pullback.fst _ _
          = cFst ≫ (R'.p ≫ pullback.fst _ _) := Category.assoc _ _ _
        _ = cFst ≫ pullback.fst _ _ ≫ (ihom B).map R.p := congrArg (cFst ≫ ·) hRpFst
        _ = (cFst ≫ pullback.fst _ _) ≫ (ihom B).map R.p := (Category.assoc _ _ _).symm
        _ = (pullback.fst _ _ ≫ (ihom B).map (pullback.fst R.p g)) ≫ (ihom B).map R.p :=
              congrArg (· ≫ (ihom B).map R.p) hcFstFst
        _ = pullback.fst _ _ ≫ (ihom B).map (pullback.fst R.p g ≫ R.p) := by
              rw [Category.assoc, CategoryTheory.Functor.map_comp]
        _ = pullback.fst _ _ ≫ (ihom B).map (pullback.snd R.p g ≫ g) := by
              rw [pullback.condition]
        _ = (pullback.fst _ _ ≫ (ihom B).map (pullback.snd R.p g)) ≫ (ihom B).map g := by
              rw [CategoryTheory.Functor.map_comp, Category.assoc]
        _ = (cSnd ≫ pullback.fst _ _) ≫ (ihom B).map g :=
              congrArg (· ≫ (ihom B).map g) hcSndFst.symm
        _ = cSnd ≫ pullback.fst _ _ ≫ (ihom B).map g := Category.assoc _ _ _
        _ = cSnd ≫ (g' ≫ pullback.fst _ _) := congrArg (cSnd ≫ ·) hgpFst.symm
        _ = (cSnd ≫ g') ≫ pullback.fst _ _ := (Category.assoc _ _ _).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let φ : relFiber i ζPb ⟶ pullback R'.p g' := pullback.lift cFst cSnd hcComm
  have hIsoPbB : IsPullback ((ihom B).map (pullback.fst R.p g)) ((ihom B).map (pullback.snd R.p g))
      ((ihom B).map R.p) ((ihom B).map g) :=
    (IsPullback.of_hasPullback R.p g).map (ihom B)
  have hFstEq : (pullback.fst R'.p g' ≫
        pullback.fst ((pre i).app R.obj) (functionSpaceDiagramPoint ((ζ ≫ fst) ≫ R.i))) ≫
        (ihom B).map R.p =
      (pullback.snd R'.p g' ≫
        pullback.fst ((pre i).app Y) (functionSpaceDiagramPoint (ζ ≫ snd))) ≫
        (ihom B).map g :=
    calc (pullback.fst R'.p g' ≫ pullback.fst _ _) ≫ (ihom B).map R.p
        = pullback.fst R'.p g' ≫ (pullback.fst _ _ ≫ (ihom B).map R.p) := Category.assoc _ _ _
      _ = pullback.fst R'.p g' ≫ (R'.p ≫ pullback.fst _ _) :=
            congrArg (pullback.fst R'.p g' ≫ ·) hRpFst.symm
      _ = (pullback.fst R'.p g' ≫ R'.p) ≫ pullback.fst _ _ := (Category.assoc _ _ _).symm
      _ = (pullback.snd R'.p g' ≫ g') ≫ pullback.fst _ _ :=
            congrArg (· ≫ pullback.fst _ _) pullback.condition
      _ = pullback.snd R'.p g' ≫ (g' ≫ pullback.fst _ _) := Category.assoc _ _ _
      _ = pullback.snd R'.p g' ≫ (pullback.fst _ _ ≫ (ihom B).map g) :=
            congrArg (pullback.snd R'.p g' ≫ ·) hgpFst
      _ = (pullback.snd R'.p g' ≫ pullback.fst _ _) ≫ (ihom B).map g := (Category.assoc _ _ _).symm
  let ψB : pullback R'.p g' ⟶ (ihom B).obj (pullback R.p g) :=
    hIsoPbB.lift
      (pullback.fst R'.p g' ≫
        pullback.fst ((pre i).app R.obj) (functionSpaceDiagramPoint ((ζ ≫ fst) ≫ R.i)))
      (pullback.snd R'.p g' ≫
        pullback.fst ((pre i).app Y) (functionSpaceDiagramPoint (ζ ≫ snd))) hFstEq
  have hIsoPbA : IsPullback ((ihom A).map (pullback.fst R.p g)) ((ihom A).map (pullback.snd R.p g))
      ((ihom A).map R.p) ((ihom A).map g) :=
    (IsPullback.of_hasPullback R.p g).map (ihom A)
  have hψCond : ψB ≫ (pre i).app (pullback R.p g) =
      stdSimplex.isTerminalObj₀.from (pullback R'.p g') ≫ functionSpaceDiagramPoint ζPb := by
    apply hIsoPbA.hom_ext
    · calc (ψB ≫ (pre i).app (pullback R.p g)) ≫ (ihom A).map (pullback.fst R.p g)
          = ψB ≫ ((pre i).app (pullback R.p g) ≫ (ihom A).map (pullback.fst R.p g)) :=
              Category.assoc _ _ _
        _ = ψB ≫ ((ihom B).map (pullback.fst R.p g) ≫ (pre i).app R.obj) :=
              congrArg (ψB ≫ ·) ((pre i).naturality (pullback.fst R.p g)).symm
        _ = (ψB ≫ (ihom B).map (pullback.fst R.p g)) ≫ (pre i).app R.obj :=
              (Category.assoc _ _ _).symm
        _ = (pullback.fst R'.p g' ≫ pullback.fst _ _) ≫ (pre i).app R.obj :=
              congrArg (· ≫ (pre i).app R.obj) (hIsoPbB.lift_fst _ _ _)
        _ = pullback.fst R'.p g' ≫ (pullback.fst _ _ ≫ (pre i).app R.obj) := Category.assoc _ _ _
        _ = pullback.fst R'.p g' ≫ (pullback.snd _ _ ≫ functionSpaceDiagramPoint ((ζ ≫ fst) ≫ R.i)) :=
              congrArg (pullback.fst R'.p g' ≫ ·) pullback.condition
        _ = (pullback.fst R'.p g' ≫ pullback.snd _ _) ≫ functionSpaceDiagramPoint ((ζ ≫ fst) ≫ R.i) :=
              (Category.assoc _ _ _).symm
        _ = stdSimplex.isTerminalObj₀.from (pullback R'.p g') ≫
              functionSpaceDiagramPoint ((ζ ≫ fst) ≫ R.i) :=
              congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        _ = stdSimplex.isTerminalObj₀.from (pullback R'.p g') ≫
              (functionSpaceDiagramPoint ζPb ≫ (ihom A).map (pullback.fst R.p g)) := by
              rw [functionSpaceDiagramPoint_post, congrArg functionSpaceDiagramPoint hζPb₁]
        _ = (stdSimplex.isTerminalObj₀.from (pullback R'.p g') ≫ functionSpaceDiagramPoint ζPb) ≫
              (ihom A).map (pullback.fst R.p g) := (Category.assoc _ _ _).symm
    · calc (ψB ≫ (pre i).app (pullback R.p g)) ≫ (ihom A).map (pullback.snd R.p g)
          = ψB ≫ ((pre i).app (pullback R.p g) ≫ (ihom A).map (pullback.snd R.p g)) :=
              Category.assoc _ _ _
        _ = ψB ≫ ((ihom B).map (pullback.snd R.p g) ≫ (pre i).app Y) :=
              congrArg (ψB ≫ ·) ((pre i).naturality (pullback.snd R.p g)).symm
        _ = (ψB ≫ (ihom B).map (pullback.snd R.p g)) ≫ (pre i).app Y :=
              (Category.assoc _ _ _).symm
        _ = (pullback.snd R'.p g' ≫ pullback.fst _ _) ≫ (pre i).app Y :=
              congrArg (· ≫ (pre i).app Y) (hIsoPbB.lift_snd _ _ _)
        _ = pullback.snd R'.p g' ≫ (pullback.fst _ _ ≫ (pre i).app Y) := Category.assoc _ _ _
        _ = pullback.snd R'.p g' ≫ (pullback.snd _ _ ≫ functionSpaceDiagramPoint (ζ ≫ snd)) :=
              congrArg (pullback.snd R'.p g' ≫ ·) pullback.condition
        _ = (pullback.snd R'.p g' ≫ pullback.snd _ _) ≫ functionSpaceDiagramPoint (ζ ≫ snd) :=
              (Category.assoc _ _ _).symm
        _ = stdSimplex.isTerminalObj₀.from (pullback R'.p g') ≫
              functionSpaceDiagramPoint (ζ ≫ snd) :=
              congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        _ = stdSimplex.isTerminalObj₀.from (pullback R'.p g') ≫
              (functionSpaceDiagramPoint ζPb ≫ (ihom A).map (pullback.snd R.p g)) := by
              rw [functionSpaceDiagramPoint_post, congrArg functionSpaceDiagramPoint hζPb₂]
        _ = (stdSimplex.isTerminalObj₀.from (pullback R'.p g') ≫ functionSpaceDiagramPoint ζPb) ≫
              (ihom A).map (pullback.snd R.p g) := (Category.assoc _ _ _).symm
  let ψ : pullback R'.p g' ⟶ relFiber i ζPb :=
    pullback.lift ψB (stdSimplex.isTerminalObj₀.from _) hψCond
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    apply pullback.hom_ext
    · apply hIsoPbB.hom_ext
      · calc ((φ ≫ ψ) ≫ pullback.fst _ _) ≫ (ihom B).map (pullback.fst R.p g)
            = (φ ≫ (ψ ≫ pullback.fst _ _)) ≫ (ihom B).map (pullback.fst R.p g) :=
                congrArg (· ≫ _) (Category.assoc _ _ _)
          _ = (φ ≫ ψB) ≫ (ihom B).map (pullback.fst R.p g) :=
                congrArg (fun u ↦ (φ ≫ u) ≫ _) (pullback.lift_fst _ _ _)
          _ = φ ≫ (ψB ≫ (ihom B).map (pullback.fst R.p g)) := Category.assoc _ _ _
          _ = φ ≫ (pullback.fst R'.p g' ≫ pullback.fst _ _) :=
                congrArg (φ ≫ ·) (hIsoPbB.lift_fst _ _ _)
          _ = (φ ≫ pullback.fst R'.p g') ≫ pullback.fst _ _ := (Category.assoc _ _ _).symm
          _ = cFst ≫ pullback.fst _ _ := congrArg (· ≫ _) (pullback.lift_fst _ _ _)
          _ = pullback.fst _ _ ≫ (ihom B).map (pullback.fst R.p g) := hcFstFst
          _ = (𝟙 _ ≫ pullback.fst _ _) ≫ (ihom B).map (pullback.fst R.p g) :=
                congrArg (· ≫ _) (Category.id_comp _).symm
      · calc ((φ ≫ ψ) ≫ pullback.fst _ _) ≫ (ihom B).map (pullback.snd R.p g)
            = (φ ≫ (ψ ≫ pullback.fst _ _)) ≫ (ihom B).map (pullback.snd R.p g) :=
                congrArg (· ≫ _) (Category.assoc _ _ _)
          _ = (φ ≫ ψB) ≫ (ihom B).map (pullback.snd R.p g) :=
                congrArg (fun u ↦ (φ ≫ u) ≫ _) (pullback.lift_fst _ _ _)
          _ = φ ≫ (ψB ≫ (ihom B).map (pullback.snd R.p g)) := Category.assoc _ _ _
          _ = φ ≫ (pullback.snd R'.p g' ≫ pullback.fst _ _) :=
                congrArg (φ ≫ ·) (hIsoPbB.lift_snd _ _ _)
          _ = (φ ≫ pullback.snd R'.p g') ≫ pullback.fst _ _ := (Category.assoc _ _ _).symm
          _ = cSnd ≫ pullback.fst _ _ := congrArg (· ≫ _) (pullback.lift_snd _ _ _)
          _ = pullback.fst _ _ ≫ (ihom B).map (pullback.snd R.p g) := hcSndFst
          _ = (𝟙 _ ≫ pullback.fst _ _) ≫ (ihom B).map (pullback.snd R.p g) :=
                congrArg (· ≫ _) (Category.id_comp _).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · calc ((ψ ≫ φ) ≫ pullback.fst R'.p g') ≫ pullback.fst _ _
            = (ψ ≫ (φ ≫ pullback.fst R'.p g')) ≫ pullback.fst _ _ :=
                congrArg (· ≫ _) (Category.assoc _ _ _)
          _ = (ψ ≫ cFst) ≫ pullback.fst _ _ :=
                congrArg (fun u ↦ (ψ ≫ u) ≫ _) (pullback.lift_fst _ _ _)
          _ = ψ ≫ (cFst ≫ pullback.fst _ _) := Category.assoc _ _ _
          _ = ψ ≫ (pullback.fst _ _ ≫ (ihom B).map (pullback.fst R.p g)) :=
                congrArg (ψ ≫ ·) hcFstFst
          _ = (ψ ≫ pullback.fst _ _) ≫ (ihom B).map (pullback.fst R.p g) :=
                (Category.assoc _ _ _).symm
          _ = ψB ≫ (ihom B).map (pullback.fst R.p g) :=
                congrArg (· ≫ _) (pullback.lift_fst _ _ _)
          _ = pullback.fst R'.p g' ≫ pullback.fst _ _ := hIsoPbB.lift_fst _ _ _
          _ = (𝟙 _ ≫ pullback.fst R'.p g') ≫ pullback.fst _ _ :=
                congrArg (· ≫ _) (Category.id_comp _).symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply pullback.hom_ext
      · calc ((ψ ≫ φ) ≫ pullback.snd R'.p g') ≫ pullback.fst _ _
            = (ψ ≫ (φ ≫ pullback.snd R'.p g')) ≫ pullback.fst _ _ :=
                congrArg (· ≫ _) (Category.assoc _ _ _)
          _ = (ψ ≫ cSnd) ≫ pullback.fst _ _ :=
                congrArg (fun u ↦ (ψ ≫ u) ≫ _) (pullback.lift_snd _ _ _)
          _ = ψ ≫ (cSnd ≫ pullback.fst _ _) := Category.assoc _ _ _
          _ = ψ ≫ (pullback.fst _ _ ≫ (ihom B).map (pullback.snd R.p g)) :=
                congrArg (ψ ≫ ·) hcSndFst
          _ = (ψ ≫ pullback.fst _ _) ≫ (ihom B).map (pullback.snd R.p g) :=
                (Category.assoc _ _ _).symm
          _ = ψB ≫ (ihom B).map (pullback.snd R.p g) :=
                congrArg (· ≫ _) (pullback.lift_fst _ _ _)
          _ = pullback.snd R'.p g' ≫ pullback.fst _ _ := hIsoPbB.lift_snd _ _ _
          _ = (𝟙 _ ≫ pullback.snd R'.p g') ≫ pullback.fst _ _ :=
                congrArg (· ≫ _) (Category.id_comp _).symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hIsoΦ : IsIso φ := ⟨⟨ψ, hφψ, hψφ⟩⟩
  have hGapEq : R'.gap ⟨hw⟩ = relFiberMap i ζ (R.gap hHC.toCommSq) ≫ φ := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · calc (R'.gap ⟨hw⟩ ≫ pullback.fst R'.p g') ≫ pullback.fst _ _
            = (relFiberMap i ζ fst ≫ relFiberMap i (ζ ≫ fst) R.i) ≫ pullback.fst _ _ :=
                congrArg (· ≫ _) (KanFibrationReplacement.gap_fst R' ⟨hw⟩)
          _ = relFiberMap i ζ fst ≫ (relFiberMap i (ζ ≫ fst) R.i ≫ pullback.fst _ _) :=
                Category.assoc _ _ _
          _ = relFiberMap i ζ fst ≫ (pullback.fst _ _ ≫ (ihom B).map R.i) :=
                congrArg (relFiberMap i ζ fst ≫ ·) (relFiberMap_fst i (ζ ≫ fst) R.i)
          _ = (relFiberMap i ζ fst ≫ pullback.fst _ _) ≫ (ihom B).map R.i :=
                (Category.assoc _ _ _).symm
          _ = (pullback.fst _ _ ≫ (ihom B).map fst) ≫ (ihom B).map R.i :=
                congrArg (· ≫ _) (relFiberMap_fst i ζ fst)
          _ = pullback.fst _ _ ≫ (ihom B).map (fst ≫ R.i) := by
                rw [Category.assoc, CategoryTheory.Functor.map_comp]
          _ = pullback.fst _ _ ≫ (ihom B).map (R.gap hHC.toCommSq ≫ pullback.fst R.p g) := by
                rw [KanFibrationReplacement.gap_fst]
          _ = (pullback.fst _ _ ≫ (ihom B).map (R.gap hHC.toCommSq)) ≫
                (ihom B).map (pullback.fst R.p g) := by
                rw [CategoryTheory.Functor.map_comp, Category.assoc]
          _ = (relFiberMap i ζ (R.gap hHC.toCommSq) ≫ pullback.fst _ _) ≫
                (ihom B).map (pullback.fst R.p g) :=
                congrArg (· ≫ _) (relFiberMap_fst i ζ (R.gap hHC.toCommSq)).symm
          _ = relFiberMap i ζ (R.gap hHC.toCommSq) ≫
                (pullback.fst _ _ ≫ (ihom B).map (pullback.fst R.p g)) := Category.assoc _ _ _
          _ = relFiberMap i ζ (R.gap hHC.toCommSq) ≫ (cFst ≫ pullback.fst _ _) :=
                congrArg (relFiberMap i ζ (R.gap hHC.toCommSq) ≫ ·) hcFstFst.symm
          _ = (relFiberMap i ζ (R.gap hHC.toCommSq) ≫ cFst) ≫ pullback.fst _ _ :=
                (Category.assoc _ _ _).symm
          _ = (relFiberMap i ζ (R.gap hHC.toCommSq) ≫ (φ ≫ pullback.fst R'.p g')) ≫
                pullback.fst _ _ :=
                congrArg (fun u ↦ (relFiberMap i ζ (R.gap hHC.toCommSq) ≫ u) ≫ _)
                  (pullback.lift_fst _ _ _).symm
          _ = ((relFiberMap i ζ (R.gap hHC.toCommSq) ≫ φ) ≫ pullback.fst R'.p g') ≫
                pullback.fst _ _ :=
                congrArg (· ≫ _) (Category.assoc _ _ _).symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply pullback.hom_ext
      · calc (R'.gap ⟨hw⟩ ≫ pullback.snd R'.p g') ≫ pullback.fst _ _
            = relFiberMap i ζ snd ≫ pullback.fst _ _ :=
                congrArg (· ≫ _) (KanFibrationReplacement.gap_snd R' ⟨hw⟩)
          _ = pullback.fst _ _ ≫ (ihom B).map snd := relFiberMap_fst i ζ snd
          _ = pullback.fst _ _ ≫ (ihom B).map (R.gap hHC.toCommSq ≫ pullback.snd R.p g) := by
                rw [KanFibrationReplacement.gap_snd]
          _ = (pullback.fst _ _ ≫ (ihom B).map (R.gap hHC.toCommSq)) ≫
                (ihom B).map (pullback.snd R.p g) := by
                rw [CategoryTheory.Functor.map_comp, Category.assoc]
          _ = (relFiberMap i ζ (R.gap hHC.toCommSq) ≫ pullback.fst _ _) ≫
                (ihom B).map (pullback.snd R.p g) :=
                congrArg (· ≫ _) (relFiberMap_fst i ζ (R.gap hHC.toCommSq)).symm
          _ = relFiberMap i ζ (R.gap hHC.toCommSq) ≫
                (pullback.fst _ _ ≫ (ihom B).map (pullback.snd R.p g)) := Category.assoc _ _ _
          _ = relFiberMap i ζ (R.gap hHC.toCommSq) ≫ (cSnd ≫ pullback.fst _ _) :=
                congrArg (relFiberMap i ζ (R.gap hHC.toCommSq) ≫ ·) hcSndFst.symm
          _ = (relFiberMap i ζ (R.gap hHC.toCommSq) ≫ cSnd) ≫ pullback.fst _ _ :=
                (Category.assoc _ _ _).symm
          _ = (relFiberMap i ζ (R.gap hHC.toCommSq) ≫ (φ ≫ pullback.snd R'.p g')) ≫
                pullback.fst _ _ :=
                congrArg (fun u ↦ (relFiberMap i ζ (R.gap hHC.toCommSq) ≫ u) ≫ _)
                  (pullback.lift_snd _ _ _).symm
          _ = ((relFiberMap i ζ (R.gap hHC.toCommSq) ≫ φ) ≫ pullback.snd R'.p g') ≫
                pullback.fst _ _ :=
                congrArg (· ≫ _) (Category.assoc _ _ _).symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hGapEq]
  have hInv1 := hasSimplicialHomotopyInverse_relFiberMap i ζ (R.gap hHC.toCommSq) hGap
  have hInv2 := hasSimplicialHomotopyInverse_of_isIso φ
  have : (relFiber i ζ).KanComplex := kanComplex_relFiber i ζ
  have : (relFiber i ζPb).KanComplex := kanComplex_relFiber i ζPb
  have : (pullback R'.p g').KanComplex := by
    have : (relFiber i (ζ ≫ snd)).KanComplex := kanComplex_relFiber i (ζ ≫ snd)
    have : Fibration R'.p := R'.fibration
    have : Fibration (pullback.snd R'.p g') := kanFibration_pullback_snd R'.p g'
    exact isFibrant_of_fibration (pullback.snd R'.p g')
  let A₀ : KanHomotopyCategory.{v} := ⟨relFiber i ζ, inferInstance⟩
  let B₀ : KanHomotopyCategory.{v} := ⟨relFiber i ζPb, inferInstance⟩
  let C₀ : KanHomotopyCategory.{v} := ⟨pullback R'.p g', inferInstance⟩
  have : IsIso (KanHomotopyCategory.classOf (X := A₀) (Y := B₀)
      (relFiberMap i ζ (R.gap hHC.toCommSq))) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hInv1
  have : IsIso (KanHomotopyCategory.classOf (X := B₀) (Y := C₀) φ) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hInv2
  exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A₀) (Y := C₀)
    _).1 (by rw [KanHomotopyCategory.classOf_comp (Y := B₀)]; infer_instance)

/-- Vertices of `relFiber i ζ` correspond bijectively to extensions `η : B ⟶ Y` of `ζ : A ⟶ Y`. -/
@[expose]
def relFiberVertexEquiv {A B Y : SSet.{v}} (i : A ⟶ B) (ζ : A ⟶ Y) :
    ((Δ[0] : SSet.{v}) ⟶ relFiber i ζ) ≃ { η : B ⟶ Y // i ≫ η = ζ } where
  toFun v :=
    ⟨(functionSpaceVertexEquiv B Y).symm (SSet.yonedaEquiv (v ≫ pullback.fst _ _)), by
      apply (functionSpaceVertexEquiv A Y).injective
      apply SSet.yonedaEquiv.symm.injective
      change functionSpaceDiagramPoint
          (i ≫ (functionSpaceVertexEquiv B Y).symm (SSet.yonedaEquiv (v ≫ pullback.fst _ _))) =
          functionSpaceDiagramPoint ζ
      rw [← functionSpaceDiagramPoint_pre']
      have h1 : functionSpaceDiagramPoint
          ((functionSpaceVertexEquiv B Y).symm (SSet.yonedaEquiv (v ≫ pullback.fst _ _))) =
          v ≫ pullback.fst _ _ := by
        simp [functionSpaceDiagramPoint]
      rw [h1, Category.assoc, pullback.condition, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (v ≫ pullback.snd _ _) (𝟙 Δ[0]), Category.id_comp]⟩
  invFun η :=
    pullback.lift (functionSpaceDiagramPoint η.1) (𝟙 Δ[0]) (by
      rw [Category.id_comp, functionSpaceDiagramPoint_pre', η.2])
  left_inv v := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      simp [functionSpaceDiagramPoint]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv η := by
    apply Subtype.ext
    dsimp only
    rw [pullback.lift_fst]
    simp only [functionSpaceDiagramPoint, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- An edge in `relFiber i ζ` between two vertices corresponds to a simplicial homotopy between the
associated extensions `B ⟶ Y` that is constant along `i : A ⟶ B`. -/
theorem exists_relHomotopy_of_relFiber_edge {A B Y : SSet.{v}} (i : A ⟶ B) (ζ : A ⟶ Y)
    {v₀ v₁ : (Δ[0] : SSet.{v}) ⟶ relFiber i ζ}
    (e : (relFiber i ζ).Edge (SSet.yonedaEquiv v₀) (SSet.yonedaEquiv v₁)) :
    ∃ H : SSet.Homotopy (relFiberVertexEquiv i ζ v₀).1 (relFiberVertexEquiv i ζ v₁).1,
      (i ▷ (Δ[1] : SSet.{v})) ≫ H.h = CartesianMonoidalCategory.fst A Δ[1] ≫ ζ := by
  let g : (Δ[1] : SSet.{v}) ⟶ (ihom B).obj Y :=
    SSet.yonedaEquiv.symm e.edge ≫ pullback.fst ((pre i).app Y) (functionSpaceDiagramPoint ζ)
  have hδ₁ : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = v₀ := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply]
    exact e.src_eq
  have hδ₀ : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = v₁ := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply]
    exact e.tgt_eq
  have hg₀ : stdSimplex.δ (1 : Fin 2) ≫ g =
      functionSpaceDiagramPoint (relFiberVertexEquiv i ζ v₀).1 := by
    dsimp only [g]
    rw [← Category.assoc, hδ₁]
    simp [relFiberVertexEquiv, functionSpaceDiagramPoint]
  have hg₁ : stdSimplex.δ (0 : Fin 2) ≫ g =
      functionSpaceDiagramPoint (relFiberVertexEquiv i ζ v₁).1 := by
    dsimp only [g]
    rw [← Category.assoc, hδ₀]
    simp [relFiberVertexEquiv, functionSpaceDiagramPoint]
  have hEpi : Epi (CartesianMonoidalCategory.fst B (Δ[0] : SSet.{v})) :=
    epi_of_epi_fac
      (CartesianMonoidalCategory.lift_fst (𝟙 B) (stdSimplex.isTerminalObj₀.from B))
  have end₀ : SSet.ι₀ ≫ uncurry g = (relFiberVertexEquiv i ζ v₀).1 := by
    have eq := congrArg uncurry hg₀
    rw [uncurry_natural_left] at eq
    have hw : (B ◁ stdSimplex.δ (1 : Fin 2)) ≫ uncurry g =
        CartesianMonoidalCategory.fst B Δ[0] ≫ SSet.ι₀ ≫ uncurry g := by
      have : B ◁ stdSimplex.δ (1 : Fin 2) = CartesianMonoidalCategory.fst B Δ[0] ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₀_fst]
        · simp [SSet.ι₀_snd, stdSimplex.δ_one_eq_const, SSet.comp_const]
      rw [this, Category.assoc]
    have hpt : uncurry (functionSpaceDiagramPoint (relFiberVertexEquiv i ζ v₀).1) =
        CartesianMonoidalCategory.fst B Δ[0] ≫ (relFiberVertexEquiv i ζ v₀).1 := by
      have h1 : functionSpaceDiagramPoint (relFiberVertexEquiv i ζ v₀).1 =
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{v}) ⟶ Δ[0]) ≫
            functionSpaceDiagramPoint (relFiberVertexEquiv i ζ v₀).1 := by
        rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const _) (𝟙 Δ[0]), Category.id_comp]
      rw [h1, uncurry_functionSpaceDiagramPoint]
    rw [hw, hpt] at eq
    exact (cancel_epi (CartesianMonoidalCategory.fst B Δ[0])).1 eq
  have end₁ : SSet.ι₁ ≫ uncurry g = (relFiberVertexEquiv i ζ v₁).1 := by
    have eq := congrArg uncurry hg₁
    rw [uncurry_natural_left] at eq
    have hw : (B ◁ stdSimplex.δ (0 : Fin 2)) ≫ uncurry g =
        CartesianMonoidalCategory.fst B Δ[0] ≫ SSet.ι₁ ≫ uncurry g := by
      have : B ◁ stdSimplex.δ (0 : Fin 2) = CartesianMonoidalCategory.fst B Δ[0] ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₁_fst]
        · simp [SSet.ι₁_snd, stdSimplex.δ_zero_eq_const, SSet.comp_const]
      rw [this, Category.assoc]
    have hpt : uncurry (functionSpaceDiagramPoint (relFiberVertexEquiv i ζ v₁).1) =
        CartesianMonoidalCategory.fst B Δ[0] ≫ (relFiberVertexEquiv i ζ v₁).1 := by
      have h1 : functionSpaceDiagramPoint (relFiberVertexEquiv i ζ v₁).1 =
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{v}) ⟶ Δ[0]) ≫
            functionSpaceDiagramPoint (relFiberVertexEquiv i ζ v₁).1 := by
        rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const _) (𝟙 Δ[0]), Category.id_comp]
      rw [h1, uncurry_functionSpaceDiagramPoint]
    rw [hw, hpt] at eq
    exact (cancel_epi (CartesianMonoidalCategory.fst B Δ[0])).1 eq
  refine ⟨mkHomotopy (uncurry g) end₀ end₁, ?_⟩
  change (i ▷ (Δ[1] : SSet.{v})) ≫ uncurry g = CartesianMonoidalCategory.fst A Δ[1] ≫ ζ
  have hUncurryPre : (i ▷ (Δ[1] : SSet.{v})) ≫ uncurry g = uncurry (g ≫ (pre i).app Y) := by
    rw [uncurry_pre_app]
  rw [hUncurryPre]
  have hgB : g ≫ (pre i).app Y =
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{v}) ⟶ Δ[0]) ≫
        functionSpaceDiagramPoint ζ := by
    dsimp only [g]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    congr 1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hgB, uncurry_functionSpaceDiagramPoint]

/-- `∂Δ[0]` is initial in `SSet` (since `∂Δ[0] = ⊥`). -/
private def isInitialBoundaryZero : IsInitial (∂Δ[0] : SSet.{v}) :=
  IsInitial.ofIso Subcomplex.isInitialBot (Subcomplex.eqToIso boundary_zero.symm)

/-- Maps `∂Δ[1] ⟶ Y` correspond to pairs of vertices `(y₀, y₁) : (Δ[0] ⟶ Y) × (Δ[0] ⟶ Y)` with
`δ 1` hitting `y₀` and `δ 0` hitting `y₁`. -/
private def boundaryOnePair {Y : SSet.{v}} (y₀ y₁ : (Δ[0] : SSet.{v}) ⟶ Y) :
    (∂Δ[1] : SSet.{v}) ⟶ Y where
  app := fun ⟨⟨n⟩⟩ ↦ TypeCat.ofHom fun (x : (∂Δ[1] : SSet.{v}) _⦋n⦌) ↦
    if stdSimplex.asOrderHom x.1 0 = 0 then
      y₀.app (op ⦋n⦌) (stdSimplex.const 0 0 (op ⦋n⦌))
    else
      y₁.app (op ⦋n⦌) (stdSimplex.const 0 0 (op ⦋n⦌))
  naturality := fun ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ f ↦ by
    ext x
    have hConst : ∀ (s : (∂Δ[1] : SSet.{v}) _⦋n⦌) (i j : Fin (n + 1)),
        stdSimplex.asOrderHom s.1 i = stdSimplex.asOrderHom s.1 j := by
      intro s i j
      have hNotSurj : ¬ Function.Surjective (stdSimplex.asOrderHom s.1) := s.2
      by_contra hne
      apply hNotSurj
      intro b
      fin_cases b
      · by_cases hi : stdSimplex.asOrderHom s.1 i = 0
        · exact ⟨i, hi⟩
        · have hj : stdSimplex.asOrderHom s.1 j = 0 := by omega
          exact ⟨j, hj⟩
      · by_cases hi : stdSimplex.asOrderHom s.1 i = 1
        · exact ⟨i, hi⟩
        · have hj : stdSimplex.asOrderHom s.1 j = 1 := by omega
          exact ⟨j, hj⟩
    have hVal : stdSimplex.asOrderHom ((∂Δ[1] : SSet.{v}).map f x).1 0 =
        stdSimplex.asOrderHom x.1 0 := by
      change stdSimplex.asOrderHom x.1 (f.unop.toOrderHom 0) = stdSimplex.asOrderHom x.1 0
      exact hConst x (f.unop.toOrderHom 0) 0
    change (if stdSimplex.asOrderHom ((∂Δ[1] : SSet.{v}).map f x).1 0 = 0 then
        y₀.app (op ⦋m⦌) (stdSimplex.const 0 0 (op ⦋m⦌))
      else y₁.app (op ⦋m⦌) (stdSimplex.const 0 0 (op ⦋m⦌))) =
      Y.map f (if stdSimplex.asOrderHom x.1 0 = 0 then
        y₀.app (op ⦋n⦌) (stdSimplex.const 0 0 (op ⦋n⦌))
      else y₁.app (op ⦋n⦌) (stdSimplex.const 0 0 (op ⦋n⦌)))
    rw [hVal]
    have hEq0 : Δ[0].map f (stdSimplex.const 0 0 (op ⦋n⦌)) = stdSimplex.const 0 0 (op ⦋m⦌) := by
      apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext i
      exact Fin.ext ((Nat.lt_one_iff.mp (Fin.isLt _)).trans (Nat.lt_one_iff.mp (Fin.isLt _)).symm)
    split_ifs
    · have hnat := NatTrans.naturality_apply y₀ f (stdSimplex.const 0 0 (op ⦋n⦌))
      rw [hEq0] at hnat
      exact hnat
    · have hnat := NatTrans.naturality_apply y₁ f (stdSimplex.const 0 0 (op ⦋n⦌))
      rw [hEq0] at hnat
      exact hnat

private theorem boundaryOnePair_comp {Y Z : SSet.{v}} (y₀ y₁ : (Δ[0] : SSet.{v}) ⟶ Y)
    (f : Y ⟶ Z) : boundaryOnePair y₀ y₁ ≫ f = boundaryOnePair (y₀ ≫ f) (y₁ ≫ f) := by
  apply NatTrans.ext
  funext ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  change f.app (op ⦋n⦌) (if stdSimplex.asOrderHom x.1 0 = 0 then
      y₀.app (op ⦋n⦌) (stdSimplex.const 0 0 (op ⦋n⦌))
    else y₁.app (op ⦋n⦌) (stdSimplex.const 0 0 (op ⦋n⦌))) =
    if stdSimplex.asOrderHom x.1 0 = 0 then
      f.app (op ⦋n⦌) (y₀.app (op ⦋n⦌) (stdSimplex.const 0 0 (op ⦋n⦌)))
    else f.app (op ⦋n⦌) (y₁.app (op ⦋n⦌) (stdSimplex.const 0 0 (op ⦋n⦌)))
  split_ifs <;> rfl

/-- An extension `σ : Δ[1] ⟶ Y` of `boundaryOnePair y₀ y₁` is an edge joining `y₀` and `y₁`. -/
private theorem piZero_eq_of_boundaryOnePair_ext {Y : SSet.{v}} {y₀ y₁ : (Δ[0] : SSet.{v}) ⟶ Y}
    {σ : (Δ[1] : SSet.{v}) ⟶ Y} (hσ : (boundary 1).ι ≫ σ = boundaryOnePair y₀ y₁) :
    SSet.π₀.mk (SSet.yonedaEquiv y₀) = SSet.π₀.mk (SSet.yonedaEquiv y₁) := by
  have hConstId : stdSimplex.const 0 0 (op ⦋0⦌) = stdSimplex.objMk (m := op ⦋0⦌) .id := by
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    exact Fin.ext ((Nat.lt_one_iff.mp (Fin.isLt _)).trans (Nat.lt_one_iff.mp (Fin.isLt _)).symm)
  have hSrc : Y.δ (1 : Fin 2) (SSet.yonedaEquiv σ) = SSet.yonedaEquiv y₀ := by
    let v0 : (∂Δ[1] : SSet.{v}) _⦋0⦌ :=
      ⟨stdSimplex.obj₀Equiv.symm (0 : Fin 2), by simp [boundary_obj_eq_univ 0 1 (by omega)]⟩
    have h1 : ((boundary 1).ι ≫ σ).app (op ⦋0⦌) v0 = (boundaryOnePair y₀ y₁).app (op ⦋0⦌) v0 :=
      congrArg (fun φ : (∂Δ[1] : SSet.{v}) ⟶ Y ↦ φ.app (op ⦋0⦌) v0) hσ
    have hv0 : ((boundary 1).ι.app (op ⦋0⦌) v0) = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2)) := by
      apply stdSimplex.objEquiv.injective
      ext i; fin_cases i; rfl
    have hL : ((boundary 1).ι ≫ σ).app (op ⦋0⦌) v0 = Y.δ (1 : Fin 2) (SSet.yonedaEquiv σ) := by
      rw [NatTrans.comp_app, types_comp_apply, hv0, ← SSet.yonedaEquiv_comp, yonedaEquiv_delta_comp]
    have hR : (boundaryOnePair y₀ y₁).app (op ⦋0⦌) v0 = SSet.yonedaEquiv y₀ := by
      have h0 : stdSimplex.asOrderHom v0.1 0 = 0 := rfl
      change (if stdSimplex.asOrderHom v0.1 0 = 0 then
          y₀.app (op ⦋0⦌) (stdSimplex.const 0 0 (op ⦋0⦌))
        else y₁.app (op ⦋0⦌) (stdSimplex.const 0 0 (op ⦋0⦌))) = SSet.yonedaEquiv y₀
      simp only [h0, ↓reduceIte]
      exact congrArg (y₀.app (op ⦋0⦌)) hConstId
    rw [hL, hR] at h1
    exact h1
  have hTgt : Y.δ (0 : Fin 2) (SSet.yonedaEquiv σ) = SSet.yonedaEquiv y₁ := by
    let v1 : (∂Δ[1] : SSet.{v}) _⦋0⦌ :=
      ⟨stdSimplex.obj₀Equiv.symm (1 : Fin 2), by simp [boundary_obj_eq_univ 0 1 (by omega)]⟩
    have h1 : ((boundary 1).ι ≫ σ).app (op ⦋0⦌) v1 = (boundaryOnePair y₀ y₁).app (op ⦋0⦌) v1 :=
      congrArg (fun φ : (∂Δ[1] : SSet.{v}) ⟶ Y ↦ φ.app (op ⦋0⦌) v1) hσ
    have hv1 : ((boundary 1).ι.app (op ⦋0⦌) v1) = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2)) := by
      apply stdSimplex.objEquiv.injective
      ext i; fin_cases i; rfl
    have hL : ((boundary 1).ι ≫ σ).app (op ⦋0⦌) v1 = Y.δ (0 : Fin 2) (SSet.yonedaEquiv σ) := by
      rw [NatTrans.comp_app, types_comp_apply, hv1, ← SSet.yonedaEquiv_comp, yonedaEquiv_delta_comp]
    have hR : (boundaryOnePair y₀ y₁).app (op ⦋0⦌) v1 = SSet.yonedaEquiv y₁ := by
      have h1' : stdSimplex.asOrderHom v1.1 0 ≠ 0 := by decide
      change (if stdSimplex.asOrderHom v1.1 0 = 0 then
          y₀.app (op ⦋0⦌) (stdSimplex.const 0 0 (op ⦋0⦌))
        else y₁.app (op ⦋0⦌) (stdSimplex.const 0 0 (op ⦋0⦌))) = SSet.yonedaEquiv y₁
      simp only [h1', ↓reduceIte]
      exact congrArg (y₁.app (op ⦋0⦌)) hConstId
    rw [hL, hR] at h1
    exact h1
  exact SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv σ) hSrc hTgt)

/-! ### Section 3: Sheaves of Kan complexes, strong `k`-connectivity (`7.2.4.8`), and Remarks `7.2.4.9`, `7.2.4.11` -/

/-- A presheaf of simplicial sets `F : (Opens X)ᵒᵖ ⥤ SSet.{v}` on a topological space `X` is a
*Heyting sheaf of Kan complexes* (matching `U(X)ᵒᵖ → Kan` in HTT §7.2.4) if:
1. every value `F(U)` is a Kan complex;
2. `F(⊥)` is weakly contractible;
3. for every pair of compact open subsets `U, W : Opens X`, the Mayer–Vietoris square
   `F(U ⊔ W) → F(U), F(W) → F(U ⊓ W)` is homotopy Cartesian. -/
structure IsHeytingKanSheaf {X : Type u} [TopologicalSpace X]
    (F : (Opens X)ᵒᵖ ⥤ SSet.{v}) : Prop where
  /-- Every section simplicial set is a Kan complex. -/
  kan : ∀ U : Opens X, (F.obj (op U)).KanComplex
  /-- Sections over the empty open set form a weakly contractible Kan complex. -/
  empty_contractible : IsWeaklyContractible (F.obj (op ⊥))
  /-- Mayer–Vietoris homotopy pullback property on compact open subsets. -/
  mayerVietoris : ∀ (U W : Opens X), IsCompact (U : Set X) → IsCompact (W : Set X) →
    IsHomotopyCartesian
      (F.map (homOfLE le_sup_left : U ⟶ U ⊔ W).op)
      (F.map (homOfLE le_sup_right : W ⟶ U ⊔ W).op)
      (F.map (homOfLE inf_le_left : U ⊓ W ⟶ U).op)
      (F.map (homOfLE inf_le_right : U ⊓ W ⟶ W).op)

/-- **HTT §6.5.1 / Corollary `7.2.4.16` (`k`-connective Kan complex).**
A simplicial set `S` is `k`-connective (for `k : ℤ`) if every map `∂Δ[m] ⟶ S` with `(m : ℤ) ≤ k`
extends to `Δ[m] ⟶ S` (vacuous for `k < 0`; nonempty for `k = 0`; connected for `k = 1`). -/
@[expose]
def IsKanConnective (S : SSet.{v}) (k : ℤ) : Prop :=
  ∀ (m : ℕ), (m : ℤ) ≤ k → ∀ ζ : (∂Δ[m] : SSet.{v}) ⟶ S,
    ∃ η : (Δ[m] : SSet.{v}) ⟶ S, (boundary m).ι ≫ η = ζ

/-- **HTT Remark `7.2.4.11` (local `k`-connectivity).**
A presheaf `F : (Opens X)ᵒᵖ ⥤ SSet.{v}` is (locally) `k`-connective if for every compact open
`U : Opens X`, every `m : ℕ` with `(m : ℤ) ≤ k`, and every `ζ : ∂Δ[m] ⟶ F(U)`, there exists an open
cover `{Uα}` of `U` on which `ζ` extends to `Δ[m] ⟶ F(Uα)`. -/
@[expose]
def IsLocallyKanConnective {X : Type u} [TopologicalSpace X]
    (F : (Opens X)ᵒᵖ ⥤ SSet.{v}) (k : ℤ) : Prop :=
  ∀ (U : Opens X), IsCompact (U : Set X) →
    ∀ (m : ℕ), (m : ℤ) ≤ k → ∀ ζ : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op U),
      ∃ (ι : Type u) (Uα : ι → Opens X) (hLe : ∀ α, Uα α ≤ U),
        (⋃ α, (Uα α : Set X)) = (U : Set X) ∧
        ∀ α, ∃ η : (Δ[m] : SSet.{v}) ⟶ F.obj (op (Uα α)),
          (boundary m).ι ≫ η = ζ ≫ F.map (homOfLE (hLe α)).op

/-- **HTT Definition `7.2.4.8` (strong `k`-connectivity on a compact open `V ⊆ X`).**
Let `X` be a Heyting space, `V : CompactOpens X`, `F : (Opens V)ᵒᵖ ⥤ SSet.{v}`, and `k : ℤ`.
`F` is *strongly `k`-connective* (relative to the ambient space `X`) if for every compact open
`U : Opens V`, every `m : ℕ`, and every `ζ : ∂Δ[m] ⟶ F(U)`, there exists a cocompact closed subset
`K ⊆ U` (in `V`) whose ambient closure `closure ((↑) '' K) ⊆ X` has Heyting dimension `< m - k`,
an open cover `{Uα}` of `U \ K` in `V`, and extensions `ηα : Δ[m] ⟶ F(Uα)` of `ζ|_{Uα}`. -/
@[expose]
def IsStronglyConnectiveIn {X : Type u} [TopologicalSpace X] (V : CompactOpens X)
    (F : (Opens V)ᵒᵖ ⥤ SSet.{v}) (k : ℤ) : Prop :=
  ∀ (U : Opens V), IsCompact (U : Set V) →
    ∀ (m : ℕ) (ζ : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op U)),
      ∃ (K : Set V), IsCocompactClosedIn (U : Set V) K ∧
        HasHeytingDimLTInt (closure ((↑) '' K : Set X) : Set X) ((m : ℤ) - k) ∧
        ∃ (ι : Type u) (Uα : ι → Opens V) (hLe : ∀ α, Uα α ≤ U),
          (⋃ α, (Uα α : Set V)) = (U : Set V) \ K ∧
          ∀ α, ∃ η : (Δ[m] : SSet.{v}) ⟶ F.obj (op (Uα α)),
            (boundary m).ι ≫ η = ζ ≫ F.map (homOfLE (hLe α)).op

/-- Global specialization of HTT Definition `7.2.4.8` for a sheaf `F : (Opens X)ᵒᵖ ⥤ SSet.{v}` on
the whole Heyting space `X`. -/
@[expose]
def IsStronglyConnective {X : Type u} [TopologicalSpace X]
    (F : (Opens X)ᵒᵖ ⥤ SSet.{v}) (k : ℤ) : Prop :=
  ∀ (U : Opens X), IsCompact (U : Set X) →
    ∀ (m : ℕ) (ζ : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op U)),
      ∃ (K : Set X), IsCocompactClosedIn (U : Set X) K ∧
        HasHeytingDimLTInt (closure K : Set X) ((m : ℤ) - k) ∧
        ∃ (ι : Type u) (Uα : ι → Opens X) (hLe : ∀ α, Uα α ≤ U),
          (⋃ α, (Uα α : Set X)) = (U : Set X) \ K ∧
          ∀ α, ∃ η : (Δ[m] : SSet.{v}) ⟶ F.obj (op (Uα α)),
            (boundary m).ι ≫ η = ζ ≫ F.map (homOfLE (hLe α)).op

/-- Transport of a presheaf along a homeomorphism `e : X ≃ₜ Y`. -/
@[expose]
def transportSheaf {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (F : (Opens Y)ᵒᵖ ⥤ SSet.{v}) : (Opens X)ᵒᵖ ⥤ SSet.{v} :=
  (OrderHomClass.mono (Opens.comap (⟨e.symm, e.symm.continuous⟩ : C(Y, X)))).functor.op ⋙ F

/-- Restriction of a presheaf on `W : CompactOpens X` to a smaller compact open `V ⊆ W`. -/
@[expose]
def openInclusionMap {X : Type u} [TopologicalSpace X] {V W : CompactOpens X}
    (_hVW : (V : Set X) ⊆ (W : Set X)) :
    Opens V →o Opens W where
  toFun U :=
    ⟨(↑) ⁻¹' ((↑) '' (U : Set V) : Set X),
      (V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ U.isOpen).preimage continuous_subtype_val⟩
  monotone' _ _ hle := fun _ hx ↦ Set.image_mono hle hx

/-- Restricting a presheaf `F : (Opens W)ᵒᵖ ⥤ SSet.{v}` along `V ⊆ W`. -/
@[expose]
def restrictSheaf {X : Type u} [TopologicalSpace X] {V W : CompactOpens X}
    (hVW : (V : Set X) ⊆ (W : Set X)) (F : (Opens W)ᵒᵖ ⥤ SSet.{v}) :
    (Opens V)ᵒᵖ ⥤ SSet.{v} :=
  (openInclusionMap hVW).monotone.functor.op ⋙ F

/-- `openInclusionMap hVW` preserves compactness of opens. -/
private theorem isCompact_openInclusionMap {X : Type u} [TopologicalSpace X]
    {V W : CompactOpens X} (hVW : (V : Set X) ⊆ (W : Set X)) {U : Opens V}
    (hUc : IsCompact (U : Set V)) :
    IsCompact ((openInclusionMap hVW U : Opens W) : Set W) := by
  have hEq : ((↑) '' ((openInclusionMap hVW U : Opens W) : Set W) : Set X) =
      ((↑) '' (U : Set V) : Set X) := by
    ext x
    constructor
    · rintro ⟨w, ⟨v, hvU, hvw⟩, rfl⟩; exact ⟨v, hvU, hvw⟩
    · rintro ⟨v, hvU, rfl⟩; exact ⟨⟨v.1, hVW v.2⟩, ⟨v, hvU, rfl⟩, rfl⟩
  exact Topology.IsInducing.subtypeVal.isCompact_iff.2 (hEq ▸ hUc.image continuous_subtype_val)

/-- Restricting a Heyting sheaf of Kan complexes to a smaller compact open `V ⊆ W` yields a
Heyting sheaf of Kan complexes. -/
theorem IsHeytingKanSheaf.restrict {X : Type u} [TopologicalSpace X]
    {V W : CompactOpens X} (hVW : (V : Set X) ⊆ (W : Set X)) {F : (Opens W)ᵒᵖ ⥤ SSet.{v}}
    (hF : IsHeytingKanSheaf F) : IsHeytingKanSheaf (restrictSheaf hVW F) where
  kan U := hF.kan (openInclusionMap hVW U)
  empty_contractible := by
    have hBot : openInclusionMap hVW ⊥ = ⊥ := by
      ext w
      change w.1 ∈ ((↑) '' (∅ : Set V) : Set X) ↔ False
      simp
    change IsWeaklyContractible (F.obj (op (openInclusionMap hVW ⊥)))
    rw [hBot]
    exact hF.empty_contractible
  mayerVietoris U₁ U₂ hU₁ hU₂ := by
    have hSup : openInclusionMap hVW U₁ ⊔ openInclusionMap hVW U₂ =
        openInclusionMap hVW (U₁ ⊔ U₂) := by
      ext w
      change (w.1 ∈ ((↑) '' (U₁ : Set V) : Set X) ∨ w.1 ∈ ((↑) '' (U₂ : Set V) : Set X)) ↔
        w.1 ∈ ((↑) '' ((U₁ : Set V) ∪ (U₂ : Set V)) : Set X)
      rw [Set.image_union]; rfl
    have hInf : openInclusionMap hVW U₁ ⊓ openInclusionMap hVW U₂ =
        openInclusionMap hVW (U₁ ⊓ U₂) := by
      ext w
      change (w.1 ∈ ((↑) '' (U₁ : Set V) : Set X) ∧ w.1 ∈ ((↑) '' (U₂ : Set V) : Set X)) ↔
        w.1 ∈ ((↑) '' ((U₁ : Set V) ∩ (U₂ : Set V)) : Set X)
      rw [Set.image_inter Subtype.val_injective]; rfl
    have hMV := hF.mayerVietoris (openInclusionMap hVW U₁) (openInclusionMap hVW U₂)
      (isCompact_openInclusionMap hVW hU₁) (isCompact_openInclusionMap hVW hU₂)
    have hTrans : ∀ (S₁ S₂ : Opens W) (h₁ : openInclusionMap hVW U₁ ⊔ openInclusionMap hVW U₂ = S₁)
        (h₂ : openInclusionMap hVW U₁ ⊓ openInclusionMap hVW U₂ = S₂)
        (h1L : openInclusionMap hVW U₁ ≤ S₁) (h1R : openInclusionMap hVW U₂ ≤ S₁)
        (h2L : S₂ ≤ openInclusionMap hVW U₁) (h2R : S₂ ≤ openInclusionMap hVW U₂),
        IsHomotopyCartesian (F.map (homOfLE h1L).op) (F.map (homOfLE h1R).op)
          (F.map (homOfLE h2L).op) (F.map (homOfLE h2R).op) := by
      rintro _ _ rfl rfl _ _ _ _
      exact hMV
    exact hTrans _ _ hSup hInf _ _ _ _

/-- Restriction of a strongly `k`-connective sheaf from `W` to `V ⊆ W` stays strongly
`k`-connective. -/
theorem IsStronglyConnectiveIn.restrict {X : Type u} [TopologicalSpace X]
    {V W : CompactOpens X} (hVW : (V : Set X) ⊆ (W : Set X)) {F : (Opens W)ᵒᵖ ⥤ SSet.{v}} {k : ℤ}
    (hF : IsStronglyConnectiveIn W F k) :
    IsStronglyConnectiveIn V (restrictSheaf hVW F) k := by
  intro U hUc m ζ
  let U' : Opens W := openInclusionMap hVW U
  have hU'c : IsCompact (U' : Set W) := isCompact_openInclusionMap hVW hUc
  let ζ' : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op U') := ζ
  obtain ⟨K', hK', hDimK', ι, Uα', hLe', hCov', hExt'⟩ := hF U' hU'c m ζ'
  let incl : V → W := Set.inclusion hVW
  let K : Set V := incl ⁻¹' K'
  have hInclImg : ((↑) '' K : Set X) = ((↑) '' K' : Set X) := by
    ext x
    constructor
    · rintro ⟨v, hvK, rfl⟩; exact ⟨incl v, hvK, rfl⟩
    · rintro ⟨w, hwK', rfl⟩
      obtain ⟨v, _, hvw⟩ := hK'.1 hwK'
      have hwEq : incl v = w := Subtype.ext hvw
      exact ⟨v, by change incl v ∈ K'; rwa [hwEq], hvw⟩
  have hDiffEq : ((U : Set V) \ K) = incl ⁻¹' ((U' : Set W) \ K') := by
    ext v
    constructor
    · rintro ⟨hvU, hvNotK⟩; exact ⟨⟨v, hvU, rfl⟩, hvNotK⟩
    · rintro ⟨⟨v', hv'U, hv'v⟩, hvNotK⟩
      exact ⟨(Subtype.ext hv'v : v' = v) ▸ hv'U, hvNotK⟩
  have hK : IsCocompactClosedIn (U : Set V) K := by
    refine ⟨fun v hvK ↦ ?_, ?_, ?_⟩
    · obtain ⟨v', hv'U, hv'v⟩ := hK'.1 hvK
      exact (Subtype.ext hv'v : v' = v) ▸ hv'U
    · rw [hDiffEq]
      exact hK'.2.1.preimage (continuous_subtype_val.subtype_mk _)
    · have hImg : ((↑) '' ((U : Set V) \ K) : Set X) = ((↑) '' ((U' : Set W) \ K') : Set X) := by
        ext x
        constructor
        · rintro ⟨v, ⟨hvU, hvNotK⟩, rfl⟩
          exact ⟨incl v, ⟨⟨v, hvU, rfl⟩, hvNotK⟩, rfl⟩
        · rintro ⟨w, ⟨⟨v, hvU, hvw⟩, hwNotK'⟩, rfl⟩
          have hwEq : incl v = w := Subtype.ext hvw
          exact ⟨v, ⟨hvU, fun hvK ↦ hwNotK' (hwEq ▸ hvK)⟩, hvw⟩
      exact Topology.IsInducing.subtypeVal.isCompact_iff.2
        (hImg ▸ hK'.2.2.image continuous_subtype_val)
  let Uα : ι → Opens V := fun α ↦
    ⟨incl ⁻¹' (Uα' α : Set W), (Uα' α).isOpen.preimage (continuous_subtype_val.subtype_mk _)⟩
  have hLe : ∀ α, Uα α ≤ U := fun α v hv ↦ by
    obtain ⟨v', hv'U, hv'v⟩ := hLe' α hv
    exact (Subtype.ext hv'v : v' = v) ▸ hv'U
  have hUαEq : ∀ α, openInclusionMap hVW (Uα α) = Uα' α := fun α ↦ by
    ext w
    constructor
    · rintro ⟨v, hv, hvw⟩
      have hwEq : incl v = w := Subtype.ext hvw
      rw [← hwEq]; exact hv
    · intro hw
      obtain ⟨v, _, hvw⟩ := hLe' α hw
      have hwEq : incl v = w := Subtype.ext hvw
      exact ⟨v, by change incl v ∈ Uα' α; rwa [hwEq], hvw⟩
  refine ⟨K, hK, by rwa [hInclImg], ι, Uα, hLe, ?_, fun α ↦ ?_⟩
  · ext v
    have hxCov := Set.ext_iff.mp hCov' (incl v)
    simp only [Set.mem_iUnion, Set.mem_sdiff] at hxCov ⊢
    change (∃ i, incl v ∈ (Uα' i : Set W)) ↔ v ∈ U ∧ incl v ∉ K'
    rw [hxCov]
    constructor
    · rintro ⟨⟨v', hv'U, hv'v⟩, hvNotK⟩
      exact ⟨(Subtype.ext hv'v : v' = v) ▸ hv'U, hvNotK⟩
    · rintro ⟨hvU, hvNotK⟩; exact ⟨⟨v, hvU, rfl⟩, hvNotK⟩
  · obtain ⟨η, hη⟩ := hExt' α
    refine ⟨η ≫ F.map (eqToIso (hUαEq α)).hom.op, ?_⟩
    change (boundary m).ι ≫ η ≫ F.map (eqToIso (hUαEq α)).hom.op =
      ζ' ≫ F.map (homOfLE _).op
    rw [← Category.assoc, hη, Category.assoc, ← F.map_comp]
    rfl

/-- Equivalence between `IsStronglyConnective` on `X` and `IsStronglyConnectiveIn ⊤` via the
canonical homeomorphism `(⊤ : CompactOpens X) ≃ₜ X`. -/
theorem isStronglyConnective_iff_in_top {X : Type u} [TopologicalSpace X] [IsHeytingSpace X]
    (F : (Opens X)ᵒᵖ ⥤ SSet.{v}) (k : ℤ) :
    IsStronglyConnective F k ↔
      IsStronglyConnectiveIn (⊤ : CompactOpens X)
        (transportSheaf (Homeomorph.Set.univ X) F) k := by
  let e : ((⊤ : CompactOpens X) : Set X) ≃ₜ X := Homeomorph.Set.univ X
  have heVal : ∀ x : (⊤ : CompactOpens X), e x = (x : X) := fun _ ↦ rfl
  constructor
  · intro hF U hUc m ζ
    let U' : Opens X := Opens.comap (⟨e.symm, e.symm.continuous⟩ : C(_, _)) U
    have hU'c : IsCompact (U' : Set X) := by
      have hEq : (U' : Set X) = ((↑) '' (U : Set (⊤ : CompactOpens X)) : Set X) := by
        ext x
        simp only [U', Opens.coe_comap, Set.mem_preimage, Set.mem_image, Subtype.exists]
        exact ⟨fun h ↦ ⟨x, trivial, h, rfl⟩, fun ⟨y, _, hy, h⟩ ↦ h ▸ hy⟩
      rw [hEq]
      exact hUc.image continuous_subtype_val
    let ζ' : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op U') := ζ
    obtain ⟨K', hK', hDimK', ι, Uα', hLe', hCov', hExt'⟩ := hF U' hU'c m ζ'
    let K : Set (⊤ : CompactOpens X) := e ⁻¹' K'
    have hKImg : ((↑) '' K : Set X) = K' := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, K]
      exact ⟨fun ⟨y, _, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨x, trivial, hx, rfl⟩⟩
    have hK : IsCocompactClosedIn (U : Set (⊤ : CompactOpens X)) K := by
      refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
      · have hxU' : (x : X) ∈ (U' : Set X) := hK'.1 hx
        exact hxU'
      · have hEq : (U : Set (⊤ : CompactOpens X)) \ K = e ⁻¹' ((U' : Set X) \ K') := by
          ext x; rfl
        rw [hEq]
        exact hK'.2.1.preimage e.continuous
      · have hEq : (U : Set (⊤ : CompactOpens X)) \ K = e.symm '' ((U' : Set X) \ K') := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_image, K]
          exact ⟨fun h ↦ ⟨x.1, h, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by cases hyx; exact hy⟩
        rw [hEq]
        exact hK'.2.2.image e.symm.continuous
    let Uα : ι → Opens (⊤ : CompactOpens X) := fun α ↦ Opens.comap (⟨e, e.continuous⟩ : C(_, _)) (Uα' α)
    have hLe : ∀ α, Uα α ≤ U := fun α x hx ↦ hLe' α hx
    refine ⟨K, hK, by rwa [hKImg], ι, Uα, hLe, ?_, fun α ↦ ?_⟩
    · ext x
      have hxCov := Set.ext_iff.mp hCov' x.1
      simp only [Set.mem_iUnion, Set.mem_sdiff] at hxCov ⊢
      exact hxCov
    · obtain ⟨η, hη⟩ := hExt' α
      have hMapEq : Opens.comap (⟨e.symm, e.symm.continuous⟩ : C(_, _)) (Uα α) = Uα' α := by
        ext x; rfl
      refine ⟨η ≫ F.map (eqToIso hMapEq).hom.op, ?_⟩
      change (boundary m).ι ≫ η ≫ F.map (eqToIso hMapEq).hom.op =
        ζ' ≫ F.map (homOfLE _).op
      rw [← Category.assoc, hη, Category.assoc, ← F.map_comp]
      rfl
  · intro hF U hUc m ζ
    let U' : Opens (⊤ : CompactOpens X) := Opens.comap (⟨e, e.continuous⟩ : C(_, _)) U
    have hU'c : IsCompact (U' : Set (⊤ : CompactOpens X)) := by
      have hEq : (U' : Set (⊤ : CompactOpens X)) = e.symm '' (U : Set X) := by
        ext x
        simp only [U', Opens.coe_comap, Set.mem_preimage, Set.mem_image]
        exact ⟨fun h ↦ ⟨x.1, h, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by cases hyx; exact hy⟩
      rw [hEq]
      exact hUc.image e.symm.continuous
    have hMapU : Opens.comap (⟨e.symm, e.symm.continuous⟩ : C(_, _)) U' = U := by ext x; rfl
    let ζ' : (∂Δ[m] : SSet.{v}) ⟶ (transportSheaf e F).obj (op U') :=
      ζ ≫ F.map (eqToIso hMapU).hom.op
    obtain ⟨K', hK', hDimK', ι, Uα', hLe', hCov', hExt'⟩ := hF U' hU'c m ζ'
    let K : Set X := ((↑) '' K' : Set X)
    have hK : IsCocompactClosedIn (U : Set X) K := by
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩; exact hK'.1 hx
      · have hEq : (U : Set X) \ K = e.symm ⁻¹' ((U' : Set (⊤ : CompactOpens X)) \ K') := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_image, Subtype.exists, K]
          constructor
          · rintro ⟨hxU, hxNotK⟩
            exact ⟨hxU, fun hxK' ↦ hxNotK ⟨x, trivial, hxK', rfl⟩⟩
          · rintro ⟨hxU, hxNotK⟩
            exact ⟨hxU, fun ⟨y, _, hyK', hyx⟩ ↦ hxNotK (by subst hyx; exact hyK')⟩
        rw [hEq]
        exact hK'.2.1.preimage e.symm.continuous
      · have hEq : (U : Set X) \ K = ((↑) '' ((U' : Set (⊤ : CompactOpens X)) \ K') : Set X) := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_image, Subtype.exists, K]
          constructor
          · rintro ⟨hxU, hxNotK⟩
            exact ⟨x, trivial, ⟨hxU, fun hxK' ↦ hxNotK ⟨x, trivial, hxK', rfl⟩⟩, rfl⟩
          · rintro ⟨y, _, ⟨hyU, hyNotK⟩, rfl⟩
            exact ⟨hyU, fun ⟨z, _, hzK', hzy⟩ ↦ hyNotK (by subst hzy; exact hzK')⟩
        rw [hEq]
        exact hK'.2.2.image continuous_subtype_val
    let Uα : ι → Opens X := fun α ↦ Opens.comap (⟨e.symm, e.symm.continuous⟩ : C(_, _)) (Uα' α)
    have hLe : ∀ α, Uα α ≤ U := fun α x hx ↦ hLe' α hx
    refine ⟨K, hK, hDimK', ι, Uα, hLe, ?_, fun α ↦ ?_⟩
    · ext x
      have hxCov := Set.ext_iff.mp hCov' ⟨x, trivial⟩
      simp only [Set.mem_iUnion, Set.mem_sdiff] at hxCov ⊢
      change (∃ i, (⟨x, trivial⟩ : (⊤ : CompactOpens X)) ∈ (Uα' i : Set (⊤ : CompactOpens X))) ↔
        x ∈ U ∧ x ∉ K
      rw [hxCov]
      constructor
      · rintro ⟨hxU, hxNotK⟩
        exact ⟨hxU, fun ⟨y, hyK', hyx⟩ ↦ hxNotK (by
          have : y = ⟨x, trivial⟩ := Subtype.ext hyx
          exact this ▸ hyK')⟩
      · rintro ⟨hxU, hxNotK⟩
        exact ⟨hxU, fun hxK' ↦ hxNotK ⟨(⟨x, trivial⟩ : (⊤ : CompactOpens X)), hxK', rfl⟩⟩
    · obtain ⟨η, hη⟩ := hExt' α
      refine ⟨η, ?_⟩
      change (boundary m).ι ≫ η = _
      rw [hη]
      change (ζ ≫ F.map (eqToIso hMapU).hom.op) ≫ F.map (homOfLE _).op =
        ζ ≫ F.map (homOfLE (hLe α)).op
      rw [Category.assoc, ← F.map_comp]
      rfl

/-- Transport of a Heyting sheaf of Kan complexes along a homeomorphism preserves
`IsHeytingKanSheaf`. -/
theorem IsHeytingKanSheaf.transport {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {F : (Opens Y)ᵒᵖ ⥤ SSet.{v}} (hF : IsHeytingKanSheaf F) :
    IsHeytingKanSheaf (transportSheaf e F) where
  kan U := hF.kan (Opens.comap (⟨e.symm, e.symm.continuous⟩ : C(_, _)) U)
  empty_contractible := by
    have hBot : Opens.comap (⟨e.symm, e.symm.continuous⟩ : C(_, _)) ⊥ = ⊥ := by ext x; simp
    change IsWeaklyContractible (F.obj (op (Opens.comap (⟨e.symm, e.symm.continuous⟩ : C(_, _)) ⊥)))
    rw [hBot]
    exact hF.empty_contractible
  mayerVietoris U₁ U₂ hU₁ hU₂ := by
    have hComp : ∀ U : Opens X, IsCompact (U : Set X) →
        IsCompact ((Opens.comap (⟨e.symm, e.symm.continuous⟩ : C(_, _)) U : Opens Y) : Set Y) := fun U hU ↦ by
      have hEq : (Opens.comap (⟨e.symm, e.symm.continuous⟩ : C(_, _)) U : Set Y) = e '' (U : Set X) := by
        ext y
        simp only [Opens.coe_comap, Set.mem_preimage, Set.mem_image]
        exact ⟨fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩,
          fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa using hx⟩
      rw [hEq]
      exact hU.image e.continuous
    exact hF.mayerVietoris (Opens.comap (⟨e.symm, e.symm.continuous⟩ : C(_, _)) U₁) (Opens.comap (⟨e.symm, e.symm.continuous⟩ : C(_, _)) U₂)
      (hComp U₁ hU₁) (hComp U₂ hU₂)

/-- **HTT Remark `7.2.4.11` (part 1).** Every strongly `k`-connective sheaf `F` on `V ⊆ X` is
(locally) `k`-connective. -/
theorem IsStronglyConnectiveIn.isLocallyKanConnective {X : Type u} [TopologicalSpace X]
    {V : CompactOpens X} {F : (Opens V)ᵒᵖ ⥤ SSet.{v}} {k : ℤ}
    (hF : IsStronglyConnectiveIn V F k) : IsLocallyKanConnective F k := by
  intro U hUc m hm ζ
  obtain ⟨K, _, hDim, ι, Uα, hLe, hCov, hExt⟩ := hF U hUc m ζ
  have hNonpos : (m : ℤ) - k ≤ 0 := by omega
  have hEmpty : IsEmpty (closure ((↑) '' K : Set X) : Set X) :=
    (hasHeytingDimLTInt_of_nonpos hNonpos).1 hDim
  have hKEmpty : K = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hxK
    exact hEmpty.false ⟨x.1, subset_closure ⟨x, hxK, rfl⟩⟩
  rw [hKEmpty, Set.sdiff_empty] at hCov
  exact ⟨ι, Uα, hLe, hCov, hExt⟩

/-- **HTT Remark `7.2.4.11` (part 2).** If `X` is a Heyting space of Heyting dimension `≤ n` and
`F` is a (locally) `k`-connective sheaf on a compact open `V ⊆ X`, then `F` is strongly
`(k - n)`-connective. -/
theorem IsLocallyKanConnective.isStronglyConnectiveIn_sub {X : Type u} [TopologicalSpace X]
    [IsHeytingSpace X] {n : ℕ} (hDimX : HasHeytingDimLE X (n : Ordinal.{u}))
    {V : CompactOpens X} {F : (Opens V)ᵒᵖ ⥤ SSet.{v}} {k : ℤ}
    (hF : IsLocallyKanConnective F k) : IsStronglyConnectiveIn V F (k - n) := by
  intro U hUc m ζ
  by_cases hm : (m : ℤ) ≤ k
  · obtain ⟨ι, Uα, hLe, hCov, hExt⟩ := hF U hUc m hm ζ
    have hClEmpty : IsEmpty (closure ((↑) '' (∅ : Set V) : Set X) : Set X) := by
      simp only [Set.image_empty, closure_empty, Set.isEmpty_coe_sort]
    exact ⟨∅, isCocompactClosedIn_empty U.isOpen hUc,
      hasHeytingDimLTInt_of_isEmpty _ _, ι, Uα, hLe,
      by rwa [Set.sdiff_empty], hExt⟩
  · -- For `m > k`, take `K = U`; then `closure U` is cocompact closed in `X` of dim `≤ n < m - (k - n)`.
    have hBound : (n : ℤ) + 1 ≤ (m : ℤ) - (k - n) := by omega
    have hUoX : IsOpen ((↑) '' (U : Set V) : Set X) :=
      V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ U.isOpen
    have hUcX : IsCompact ((↑) '' (U : Set V) : Set X) := hUc.image continuous_subtype_val
    have hClCocomp : IsCocompactClosed (closure ((↑) '' (U : Set V) : Set X)) :=
      (isCocompactClosedIn_self ((↑) '' (U : Set V) : Set X)).isCocompactClosed_closure hUoX hUcX
    have hDimCl : HasHeytingDimLTInt (closure ((↑) '' (U : Set V) : Set X) : Set X)
        ((m : ℤ) - (k - n)) :=
      ((hasHeytingDimLTInt_nat_succ n).2 (hDimX.of_cocompactClosed hClCocomp)).mono hBound
    refine ⟨(U : Set V), isCocompactClosedIn_self _, hDimCl, PEmpty.{u + 1},
      PEmpty.elim, fun α ↦ PEmpty.elim α, ?_, fun α ↦ PEmpty.elim α⟩
    simp only [Set.iUnion_of_empty, Set.sdiff_self]

/-- **HTT Remark `7.2.4.11` (global version).** On a Heyting space `X` of Heyting dimension `≤ n`,
every (locally) `k`-connective sheaf `F` on `X` is strongly `(k - n)`-connective. -/
theorem IsLocallyKanConnective.isStronglyConnective_sub {X : Type u} [TopologicalSpace X]
    [IsHeytingSpace X] {n : ℕ} (hDimX : HasHeytingDimLE X (n : Ordinal.{u}))
    {F : (Opens X)ᵒᵖ ⥤ SSet.{v}} {k : ℤ} (hF : IsLocallyKanConnective F k) :
    IsStronglyConnective F (k - n) := by
  intro U hUc m ζ
  by_cases hm : (m : ℤ) ≤ k
  · obtain ⟨ι, Uα, hLe, hCov, hExt⟩ := hF U hUc m hm ζ
    have : IsEmpty (closure (∅ : Set X) : Set X) := by simp
    exact ⟨∅, isCocompactClosedIn_empty U.isOpen hUc,
      hasHeytingDimLTInt_of_isEmpty _ _, ι, Uα, hLe, by rwa [Set.sdiff_empty], hExt⟩
  · have hBound : (n : ℤ) + 1 ≤ (m : ℤ) - (k - n) := by omega
    have hClCocomp : IsCocompactClosed (closure (U : Set X)) :=
      (isCocompactClosedIn_self (U : Set X)).isCocompactClosed_closure U.isOpen hUc
    have hDimCl : HasHeytingDimLTInt (closure (U : Set X) : Set X) ((m : ℤ) - (k - n)) :=
      ((hasHeytingDimLTInt_nat_succ n).2 (hDimX.of_cocompactClosed hClCocomp)).mono hBound
    refine ⟨(U : Set X), isCocompactClosedIn_self _, hDimCl, PEmpty.{u + 1},
      PEmpty.elim, fun α ↦ PEmpty.elim α, ?_, fun α ↦ PEmpty.elim α⟩
    simp only [Set.iUnion_of_empty, Set.sdiff_self]

open Classical in
/-- The constant sheaf of a simplicial set `S` on a topological space `X`: sends `⊥` to `Δ[0]` and
every nonempty open `U` to `S`. -/
@[expose]
def constantSheafOnSingleton {X : Type u} [TopologicalSpace X] (S : SSet.{v}) :
    (Opens X)ᵒᵖ ⥤ SSet.{v} where
  obj U := if U.unop = ⊥ then Δ[0] else S
  map {U V} f :=
    if hV : V.unop = ⊥ then
      stdSimplex.isTerminalObj₀.from _ ≫ eqToHom (by simp [hV])
    else
      have hU : U.unop ≠ ⊥ := fun h ↦ hV (le_bot_iff.mp (h ▸ f.unop.le))
      eqToHom (by simp [hU, hV])
  map_id U := by
    dsimp only
    split_ifs with h
    · have hTerm : IsTerminal (if U.unop = ⊥ then (Δ[0] : SSet.{v}) else S) := by
        simpa [h] using stdSimplex.isTerminalObj₀.{v}
      exact hTerm.hom_ext _ _
    · simp
  map_comp {U V W} f g := by
    dsimp only
    by_cases hW : W.unop = ⊥
    · have hTerm : IsTerminal (if W.unop = ⊥ then (Δ[0] : SSet.{v}) else S) := by
        simpa [hW] using stdSimplex.isTerminalObj₀.{v}
      exact hTerm.hom_ext _ _
    · have hV : V.unop ≠ ⊥ := fun h ↦ hW (le_bot_iff.mp (h ▸ g.unop.le))
      have hU : U.unop ≠ ⊥ := fun h ↦ hV (le_bot_iff.mp (h ▸ f.unop.le))
      simp [hW, hV, hU]

/-- **HTT Remark `7.2.4.9` (ambient-space dependence of strong `k`-connectivity).**
Consider the 2-point Sierpiński space `SierpinskiTwo` (`{1}` compact open, `{0}` closed) and its
compact open singleton `V = {1}`, together with the constant sheaf `F` with stalk `S⁰ = ∂Δ[1]` on
`V`. Then:
1. Inside the ambient space `V` itself (`V` as a Heyting space of dimension `0`), `F` IS strongly
   `0`-connective;
2. Inside the ambient space `X = SierpinskiTwo` (where `closure {1} = SierpinskiTwo` has Heyting
   dimension `1`), `F` is NOT strongly `0`-connective! -/
theorem sierpinskiTwo_strongConnectivity_depends_on_ambient :
    let V : CompactOpens SierpinskiTwo.{0} :=
      ⟨{SierpinskiTwo.openPt}, SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.2.2.2.1,
        isCompact_singleton⟩
    let F : (Opens V)ᵒᵖ ⥤ SSet.{0} := constantSheafOnSingleton (∂Δ[1] : SSet.{0})
    IsStronglyConnective F 0 ∧ ¬ IsStronglyConnectiveIn V F 0 := by
  dsimp only
  have hSierp := SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.{0}
  have : IsHeytingSpace SierpinskiTwo.{0} := hSierp.1
  let V : CompactOpens SierpinskiTwo.{0} :=
    ⟨{SierpinskiTwo.openPt}, hSierp.2.2.2.1, isCompact_singleton⟩
  let F : (Opens V)ᵒᵖ ⥤ SSet.{0} := constantSheafOnSingleton (∂Δ[1] : SSet.{0})
  have hSubV : Subsingleton V := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (ha.trans hb.symm)⟩
  have hDimV : HasHeytingDimLE V ((0 : ℕ) : Ordinal.{0}) := by
    rw [Nat.cast_zero, hasHeytingDimLE_zero_iff]
    intro U _ _
    by_cases hU : U.Nonempty
    · obtain ⟨x, hx⟩ := hU
      have hUniv : U = Set.univ := by
        ext y; simp only [Set.mem_univ, iff_true]; rwa [Subsingleton.elim y x]
      rw [hUniv]; exact isClopen_univ
    · rw [Set.not_nonempty_iff_eq_empty.mp hU]; exact isClopen_empty
  have hF0 : IsLocallyKanConnective F 0 := by
    intro U _ m hm ζ
    have hm0 : m = 0 := by omega
    subst hm0
    refine ⟨PUnit.{1}, fun _ ↦ U, fun _ ↦ le_rfl, Set.iUnion_const (U : Set V), fun _ ↦ ?_⟩
    by_cases hBot : U = ⊥
    · refine ⟨eqToHom (by simp [F, constantSheafOnSingleton, hBot]), ?_⟩
      exact isInitialBoundaryZero.hom_ext _ _
    · let v0 : (Δ[0] : SSet.{0}) ⟶ (∂Δ[1] : SSet.{0}) :=
        SSet.yonedaEquiv.symm ⟨stdSimplex.obj₀Equiv.symm (0 : Fin 2),
          by simp [boundary_obj_eq_univ 0 1 (by omega)]⟩
      refine ⟨v0 ≫ eqToHom (by simp [F, constantSheafOnSingleton, hBot]), ?_⟩
      exact isInitialBoundaryZero.hom_ext _ _
  have : IsHeytingSpace V := IsHeytingSpace.of_compactOpen V.isOpen V.isCompact
  refine ⟨by simpa only [Nat.cast_zero, sub_zero] using hF0.isStronglyConnective_sub hDimV, ?_⟩
  intro hStrong
  have hTopNeBot : (⊤ : Opens V) ≠ ⊥ := by
    intro h
    have hMem : (⟨SierpinskiTwo.openPt, rfl⟩ : V) ∈ (⊥ : Opens V) := h ▸ trivial
    exact hMem
  let ζ : (∂Δ[1] : SSet.{0}) ⟶ F.obj (op (⊤ : Opens V)) :=
    eqToHom (by simp [F, constantSheafOnSingleton, hTopNeBot])
  obtain ⟨K, _, hDimK, ι, Uα, hLe, hCov, hExt⟩ :=
    hStrong ⊤ isCompact_univ 1 ζ
  by_cases hKEmpty : K = ∅
  · rw [hKEmpty, Set.sdiff_empty] at hCov
    have hMem : (⟨SierpinskiTwo.openPt, rfl⟩ : V) ∈ ⋃ α, (Uα α : Set V) := by
      rw [hCov]; trivial
    obtain ⟨α, hα⟩ := Set.mem_iUnion.mp hMem
    have hUαNeBot : Uα α ≠ ⊥ := fun h ↦ by rw [h] at hα; exact hα
    obtain ⟨η, hη⟩ := hExt α
    let η' : (Δ[1] : SSet.{0}) ⟶ (∂Δ[1] : SSet.{0}) :=
      η ≫ eqToHom (by simp [constantSheafOnSingleton, hUαNeBot])
    have hRetr : (boundary 1).ι ≫ η' = 𝟙 (∂Δ[1] : SSet.{0}) := by
      dsimp only [η']
      rw [← Category.assoc, hη]
      dsimp only [ζ, F, constantSheafOnSingleton]
      simp only [hUαNeBot, ↓reduceDIte]
      exact (congrArg (· ≫ _) (eqToHom_trans _ _)).trans ((eqToHom_trans _ _).trans (eqToHom_refl _ _))
    let s : (∂Δ[1] : SSet.{0}) _⦋1⦌ := η'.app (op ⦋1⦌) (stdSimplex.objMk .id)
    have hNotSurj : ¬ Function.Surjective (stdSimplex.asOrderHom s.1) := s.2
    have hv0 : stdSimplex.asOrderHom s.1 0 = 0 := by
      let x0 : (∂Δ[1] : SSet.{0}) _⦋0⦌ :=
        ⟨stdSimplex.obj₀Equiv.symm (0 : Fin 2), by simp [boundary_obj_eq_univ 0 1 (by omega)]⟩
      have h1 : η'.app (op ⦋0⦌) ((boundary 1).ι.app (op ⦋0⦌) x0) = x0 :=
        congrArg (fun φ : (∂Δ[1] : SSet.{0}) ⟶ (∂Δ[1] : SSet.{0}) ↦ φ.app (op ⦋0⦌) x0) hRetr
      have h2 := NatTrans.naturality_apply η' (SimplexCategory.δ (1 : Fin 2)).op
        (stdSimplex.objMk .id)
      have h3 : (Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op (stdSimplex.objMk .id) =
          (boundary 1).ι.app (op ⦋0⦌) x0 := by
        apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
      have h4 : (∂Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op s = x0 := by
        dsimp only [s]
        rw [← h2, h3, h1]
      exact congrArg (fun t : (∂Δ[1] : SSet.{0}) _⦋0⦌ ↦ stdSimplex.asOrderHom t.1 0) h4
    have hv1 : stdSimplex.asOrderHom s.1 1 = 1 := by
      let x1 : (∂Δ[1] : SSet.{0}) _⦋0⦌ :=
        ⟨stdSimplex.obj₀Equiv.symm (1 : Fin 2), by simp [boundary_obj_eq_univ 0 1 (by omega)]⟩
      have h1 : η'.app (op ⦋0⦌) ((boundary 1).ι.app (op ⦋0⦌) x1) = x1 :=
        congrArg (fun φ : (∂Δ[1] : SSet.{0}) ⟶ (∂Δ[1] : SSet.{0}) ↦ φ.app (op ⦋0⦌) x1) hRetr
      have h2 := NatTrans.naturality_apply η' (SimplexCategory.δ (0 : Fin 2)).op
        (stdSimplex.objMk .id)
      have h3 : (Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op (stdSimplex.objMk .id) =
          (boundary 1).ι.app (op ⦋0⦌) x1 := by
        apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
      have h4 : (∂Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op s = x1 := by
        dsimp only [s]
        rw [← h2, h3, h1]
      exact congrArg (fun t : (∂Δ[1] : SSet.{0}) _⦋0⦌ ↦ stdSimplex.asOrderHom t.1 0) h4
    apply hNotSurj
    intro b
    fin_cases b
    · exact ⟨0, hv0⟩
    · exact ⟨1, hv1⟩
  · obtain ⟨x, hxK⟩ := Set.nonempty_iff_ne_empty.mpr hKEmpty
    have hClOpen : closure ({SierpinskiTwo.openPt} : Set SierpinskiTwo.{0}) = Set.univ := by
      apply Set.Subset.antisymm (Set.subset_univ _)
      intro y _
      rw [mem_closure_iff]
      rintro O (rfl | rfl | rfl) hyO
      · exact hyO.elim
      · exact ⟨SierpinskiTwo.openPt, rfl, rfl⟩
      · exact ⟨SierpinskiTwo.openPt, trivial, rfl⟩
    have hClUniv : closure ((↑) '' K : Set SierpinskiTwo.{0}) = Set.univ := by
      apply Set.Subset.antisymm (Set.subset_univ _)
      have hxEq : (x : SierpinskiTwo.{0}) = SierpinskiTwo.openPt := x.2
      have hSub : ({SierpinskiTwo.openPt} : Set SierpinskiTwo.{0}) ⊆
          ((↑) '' K : Set SierpinskiTwo.{0}) := by
        rintro y rfl; exact ⟨x, hxK, hxEq⟩
      exact hClOpen.symm.subset.trans (closure_mono hSub)
    rw [sub_zero] at hDimK
    have hDim0 : HasHeytingDimLE (closure ((↑) '' K : Set SierpinskiTwo.{0}) : Set SierpinskiTwo.{0})
        (0 : Ordinal.{0}) := (hasHeytingDimLTInt_nat_succ 0).1 hDimK
    rw [hClUniv] at hDim0
    have hDimSierp0 : HasHeytingDimLE SierpinskiTwo.{0} (0 : Ordinal.{0}) :=
      hDim0.of_homeomorph (Homeomorph.Set.univ SierpinskiTwo.{0})
    exact hSierp.2.2.1 hDimSierp0

/-! ### Section 4: Extension across finite monomorphisms (`7.2.4.12`) and relative fibers (`7.2.4.13`) -/

/-- Helper: finite compact-open refinement of an open cover of a compact open subset of a Heyting
space. -/
private theorem exists_finite_compactOpen_refinement {X : Type u} [TopologicalSpace X]
    [hX : IsHeytingSpace X] {W : Opens X} (hWc : IsCompact (W : Set X))
    {ι : Type u} (Uα : ι → Opens X) (hCov : (⋃ α, (Uα α : Set X)) = (W : Set X)) :
    ∃ (n : ℕ) (B : Fin n → Opens X) (r : Fin n → ι),
      (∀ j, IsCompact (B j : Set X)) ∧
      (∀ j, B j ≤ Uα (r j)) ∧
      (⋃ j, (B j : Set X)) = (W : Set X) := by
  have hEx : ∀ x : W, ∃ (α : ι) (B : Opens X), IsCompact (B : Set X) ∧ x.1 ∈ B ∧ B ≤ Uα α := by
    intro x
    have hx : x.1 ∈ ⋃ α, (Uα α : Set X) := by rw [hCov]; exact x.2
    obtain ⟨α, hxα⟩ := Set.mem_iUnion.mp hx
    obtain ⟨S, ⟨hSo, hSc⟩, hxS, hSU⟩ :=
      hX.isTopologicalBasis_compactOpen.isOpen_iff.mp (Uα α).isOpen x.1 hxα
    exact ⟨α, ⟨S, hSo⟩, hSc, hxS, hSU⟩
  choose idx B hBc hxB hBLe using hEx
  have hCover : (W : Set X) ⊆ ⋃ x : W, (B x : Set X) := fun y hy ↦
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxB ⟨y, hy⟩⟩
  obtain ⟨t, ht⟩ := hWc.elim_finite_subcover (fun x : W ↦ (B x : Set X)) (fun x ↦ (B x).isOpen)
    hCover
  classical
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  refine ⟨t.card, fun j ↦ B (e j).1, fun j ↦ idx (e j).1, fun j ↦ hBc (e j).1,
    fun j ↦ hBLe (e j).1, ?_⟩
  apply Set.Subset.antisymm
  · rw [Set.iUnion_subset_iff]
    intro j x hx
    rw [← hCov]
    exact Set.mem_iUnion.mpr ⟨idx (e j).1, hBLe (e j).1 hx⟩
  · intro y hy
    obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (ht hy)
    refine Set.mem_iUnion.mpr ⟨e.symm ⟨x, hxt⟩, ?_⟩
    simpa only [Equiv.apply_symm_apply] using hyx

/-- **HTT Lemma `7.2.4.12` (sharp dimension bound `< m - k`; see Hub erratum `#3013`).**
Let `X` be a Heyting space, `V : CompactOpens X`, and `F : (Opens V)ᵒᵖ ⥤ SSet.{v}` a strongly
`k`-connective presheaf on `V`. For any monomorphism `i : A ⟶ B` of simplicial sets where `B` is
finite of dimension `≤ m` (`B.Finite`, `B.HasDimensionLT (m + 1)`), any compact open `U : Opens V`,
and any `ζ : A ⟶ F(U)`, there exists a cocompact closed subset `K ⊆ U` whose ambient closure
`closure ((↑) '' K) ⊆ X` has Heyting dimension `< m - k`, an open cover `{Uα}` of `U \ K`, and
extensions `ηα : B ⟶ F(Uα)` of `ζ|_{Uα}`. -/
theorem IsStronglyConnectiveIn.extend_mono_finite {X : Type u} [TopologicalSpace X]
    [IsHeytingSpace X] {V : CompactOpens X} {F : (Opens V)ᵒᵖ ⥤ SSet.{v}} {k : ℤ}
    (hF : IsStronglyConnectiveIn V F k)
    {A B : SSet.{v}} (i : A ⟶ B) [Mono i] [B.Finite] {m : ℕ} [B.HasDimensionLT (m + 1)]
    (U : Opens V) (hUc : IsCompact (U : Set V)) (ζ : A ⟶ F.obj (op U)) :
    ∃ (K : Set V), IsCocompactClosedIn (U : Set V) K ∧
      HasHeytingDimLTInt (closure ((↑) '' K : Set X) : Set X) ((m : ℤ) - k) ∧
      ∃ (ι : Type u) (Uα : ι → Opens V) (hLe : ∀ α, Uα α ≤ U),
        (⋃ α, (Uα α : Set V)) = (U : Set V) \ K ∧
        ∀ α, ∃ η : B ⟶ F.obj (op (Uα α)),
          i ≫ η = ζ ≫ F.map (homOfLE (hLe α)).op := by
  have : IsHeytingSpace V := IsHeytingSpace.of_compactOpen V.isOpen V.isCompact
  have hUOpenX : IsOpen ((↑) '' (U : Set V) : Set X) :=
    V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ U.isOpen
  have hUCompX : IsCompact ((↑) '' (U : Set V) : Set X) := hUc.image continuous_subtype_val
  -- Induct on the skeleton stage `d ≤ m + 1` of `SSet.skeletonOfMono i d`.
  have hStage : ∀ d : ℕ, d ≤ m + 1 →
      ∃ (K : Set V), IsCocompactClosedIn (U : Set V) K ∧
        HasHeytingDimLTInt (closure ((↑) '' K : Set X) : Set X) ((m : ℤ) - k) ∧
        ∃ (ι : Type u) (Uα : ι → Opens V) (hLe : ∀ α, Uα α ≤ U),
          (⋃ α, (Uα α : Set V)) = (U : Set V) \ K ∧
          ∀ α, ∃ η : ((SSet.skeletonOfMono i d : B.Subcomplex) : SSet.{v}) ⟶ F.obj (op (Uα α)),
            (SSet.Subcomplex.toRange i ≫
              SSet.Subcomplex.homOfLE (SSet.skeletonOfMono_zero i ▸
                (SSet.skeletonOfMono i).monotone (Nat.zero_le d))) ≫ η =
              ζ ≫ F.map (homOfLE (hLe α)).op := by
    intro d
    induction d with
    | zero =>
      intro _
      have hClEmpty : IsEmpty (closure ((↑) '' (∅ : Set V) : Set X) : Set X) := by simp
      refine ⟨∅, isCocompactClosedIn_empty U.isOpen hUc,
        hasHeytingDimLTInt_of_isEmpty _ _, PUnit.{u + 1}, fun _ ↦ U, fun _ ↦ le_rfl,
        Set.iUnion_const (U : Set V) |>.trans (Set.sdiff_empty (s := (U : Set V))).symm, fun _ ↦ ?_⟩
      let e0 : (A ⟶ ((SSet.skeletonOfMono i 0 : B.Subcomplex) : SSet.{v})) :=
        SSet.Subcomplex.toRange i ≫ SSet.Subcomplex.homOfLE (SSet.skeletonOfMono_zero i).ge
      have hIso0 : IsIso e0 := by
        have hEq : SSet.skeletonOfMono i 0 = SSet.Subcomplex.range i := SSet.skeletonOfMono_zero i
        have : IsIso (SSet.Subcomplex.toRange i) := inferInstance
        have : IsIso (SSet.Subcomplex.homOfLE hEq.ge) := by
          rw [show SSet.Subcomplex.homOfLE hEq.ge = (SSet.Subcomplex.eqToIso hEq).inv from rfl]
          infer_instance
        infer_instance
      refine ⟨inv e0 ≫ ζ, ?_⟩
      have hEqE0 : SSet.Subcomplex.toRange i ≫
          SSet.Subcomplex.homOfLE (SSet.skeletonOfMono_zero i ▸
            (SSet.skeletonOfMono i).monotone (Nat.zero_le 0)) = e0 := rfl
      rw [hEqE0, IsIso.hom_inv_id_assoc]
      change ζ = ζ ≫ F.map (𝟙 (op U))
      rw [F.map_id, Category.comp_id]
    | succ d ih =>
      intro hd
      have hdm : d ≤ m := Nat.le_of_succ_le_succ hd
      obtain ⟨K₀, hK₀, hDimK₀, ι₀, Uα₀, hLe₀, hCov₀, hExt₀⟩ := ih (Nat.le_trans hdm (Nat.le_succ m))
      -- Refine `{Uα₀}` to a finite cover `{W j}` of `U \ K₀` by compact opens.
      let Udiff : Opens V := ⟨(U : Set V) \ K₀, hK₀.2.1⟩
      obtain ⟨r, W, idx, hWc, hWLe, hWCov⟩ :=
        exists_finite_compactOpen_refinement (W := Udiff) hK₀.2.2 Uα₀ hCov₀
      -- On each `W j`, extend across all (finitely many) `d`-cells `Cell i d`.
      have hFinCell : Finite (SSet.relativeCellComplexOfMono.Cell i d) := by
        let f : SSet.relativeCellComplexOfMono.Cell i d → B.N :=
          fun c ↦ SSet.N.mk c.simplex c.nonDegenerate
        have hf : Function.Injective f := fun c₁ c₂ h ↦ by
          cases c₁
          cases c₂
          have hS : _ = _ := congrArg (fun x : B.N ↦ x.toS) h
          dsimp only [f, SSet.N.mk] at hS
          injection hS with _ hSimp
          cases hSimp
          rfl
        exact Finite.of_injective f hf
      have : Fintype (SSet.relativeCellComplexOfMono.Cell i d) := Fintype.ofFinite _
      have hStepW : ∀ j : Fin r,
          ∃ (Kj : Set V), IsCocompactClosedIn (W j : Set V) Kj ∧
            HasHeytingDimLTInt (closure ((↑) '' Kj : Set X) : Set X) ((m : ℤ) - k) ∧
            ∃ (ιj : Type u) (Vβ : ιj → Opens V) (hVLe : ∀ β, Vβ β ≤ W j),
              (⋃ β, (Vβ β : Set V)) = (W j : Set V) \ Kj ∧
              ∀ β, ∃ η : ((SSet.skeletonOfMono i (d + 1) : B.Subcomplex) : SSet.{v}) ⟶
                  F.obj (op (Vβ β)),
                (SSet.Subcomplex.toRange i ≫
                  SSet.Subcomplex.homOfLE (SSet.skeletonOfMono_zero i ▸
                    (SSet.skeletonOfMono i).monotone (Nat.zero_le (d + 1)))) ≫ η =
                  ζ ≫ F.map (homOfLE ((hVLe β).trans ((hWLe j).trans (hLe₀ (idx j))))).op := by
        intro j
        obtain ⟨η₀, hη₀⟩ := hExt₀ (idx j)
        let ηW : ((SSet.skeletonOfMono i d : B.Subcomplex) : SSet.{v}) ⟶ F.obj (op (W j)) :=
          η₀ ≫ F.map (homOfLE (hWLe j)).op
        -- For each `c : Cell i d`, apply `hF` to the attaching map `∂Δ[d] ⟶ skeleton d ⟶ F(W j)`.
        have hCell : ∀ c : SSet.relativeCellComplexOfMono.Cell i d,
            ∃ (Kc : Set V), IsCocompactClosedIn (W j : Set V) Kc ∧
              HasHeytingDimLTInt (closure ((↑) '' Kc : Set X) : Set X) ((m : ℤ) - k) ∧
              ∃ (ιc : Type u) (Vγ : ιc → Opens V) (hLeγ : ∀ γ, Vγ γ ≤ W j),
                (⋃ γ, (Vγ γ : Set V)) = (W j : Set V) \ Kc ∧
                ∀ γ, ∃ ψ : (Δ[d] : SSet.{v}) ⟶ F.obj (op (Vγ γ)),
                  (boundary d).ι ≫ ψ =
                    (c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i d ≫ ηW) ≫
                      F.map (homOfLE (hLeγ γ)).op := by
          intro c
          obtain ⟨Kc, hKc, hDimKc, ιc, Vγ, hLeγ, hCovγ, hExtγ⟩ :=
            hF (W j) (hWc j) d (c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i d ≫ ηW)
          exact ⟨Kc, hKc, hDimKc.mono (by omega), ιc, Vγ, hLeγ, hCovγ, hExtγ⟩
        choose Kc hKc hDimKc ιc Vγ hLeγ hCovγ hExtγ using hCell
        let Kj : Set V := ⋃ c, Kc c
        have hKj : IsCocompactClosedIn (W j : Set V) Kj :=
          isCocompactClosedIn_iUnion_of_finite (W j).isOpen (hWc j) hKc
        have hWOpenX : IsOpen ((↑) '' (W j : Set V) : Set X) :=
          V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (W j).isOpen
        have hWCompX : IsCompact ((↑) '' (W j : Set V) : Set X) :=
          (hWc j).image continuous_subtype_val
        have hKcX : ∀ c, IsCocompactClosed (closure ((↑) '' Kc c : Set X)) := fun c ↦ by
          have hInX : IsCocompactClosedIn ((↑) '' (W j : Set V) : Set X) ((↑) '' Kc c : Set X) := by
            refine ⟨Set.image_mono (hKc c).1, ?_, ?_⟩
            · rw [← Set.image_sdiff Subtype.val_injective]
              exact V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (hKc c).2.1
            · rw [← Set.image_sdiff Subtype.val_injective]
              exact (hKc c).2.2.image continuous_subtype_val
          exact hInX.isCocompactClosed_closure hWOpenX hWCompX
        have hKjX : IsCocompactClosed (closure ((↑) '' Kj : Set X)) := by
          have hInX : IsCocompactClosedIn ((↑) '' (W j : Set V) : Set X) ((↑) '' Kj : Set X) := by
            refine ⟨Set.image_mono hKj.1, ?_, ?_⟩
            · rw [← Set.image_sdiff Subtype.val_injective]
              exact V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hKj.2.1
            · rw [← Set.image_sdiff Subtype.val_injective]
              exact hKj.2.2.image continuous_subtype_val
          exact hInX.isCocompactClosed_closure hWOpenX hWCompX
        have hUnionDim := HasHeytingDimLTInt.of_finite_iUnion_cocompactClosed hKcX hDimKc
        have hClSub : closure ((↑) '' Kj : Set X) ⊆ ⋃ c, closure ((↑) '' Kc c : Set X) := by
          refine closure_minimal ?_ hUnionDim.1.isClosed
          rintro _ ⟨x, hxKj, rfl⟩
          obtain ⟨c, hxc⟩ := Set.mem_iUnion.mp hxKj
          exact Set.mem_iUnion.mpr ⟨c, subset_closure ⟨x, hxc, rfl⟩⟩
        have hDimKj : HasHeytingDimLTInt (closure ((↑) '' Kj : Set X) : Set X) ((m : ℤ) - k) :=
          hUnionDim.2.of_cocompactClosed_subset hKjX hUnionDim.1 hClSub
        -- Intersect the covers over the finite type `Cell i d` (indexed by points of `W j \ Kj`).
        let ιj : Type u := { x : V // x ∈ (W j : Set V) \ Kj }
        have hPt : ∀ x : ιj,
            ∃ (O : Opens V), O ≤ W j ∧ x.1 ∈ O ∧ (O : Set V) ⊆ (W j : Set V) \ Kj ∧
              ∀ c : SSet.relativeCellComplexOfMono.Cell i d,
                ∃ γ : ιc c, O ≤ Vγ c γ := by
          intro x
          have hEach : ∀ c : SSet.relativeCellComplexOfMono.Cell i d,
              ∃ γ : ιc c, x.1 ∈ Vγ c γ := fun c ↦ by
            have hx : x.1 ∈ (W j : Set V) \ Kc c :=
              ⟨x.2.1, fun h ↦ x.2.2 (Set.mem_iUnion.mpr ⟨c, h⟩)⟩
            rw [← hCovγ c] at hx
            exact Set.mem_iUnion.mp hx
          choose γf hγf using hEach
          let O : Opens V :=
            ⟨((W j : Set V) \ Kj) ∩ ⋂ c, (Vγ c (γf c) : Set V),
              hKj.2.1.inter (isOpen_iInter_of_finite fun c ↦ (Vγ c (γf c)).isOpen)⟩
          refine ⟨O, fun _ h ↦ h.1.1, ⟨x.2, Set.mem_iInter.mpr hγf⟩, fun _ h ↦ h.1,
            fun c ↦ ⟨γf c, fun _ h ↦ Set.mem_iInter.mp h.2 c⟩⟩
        choose Vβ hVLe hxVβ hVSub hVRef using hPt
        refine ⟨Kj, hKj, hDimKj, ιj, Vβ, hVLe, ?_, fun x ↦ ?_⟩
        · apply Set.Subset.antisymm
          · rw [Set.iUnion_subset_iff]; exact hVSub
          · intro y hy; exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxVβ ⟨y, hy⟩⟩
        · -- Assemble the pushout map out of `skeletonOfMono i (d + 1)` on `Vβ x`.
          have hPush := SSet.relativeCellComplexOfMono.isPushout i d
          have hCells : ∀ c : SSet.relativeCellComplexOfMono.Cell i d,
              ∃ ψ : (Δ[d] : SSet.{v}) ⟶ F.obj (op (Vβ x)),
                (boundary d).ι ≫ ψ =
                  (c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i d ≫ ηW) ≫
                    F.map (homOfLE (hVLe x)).op := fun c ↦ by
            obtain ⟨γ, hOγ⟩ := hVRef x c
            obtain ⟨ψ, hψ⟩ := hExtγ c γ
            refine ⟨ψ ≫ F.map (homOfLE hOγ).op, ?_⟩
            rw [← Category.assoc, hψ, Category.assoc, ← F.map_comp]
            rfl
          choose ψc hψc using hCells
          let ψSum : SSet.relativeCellComplexOfMono.sigmaStdSimplex i d ⟶ F.obj (op (Vβ x)) :=
            Sigma.desc ψc
          have hComm : SSet.relativeCellComplexOfMono.t i d ≫
              (ηW ≫ F.map (homOfLE (hVLe x)).op) =
              SSet.relativeCellComplexOfMono.l i d ≫ ψSum := by
            apply Limits.Sigma.hom_ext
            intro c
            calc Sigma.ι _ c ≫ SSet.relativeCellComplexOfMono.t i d ≫
                  (ηW ≫ F.map (homOfLE (hVLe x)).op)
              _ = (c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i d ≫ ηW) ≫
                    F.map (homOfLE (hVLe x)).op := by
                  simp only [Category.assoc]
              _ = (boundary d).ι ≫ ψc c := (hψc c).symm
              _ = (boundary d).ι ≫ (c.ιSigmaStdSimplex ≫ ψSum) := by
                  dsimp only [ψSum, SSet.relativeCellComplexOfMono.Cell.ιSigmaStdSimplex]
                  rw [Sigma.ι_comp_desc]
              _ = Sigma.ι _ c ≫ SSet.relativeCellComplexOfMono.l i d ≫ ψSum := by
                  rw [← Category.assoc, SSet.relativeCellComplexOfMono.Cell.ι_l_assoc,
                    Category.assoc]
          refine ⟨hPush.desc (ηW ≫ F.map (homOfLE (hVLe x)).op) ψSum hComm, ?_⟩
          have hFac : SSet.Subcomplex.homOfLE (SSet.skeletonOfMono_zero i ▸
              (SSet.skeletonOfMono i).monotone (Nat.zero_le (d + 1))) =
              SSet.Subcomplex.homOfLE (SSet.skeletonOfMono_zero i ▸
                (SSet.skeletonOfMono i).monotone (Nat.zero_le d)) ≫
              SSet.relativeCellComplexOfMono.r i d := rfl
          rw [hFac, Category.assoc, Category.assoc, hPush.inl_desc]
          dsimp only [ηW]
          calc (SSet.Subcomplex.toRange i ≫
                SSet.Subcomplex.homOfLE (SSet.skeletonOfMono_zero i ▸
                  (SSet.skeletonOfMono i).monotone (Nat.zero_le d))) ≫
                (η₀ ≫ F.map (homOfLE (hWLe j)).op) ≫ F.map (homOfLE (hVLe x)).op
            _ = ((SSet.Subcomplex.toRange i ≫
                SSet.Subcomplex.homOfLE (SSet.skeletonOfMono_zero i ▸
                  (SSet.skeletonOfMono i).monotone (Nat.zero_le d))) ≫ η₀) ≫
                F.map (homOfLE (hWLe j)).op ≫ F.map (homOfLE (hVLe x)).op := by
                simp only [Category.assoc]
            _ = (ζ ≫ F.map (homOfLE (hLe₀ (idx j))).op) ≫
                F.map (homOfLE (hWLe j)).op ≫ F.map (homOfLE (hVLe x)).op := by rw [hη₀]
            _ = ζ ≫ F.map (homOfLE ((hVLe x).trans ((hWLe j).trans (hLe₀ (idx j))))).op := by
                rw [Category.assoc, ← F.map_comp, ← F.map_comp]; rfl
      choose Kj hKj hDimKj ιj Vβ hVLe hVCov hVExt using hStepW
      -- Combine `K₀` with `⋃ j, closure ((↑) '' Kj j) ∩ U`!
      have hKjClCocomp : ∀ j, IsCocompactClosed (closure ((↑) '' Kj j : Set X)) := fun j ↦ by
        have hWOpenX : IsOpen ((↑) '' (W j : Set V) : Set X) :=
          V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (W j).isOpen
        have hWCompX : IsCompact ((↑) '' (W j : Set V) : Set X) :=
          (hWc j).image continuous_subtype_val
        have hInX : IsCocompactClosedIn ((↑) '' (W j : Set V) : Set X)
            ((↑) '' Kj j : Set X) := by
          refine ⟨Set.image_mono (hKj j).1, ?_, ?_⟩
          · rw [← Set.image_sdiff Subtype.val_injective]
            exact V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (hKj j).2.1
          · rw [← Set.image_sdiff Subtype.val_injective]
            exact (hKj j).2.2.image continuous_subtype_val
        exact hInX.isCocompactClosed_closure hWOpenX hWCompX
      have hK₀ClCocomp : IsCocompactClosed (closure ((↑) '' K₀ : Set X)) := by
        have hInX : IsCocompactClosedIn ((↑) '' (U : Set V) : Set X) ((↑) '' K₀ : Set X) := by
          refine ⟨Set.image_mono hK₀.1, ?_, ?_⟩
          · rw [← Set.image_sdiff Subtype.val_injective]
            exact V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hK₀.2.1
          · rw [← Set.image_sdiff Subtype.val_injective]
            exact hK₀.2.2.image continuous_subtype_val
        exact hInX.isCocompactClosed_closure hUOpenX hUCompX
      let KBigX : Set X :=
        closure ((↑) '' K₀ : Set X) ∪ ⋃ j, closure ((↑) '' Kj j : Set X)
      have hKBigX : IsCocompactClosed KBigX ∧ HasHeytingDimLTInt KBigX ((m : ℤ) - k) := by
        let Fam : Option (Fin r) → Set X := fun o ↦
          match o with
          | none => closure ((↑) '' K₀ : Set X)
          | some j => closure ((↑) '' Kj j : Set X)
        have hFamC : ∀ o, IsCocompactClosed (Fam o) := fun o ↦
          match o with
          | none => hK₀ClCocomp
          | some j => hKjClCocomp j
        have hFamD : ∀ o, HasHeytingDimLTInt (Fam o) ((m : ℤ) - k) := fun o ↦
          match o with
          | none => hDimK₀
          | some j => hDimKj j
        have hEq : (⋃ o, Fam o) = KBigX := by
          ext x
          simp only [Set.mem_iUnion, Option.exists, Set.mem_union, KBigX, Fam]
        have hRes := HasHeytingDimLTInt.of_finite_iUnion_cocompactClosed hFamC hFamD
        rwa [hEq] at hRes
      let K' : Set V := ((↑) ⁻¹' KBigX) ∩ (U : Set V)
      have hK'InX : IsCocompactClosedIn ((↑) '' (U : Set V) : Set X) ((↑) '' K' : Set X) := by
        have hEq : ((↑) '' K' : Set X) = KBigX ∩ ((↑) '' (U : Set V) : Set X) := by
          ext x
          simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Subtype.exists, K']
          constructor
          · rintro ⟨a, ha, ⟨ha1, ha2⟩, rfl⟩; exact ⟨ha1, a, ha, ha2, rfl⟩
          · rintro ⟨hx1, a, ha, ha2, rfl⟩; exact ⟨a, ha, ⟨hx1, ha2⟩, rfl⟩
        rw [hEq]
        exact hKBigX.1.inter_compactOpen hUOpenX hUCompX
      have hK' : IsCocompactClosedIn (U : Set V) K' := by
        refine ⟨Set.inter_subset_right, ?_, ?_⟩
        · have hEq : (U : Set V) \ K' = (U : Set V) ∩ ((↑) ⁻¹' KBigXᶜ) := by
            ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage,
              Set.mem_compl_iff, K']; tauto
          rw [hEq]
          exact U.isOpen.inter (hKBigX.1.1.preimage continuous_subtype_val)
        · rw [Topology.IsInducing.subtypeVal.isCompact_iff, Set.image_sdiff Subtype.val_injective]
          exact hK'InX.2.2
      have hK'ClCocomp : IsCocompactClosed (closure ((↑) '' K' : Set X)) :=
        hK'InX.isCocompactClosed_closure hUOpenX hUCompX
      have hK'ClSub : closure ((↑) '' K' : Set X) ⊆ KBigX :=
        closure_minimal (fun _ ⟨_, hx, h⟩ ↦ h ▸ hx.1) hKBigX.1.isClosed
      have hDimK' : HasHeytingDimLTInt (closure ((↑) '' K' : Set X) : Set X) ((m : ℤ) - k) :=
        hKBigX.2.of_cocompactClosed_subset hK'ClCocomp hKBigX.1 hK'ClSub
      -- Build the open cover of `U \ K'` as `((j : Fin r) × ιj j)` intersected with `U \ K'`.
      let Udiff' : Opens V := ⟨(U : Set V) \ K', hK'.2.1⟩
      let ι' : Type u := Σ j : Fin r, ULift.{u} (ιj j)
      let Uα' : ι' → Opens V := fun ⟨j, β⟩ ↦ Vβ j β.down ⊓ Udiff'
      have hLe' : ∀ p : ι', Uα' p ≤ U := fun _ _ hx ↦ hx.2.1
      refine ⟨K', hK', hDimK', ι', Uα', hLe', ?_, fun ⟨j, β⟩ ↦ ?_⟩
      · apply Set.Subset.antisymm
        · rw [Set.iUnion_subset_iff]
          intro ⟨j, β⟩ x hx
          exact hx.2
        · intro x hx
          have hxNotK₀ : x ∉ K₀ := fun hxK₀ ↦
            hx.2 ⟨Or.inl (subset_closure ⟨x, hxK₀, rfl⟩), hx.1⟩
          have hxCov : x ∈ ⋃ j, (W j : Set V) := by
            rw [hWCov]; exact ⟨hx.1, hxNotK₀⟩
          obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxCov
          have hxNotKj : x ∉ Kj j := fun hxKj ↦
            hx.2 ⟨Or.inr (Set.mem_iUnion.mpr ⟨j, subset_closure ⟨x, hxKj, rfl⟩⟩), hx.1⟩
          have hxVβ : x ∈ ⋃ β, (Vβ j β : Set V) := by
            rw [hVCov j]; exact ⟨hxj, hxNotKj⟩
          obtain ⟨β, hxβ⟩ := Set.mem_iUnion.mp hxVβ
          exact Set.mem_iUnion.mpr ⟨⟨j, ULift.up β⟩, hxβ, hx⟩
      · obtain ⟨η, hη⟩ := hVExt j β.down
        refine ⟨η ≫ F.map (homOfLE inf_le_left).op, ?_⟩
        rw [← Category.assoc, hη, Category.assoc, ← F.map_comp]
        rfl
  -- At stage `d = m + 1`, `skeletonOfMono i (m + 1) = ⊤` because `B.HasDimensionLT (m + 1)`.
  obtain ⟨K, hK, hDimK, ι, Uα, hLe, hCov, hExt⟩ := hStage (m + 1) le_rfl
  have hSkelTop : SSet.skeletonOfMono i (m + 1) = ⊤ := by
    apply le_antisymm le_top
    intro ⟨⟨n⟩⟩ x _
    obtain ⟨d, f, _, s, rfl⟩ := B.exists_nonDegenerate x
    have hdl : d < m + 1 := B.dim_lt_of_nonDegenerate s (m + 1)
    have hMem : s.1 ∈ (SSet.skeletonOfMono i (m + 1)).obj (op ⦋d⦌) := by
      have hSub : SSet.skeletonOfMono i (d + 1) ≤ SSet.skeletonOfMono i (m + 1) :=
        (SSet.skeletonOfMono i).monotone (Nat.succ_le_of_lt hdl)
      exact hSub _ (by
        have hRange : (SSet.Subcomplex.ofSimplex s.1 : B.Subcomplex) ≤
            SSet.skeletonOfMono i (d + 1) := by
          rw [SSet.Subcomplex.ofSimplex_le_iff]
          by_cases hs : s.1 ∈ (SSet.Subcomplex.range i).obj (op ⦋d⦌)
          · exact ((SSet.skeletonOfMono i).monotone (Nat.zero_le (d + 1))) _
              (by rwa [SSet.skeletonOfMono_zero])
          · let c : SSet.relativeCellComplexOfMono.Cell i d := ⟨s.1, s.2, hs⟩
            have h1 := c.b_app_ι_app_objEquiv_symm_val (𝟙 ⦋d⦌)
            rw [op_id, B.map_id, types_id_apply] at h1
            dsimp only [c] at h1
            exact h1 ▸ ((SSet.relativeCellComplexOfMono.b i d).app (op ⦋d⦌)
              (c.ιSigmaStdSimplex.app (op ⦋d⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌)))).2
        exact hRange _ (SSet.Subcomplex.mem_ofSimplex_obj s.1))
    exact (SSet.skeletonOfMono i (m + 1)).map f.op hMem
  let eTop : ((SSet.skeletonOfMono i (m + 1) : B.Subcomplex) : SSet.{v}) ≅ B :=
    SSet.Subcomplex.eqToIso hSkelTop ≪≫ SSet.Subcomplex.topIso B
  refine ⟨K, hK, hDimK, ι, Uα, hLe, hCov, fun α ↦ ?_⟩
  obtain ⟨η, hη⟩ := hExt α
  refine ⟨eTop.inv ≫ η, ?_⟩
  have hComp : i ≫ eTop.inv =
      SSet.Subcomplex.toRange i ≫
        SSet.Subcomplex.homOfLE (SSet.skeletonOfMono_zero i ▸
          (SSet.skeletonOfMono i).monotone (Nat.zero_le (m + 1))) := by
    rw [← cancel_mono eTop.hom, Category.assoc, eTop.inv_hom_id, Category.comp_id]
    ext ⟨⟨n⟩⟩ a
    rfl
  rw [← Category.assoc, hComp, hη]

/-- **HTT Lemma `7.2.4.13` (relative fiber sheaf).**
Given a presheaf `F : (Opens V)ᵒᵖ ⥤ SSet.{v}` and `η : ∂Δ[m] ⟶ F(⊤)`, form the pullback presheaf
`fiberSheaf F η(U) = ∗ ×_{F(U)^{∂Δ^m}} F(U)^{Δ^m}`. -/
@[expose]
def fiberSheaf {X : Type u} [TopologicalSpace X] {V : CompactOpens X}
    (F : (Opens V)ᵒᵖ ⥤ SSet.{v}) {m : ℕ} (η : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op ⊤)) :
    (Opens V)ᵒᵖ ⥤ SSet.{v} where
  obj U := relFiber (boundary m).ι (η ≫ F.map (homOfLE le_top : U.unop ⟶ ⊤).op)
  map {U₁ U₂} f :=
    relFiberMap (boundary m).ι (η ≫ F.map (homOfLE le_top : U₁.unop ⟶ ⊤).op) (F.map f) ≫
      eqToHom (by rw [Category.assoc, ← F.map_comp]; rfl)
  map_id U := by
    apply pullback.hom_ext
    · have hIdEq : (η ≫ F.map (homOfLE le_top : U.unop ⟶ ⊤).op) ≫ F.map (𝟙 U) =
          η ≫ F.map (homOfLE le_top : U.unop ⟶ ⊤).op := by
        rw [F.map_id, Category.comp_id]
      exact (Category.assoc _ _ _).trans
        ((congrArg (relFiberMap (boundary m).ι _ (F.map (𝟙 U)) ≫ ·)
            (eqToHom_relFiber_fst (boundary m).ι hIdEq)).trans
          ((relFiberMap_fst (boundary m).ι _ (F.map (𝟙 U))).trans
            (by rw [F.map_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])))
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  map_comp {U₁ U₂ U₃} f g := by
    apply pullback.hom_ext
    · have hEq₁ : (η ≫ F.map (homOfLE le_top : U₁.unop ⟶ ⊤).op) ≫ F.map (f ≫ g) =
          η ≫ F.map (homOfLE le_top : U₃.unop ⟶ ⊤).op := by
        rw [Category.assoc, ← F.map_comp]; rfl
      have hEq₂ : (η ≫ F.map (homOfLE le_top : U₁.unop ⟶ ⊤).op) ≫ F.map f =
          η ≫ F.map (homOfLE le_top : U₂.unop ⟶ ⊤).op := by
        rw [Category.assoc, ← F.map_comp]; rfl
      have hEq₃ : (η ≫ F.map (homOfLE le_top : U₂.unop ⟶ ⊤).op) ≫ F.map g =
          η ≫ F.map (homOfLE le_top : U₃.unop ⟶ ⊤).op := by
        rw [Category.assoc, ← F.map_comp]; rfl
      have hL : (relFiberMap (boundary m).ι _ (F.map (f ≫ g)) ≫
            eqToHom (congrArg (relFiber (boundary m).ι) hEq₁)) ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫ (ihom Δ[m]).map (F.map (f ≫ g)) :=
        (Category.assoc _ _ _).trans
          ((congrArg (relFiberMap (boundary m).ι _ (F.map (f ≫ g)) ≫ ·)
              (eqToHom_relFiber_fst (boundary m).ι hEq₁)).trans
            (relFiberMap_fst (boundary m).ι _ (F.map (f ≫ g))))
      have hR2 : (relFiberMap (boundary m).ι _ (F.map g) ≫
            eqToHom (congrArg (relFiber (boundary m).ι) hEq₃)) ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫ (ihom Δ[m]).map (F.map g) :=
        (Category.assoc _ _ _).trans
          ((congrArg (relFiberMap (boundary m).ι _ (F.map g) ≫ ·)
              (eqToHom_relFiber_fst (boundary m).ι hEq₃)).trans
            (relFiberMap_fst (boundary m).ι _ (F.map g)))
      have hR1 : (relFiberMap (boundary m).ι _ (F.map f) ≫
            eqToHom (congrArg (relFiber (boundary m).ι) hEq₂)) ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫ (ihom Δ[m]).map (F.map f) :=
        (Category.assoc _ _ _).trans
          ((congrArg (relFiberMap (boundary m).ι _ (F.map f) ≫ ·)
              (eqToHom_relFiber_fst (boundary m).ι hEq₂)).trans
            (relFiberMap_fst (boundary m).ι _ (F.map f)))
      calc ((relFiberMap (boundary m).ι _ (F.map (f ≫ g)) ≫ eqToHom _) ≫ pullback.fst _ _)
          = pullback.fst _ _ ≫ (ihom Δ[m]).map (F.map (f ≫ g)) := hL
        _ = (pullback.fst _ _ ≫ (ihom Δ[m]).map (F.map f)) ≫ (ihom Δ[m]).map (F.map g) := by
              rw [F.map_comp, CategoryTheory.Functor.map_comp, Category.assoc]
        _ = ((relFiberMap (boundary m).ι _ (F.map f) ≫ eqToHom _) ≫ pullback.fst _ _) ≫
              (ihom Δ[m]).map (F.map g) := congrArg (· ≫ _) hR1.symm
        _ = (relFiberMap (boundary m).ι _ (F.map f) ≫ eqToHom _) ≫
              (pullback.fst _ _ ≫ (ihom Δ[m]).map (F.map g)) := Category.assoc _ _ _
        _ = (relFiberMap (boundary m).ι _ (F.map f) ≫ eqToHom _) ≫
              ((relFiberMap (boundary m).ι _ (F.map g) ≫ eqToHom _) ≫ pullback.fst _ _) :=
              congrArg (_ ≫ ·) hR2.symm
        _ = ((relFiberMap (boundary m).ι _ (F.map f) ≫ eqToHom _) ≫
              (relFiberMap (boundary m).ι _ (F.map g) ≫ eqToHom _)) ≫ pullback.fst _ _ :=
              (Category.assoc _ _ _).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **HTT Lemma `7.2.4.13` (sheaf stability).** If `F` is a Heyting sheaf of Kan complexes on `V`,
then `fiberSheaf F η` is also a Heyting sheaf of Kan complexes on `V`. -/
theorem fiberSheaf_isHeytingKanSheaf {X : Type u} [TopologicalSpace X] {V : CompactOpens X}
    {F : (Opens V)ᵒᵖ ⥤ SSet.{v}} (hF : IsHeytingKanSheaf F)
    {m : ℕ} (η : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op ⊤)) :
    IsHeytingKanSheaf (fiberSheaf F η) where
  kan U := by
    have := hF.kan U
    exact kanComplex_relFiber (boundary m).ι _
  empty_contractible := by
    have := hF.kan ⊥
    exact isWeaklyContractible_relFiber (boundary m).ι hF.empty_contractible _
  mayerVietoris U W hU hW := by
    have := hF.kan (U ⊔ W)
    have := hF.kan U
    have := hF.kan W
    have := hF.kan (U ⊓ W)
    have hMV := hF.mayerVietoris U W hU hW
    let ζ := η ≫ F.map (homOfLE le_top : U ⊔ W ⟶ ⊤).op
    have hRel := isHomotopyCartesian_relFiber (boundary m).ι hMV ζ
    have hUeq : ζ ≫ F.map (homOfLE le_sup_left : U ⟶ U ⊔ W).op =
        η ≫ F.map (homOfLE le_top : U ⟶ ⊤).op := by
      dsimp only [ζ]; rw [Category.assoc, ← F.map_comp]; rfl
    have hWeq : ζ ≫ F.map (homOfLE le_sup_right : W ⟶ U ⊔ W).op =
        η ≫ F.map (homOfLE le_top : W ⟶ ⊤).op := by
      dsimp only [ζ]; rw [Category.assoc, ← F.map_comp]; rfl
    have hIeq : (ζ ≫ F.map (homOfLE le_sup_left : U ⟶ U ⊔ W).op) ≫
        F.map (homOfLE inf_le_left : U ⊓ W ⟶ U).op =
        η ≫ F.map (homOfLE le_top : U ⊓ W ⟶ ⊤).op := by
      dsimp only [ζ]; rw [Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp]; rfl
    -- Transport `hRel` across the equalities `hUeq`, `hWeq`, `hIeq`.
    let eU : relFiber (boundary m).ι (ζ ≫ F.map (homOfLE le_sup_left).op) ≅
        (fiberSheaf F η).obj (op U) := eqToIso (congrArg (relFiber (boundary m).ι) hUeq)
    let eW : relFiber (boundary m).ι (ζ ≫ F.map (homOfLE le_sup_right).op) ≅
        (fiberSheaf F η).obj (op W) := eqToIso (congrArg (relFiber (boundary m).ι) hWeq)
    let eI : relFiber (boundary m).ι ((ζ ≫ F.map (homOfLE le_sup_left).op) ≫
          F.map (homOfLE inf_le_left).op) ≅
        (fiberSheaf F η).obj (op (U ⊓ W)) := eqToIso (congrArg (relFiber (boundary m).ι) hIeq)
    have hComm : (fiberSheaf F η).map (homOfLE le_sup_left : U ⟶ U ⊔ W).op ≫
        (fiberSheaf F η).map (homOfLE inf_le_left : U ⊓ W ⟶ U).op =
      (fiberSheaf F η).map (homOfLE le_sup_right : W ⟶ U ⊔ W).op ≫
        (fiberSheaf F η).map (homOfLE inf_le_right : U ⊓ W ⟶ W).op := by
      rw [← (fiberSheaf F η).map_comp, ← (fiberSheaf F η).map_comp]; rfl
    have : ((fiberSheaf F η).obj (op (U ⊔ W))).KanComplex := kanComplex_relFiber _ _
    have : ((fiberSheaf F η).obj (op U)).KanComplex := kanComplex_relFiber _ _
    have : ((fiberSheaf F η).obj (op W)).KanComplex := kanComplex_relFiber _ _
    have : ((fiberSheaf F η).obj (op (U ⊓ W))).KanComplex := kanComplex_relFiber _ _
    have : (relFiber (boundary m).ι ζ).KanComplex := kanComplex_relFiber _ _
    have : (relFiber (boundary m).ι (ζ ≫ F.map (homOfLE le_sup_left).op)).KanComplex :=
      kanComplex_relFiber _ _
    have : (relFiber (boundary m).ι (ζ ≫ F.map (homOfLE le_sup_right).op)).KanComplex :=
      kanComplex_relFiber _ _
    have : (relFiber (boundary m).ι ((ζ ≫ F.map (homOfLE le_sup_left).op) ≫
        F.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op)).KanComplex := kanComplex_relFiber _ _
    obtain ⟨R⟩ := KanFibrationReplacement.nonempty
      ((fiberSheaf F η).map (homOfLE inf_le_left : U ⊓ W ⟶ U).op)
    have : R.obj.KanComplex := R.kanComplex_obj
    have hA : eU.hom ≫ (fiberSheaf F η).map (homOfLE inf_le_left : U ⊓ W ⟶ U).op =
        relFiberMap (boundary m).ι (ζ ≫ F.map (homOfLE le_sup_left).op)
          (F.map (homOfLE inf_le_left).op) ≫ eI.hom := by
      apply pullback.hom_ext
      · have hU_to_I : (η ≫ F.map (homOfLE le_top : U ⟶ ⊤).op) ≫
            F.map (homOfLE inf_le_left : U ⊓ W ⟶ U).op =
            η ≫ F.map (homOfLE le_top : U ⊓ W ⟶ ⊤).op := by
          rw [Category.assoc, ← F.map_comp]; rfl
        have hL : (eU.hom ≫ (fiberSheaf F η).map (homOfLE inf_le_left : U ⊓ W ⟶ U).op) ≫
            pullback.fst _ _ =
            pullback.fst _ _ ≫ (ihom Δ[m]).map (F.map (homOfLE inf_le_left : U ⊓ W ⟶ U).op) := by
          dsimp only [eU, fiberSheaf]
          exact (Category.assoc _ _ _).trans
            ((congrArg (eqToHom (congrArg (relFiber (boundary m).ι) hUeq) ≫ ·)
              ((Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) (eqToHom_relFiber_fst (boundary m).ι hU_to_I)).trans
                  (relFiberMap_fst (boundary m).ι _ _)))).trans
              ((Category.assoc _ _ _).symm.trans
                (congrArg (· ≫ _) (eqToHom_relFiber_fst (boundary m).ι hUeq))))
        have hR : (relFiberMap (boundary m).ι (ζ ≫ F.map (homOfLE le_sup_left).op)
              (F.map (homOfLE inf_le_left).op) ≫ eI.hom) ≫ pullback.fst _ _ =
            pullback.fst _ _ ≫ (ihom Δ[m]).map (F.map (homOfLE inf_le_left : U ⊓ W ⟶ U).op) := by
          dsimp only [eI]
          exact (Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (eqToHom_relFiber_fst (boundary m).ι hIeq)).trans
              (relFiberMap_fst (boundary m).ι _ _))
        exact hL.trans hR.symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hSqEq : (ζ ≫ F.map (homOfLE le_sup_right : W ⟶ U ⊔ W).op) ≫
          F.map (homOfLE inf_le_right : U ⊓ W ⟶ W).op =
        (ζ ≫ F.map (homOfLE le_sup_left : U ⟶ U ⊔ W).op) ≫
          F.map (homOfLE inf_le_left : U ⊓ W ⟶ U).op := by
      dsimp only [ζ]
      simp only [Category.assoc, ← F.map_comp]
      rfl
    have hB : eW.hom ≫ (fiberSheaf F η).map (homOfLE inf_le_right : U ⊓ W ⟶ W).op =
        (relFiberMap (boundary m).ι (ζ ≫ F.map (homOfLE le_sup_right).op)
          (F.map (homOfLE inf_le_right).op) ≫
            eqToHom (congrArg (relFiber (boundary m).ι) hSqEq)) ≫ eI.hom := by
      apply pullback.hom_ext
      · have hW_to_I : (η ≫ F.map (homOfLE le_top : W ⟶ ⊤).op) ≫
            F.map (homOfLE inf_le_right : U ⊓ W ⟶ W).op =
            η ≫ F.map (homOfLE le_top : U ⊓ W ⟶ ⊤).op := by
          rw [Category.assoc, ← F.map_comp]; rfl
        have hL : (eW.hom ≫ (fiberSheaf F η).map (homOfLE inf_le_right : U ⊓ W ⟶ W).op) ≫
            pullback.fst _ _ =
            pullback.fst _ _ ≫ (ihom Δ[m]).map (F.map (homOfLE inf_le_right : U ⊓ W ⟶ W).op) := by
          dsimp only [eW, fiberSheaf]
          exact (Category.assoc _ _ _).trans
            ((congrArg (eqToHom (congrArg (relFiber (boundary m).ι) hWeq) ≫ ·)
              ((Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) (eqToHom_relFiber_fst (boundary m).ι hW_to_I)).trans
                  (relFiberMap_fst (boundary m).ι _ _)))).trans
              ((Category.assoc _ _ _).symm.trans
                (congrArg (· ≫ _) (eqToHom_relFiber_fst (boundary m).ι hWeq))))
        have hR : ((relFiberMap (boundary m).ι (ζ ≫ F.map (homOfLE le_sup_right).op)
              (F.map (homOfLE inf_le_right).op) ≫
                eqToHom (congrArg (relFiber (boundary m).ι) hSqEq)) ≫ eI.hom) ≫
              pullback.fst _ _ =
            pullback.fst _ _ ≫ (ihom Δ[m]).map (F.map (homOfLE inf_le_right : U ⊓ W ⟶ W).op) := by
          dsimp only [eI]
          exact (Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (eqToHom_relFiber_fst (boundary m).ι hIeq)).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) (eqToHom_relFiber_fst (boundary m).ι hSqEq)).trans
                  (relFiberMap_fst (boundary m).ι _ _))))
        exact hL.trans hR.symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have heURi : HasSimplicialHomotopyInverse (eU.hom ≫ R.i) := by
      let X₁ : KanHomotopyCategory.{v} :=
        ⟨relFiber (boundary m).ι (ζ ≫ F.map (homOfLE le_sup_left).op), inferInstance⟩
      let X₂ : KanHomotopyCategory.{v} := ⟨(fiberSheaf F η).obj (op U), inferInstance⟩
      let X₃ : KanHomotopyCategory.{v} := ⟨R.obj, inferInstance⟩
      have : IsIso (KanHomotopyCategory.classOf (X := X₁) (Y := X₂) eU.hom) :=
        (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
          (X := X₁) (Y := X₂) eU.hom).2 (hasSimplicialHomotopyInverse_of_isIso eU.hom)
      have : IsIso (KanHomotopyCategory.classOf (X := X₂) (Y := X₃) R.i) :=
        (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
          (X := X₂) (Y := X₃) R.i).2 R.hasSimplicialHomotopyInverse
      have hCompIso : IsIso (KanHomotopyCategory.classOf (X := X₁) (Y := X₃) (eU.hom ≫ R.i)) := by
        rw [KanHomotopyCategory.classOf_comp (Y := X₂)]
        infer_instance
      exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
        (X := X₁) (Y := X₃) (eU.hom ≫ R.i)).1 hCompIso
    have hTest := (isHomotopyCartesian_iff_of_kanCospan hRel.toCommSq
      (f' := R.p) (g' := (fiberSheaf F η).map (homOfLE inf_le_right : U ⊓ W ⟶ W).op)
      (eU.hom ≫ R.i) eW.hom eI.hom
      ((Category.assoc _ _ _).trans ((congrArg (eU.hom ≫ ·) R.fac).trans hA))
      hB heURi
      (hasSimplicialHomotopyInverse_of_isIso eW.hom)
      (hasSimplicialHomotopyInverse_of_isIso eI.hom)).1 hRel
    refine (isHomotopyCartesian_iff_exists ⟨hComm⟩).2 ⟨R, ?_⟩
    have hPbComm : (relFiberMap (boundary m).ι ζ (F.map (homOfLE le_sup_left).op) ≫ eU.hom ≫ R.i) ≫ R.p =
        (relFiberMap (boundary m).ι ζ (F.map (homOfLE le_sup_right).op) ≫ eW.hom) ≫
          (fiberSheaf F η).map (homOfLE inf_le_right : U ⊓ W ⟶ W).op :=
      calc _ = relFiberMap (boundary m).ι ζ (F.map (homOfLE le_sup_left).op) ≫
                  (eU.hom ≫ (R.i ≫ R.p)) := by simp only [Category.assoc]
        _ = relFiberMap (boundary m).ι ζ (F.map (homOfLE le_sup_left).op) ≫
                  (eU.hom ≫ (fiberSheaf F η).map (homOfLE inf_le_left : U ⊓ W ⟶ U).op) :=
              congrArg (fun u ↦ relFiberMap (boundary m).ι ζ (F.map (homOfLE le_sup_left).op) ≫ eU.hom ≫ u) R.fac
        _ = relFiberMap (boundary m).ι ζ (F.map (homOfLE le_sup_left).op) ≫
                  (relFiberMap (boundary m).ι (ζ ≫ F.map (homOfLE le_sup_left).op)
                    (F.map (homOfLE inf_le_left).op) ≫ eI.hom) :=
              congrArg (relFiberMap (boundary m).ι ζ (F.map (homOfLE le_sup_left).op) ≫ ·) hA
        _ = (relFiberMap (boundary m).ι ζ (F.map (homOfLE le_sup_left).op) ≫
                  relFiberMap (boundary m).ι (ζ ≫ F.map (homOfLE le_sup_left).op)
                    (F.map (homOfLE inf_le_left).op)) ≫ eI.hom := (Category.assoc _ _ _).symm
        _ = (relFiberMap (boundary m).ι ζ (F.map (homOfLE le_sup_right).op) ≫
                  (relFiberMap (boundary m).ι (ζ ≫ F.map (homOfLE le_sup_right).op)
                    (F.map (homOfLE inf_le_right).op) ≫
                    eqToHom (congrArg (relFiber (boundary m).ι) hSqEq))) ≫ eI.hom :=
              congrArg (· ≫ eI.hom) hRel.toCommSq.w
        _ = relFiberMap (boundary m).ι ζ (F.map (homOfLE le_sup_right).op) ≫
                  ((relFiberMap (boundary m).ι (ζ ≫ F.map (homOfLE le_sup_right).op)
                    (F.map (homOfLE inf_le_right).op) ≫
                    eqToHom (congrArg (relFiber (boundary m).ι) hSqEq)) ≫ eI.hom) :=
              Category.assoc _ _ _
        _ = relFiberMap (boundary m).ι ζ (F.map (homOfLE le_sup_right).op) ≫
                  (eW.hom ≫ (fiberSheaf F η).map (homOfLE inf_le_right : U ⊓ W ⟶ W).op) :=
              congrArg (relFiberMap (boundary m).ι ζ (F.map (homOfLE le_sup_right).op) ≫ ·) hB.symm
        _ = (relFiberMap (boundary m).ι ζ (F.map (homOfLE le_sup_right).op) ≫ eW.hom) ≫
                  (fiberSheaf F η).map (homOfLE inf_le_right : U ⊓ W ⟶ W).op := (Category.assoc _ _ _).symm
    have hGapEq : R.gap ⟨hComm⟩ =
        pullback.lift
          (relFiberMap (boundary m).ι ζ (F.map (homOfLE le_sup_left).op) ≫ eU.hom ≫ R.i)
          (relFiberMap (boundary m).ι ζ (F.map (homOfLE le_sup_right).op) ≫ eW.hom)
          hPbComm := by
      apply pullback.hom_ext
      · exact (KanFibrationReplacement.gap_fst R ⟨hComm⟩).trans
          ((show (fiberSheaf F η).map (homOfLE le_sup_left : U ⟶ U ⊔ W).op ≫ R.i =
              relFiberMap (boundary m).ι ζ (F.map (homOfLE le_sup_left).op) ≫ eU.hom ≫ R.i from
            Category.assoc _ _ _).trans (pullback.lift_fst _ _ hPbComm).symm)
      · exact (KanFibrationReplacement.gap_snd R ⟨hComm⟩).trans
          (pullback.lift_snd _ _ hPbComm).symm
    exact hGapEq.symm ▸ hTest

/-- **HTT Lemma `7.2.4.13` (strong connectivity stability).** If `F` is strongly `k`-connective on
`V ⊆ X`, then `fiberSheaf F η = ∗ ×_{F^{∂Δ^m}} F^{Δ^m}` is strongly `(k - m)`-connective on
`V ⊆ X`. -/
theorem IsStronglyConnectiveIn.fiberSheaf_sub {X : Type u} [TopologicalSpace X] [IsHeytingSpace X]
    {V : CompactOpens X} {F : (Opens V)ᵒᵖ ⥤ SSet.{v}} {k : ℤ}
    (hF : IsStronglyConnectiveIn V F k) {m : ℕ}
    (η : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op ⊤)) :
    IsStronglyConnectiveIn V (fiberSheaf F η) (k - m) := by
  intro U hUc n ζ
  let ηU : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op U) := η ≫ F.map (homOfLE le_top : U ⟶ ⊤).op
  let ζ0 : (∂Δ[n] : SSet.{v}) ⟶ relFiber (boundary m).ι ηU := ζ
  -- Use the pushout-product subcomplex `(∂Δ[m] ⊗ Δ[n]) ∪ (Δ[m] ⊗ ∂Δ[n]) ⊆ Δ[m] ⊗ Δ[n]`.
  let hPush := SSet.Subcomplex.unionProd.pushoutObjObj (boundary m) (boundary n)
  let topMap : (∂Δ[m] : SSet.{v}) ⊗ (Δ[n] : SSet.{v}) ⟶ F.obj (op U) :=
    CartesianMonoidalCategory.fst (∂Δ[m] : SSet.{v}) (Δ[n] : SSet.{v}) ≫ ηU
  let botMap : (Δ[m] : SSet.{v}) ⊗ (∂Δ[n] : SSet.{v}) ⟶ F.obj (op U) :=
    uncurry (ζ0 ≫ pullback.fst ((pre (boundary m).ι).app (F.obj (op U)))
      (functionSpaceDiagramPoint ηU))
  have hAgree : ((boundary m).ι ▷ (∂Δ[n] : SSet.{v})) ≫ botMap =
      ((∂Δ[m] : SSet.{v}) ◁ (boundary n).ι) ≫ topMap := by
    dsimp only [botMap, topMap]
    rw [← uncurry_pre_app, Category.assoc, pullback.condition, ← Category.assoc]
    have hTerm : ζ0 ≫ pullback.snd ((pre (boundary m).ι).app (F.obj (op U)))
        (functionSpaceDiagramPoint ηU) =
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (∂Δ[n] : SSet.{v}) ⟶ Δ[0]) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hTerm, uncurry_functionSpaceDiagramPoint]
    symm
    rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
  let ζ' : (((boundary m).unionProd (boundary n) : (Δ[m] ⊗ Δ[n]).Subcomplex) : SSet.{v}) ⟶
      F.obj (op U) :=
    hPush.isPushout.desc botMap topMap hAgree
  have : ((Δ[m] : SSet.{v}) ⊗ (Δ[n] : SSet.{v})).Finite := inferInstance
  have : ((Δ[m] : SSet.{v}) ⊗ (Δ[n] : SSet.{v})).HasDimensionLT (m + n + 1) := inferInstance
  obtain ⟨K, hK, hDimK, ι, Uα, hLe, hCov, hExt⟩ :=
    hF.extend_mono_finite ((boundary m).unionProd (boundary n)).ι (m := m + n) U hUc ζ'
  have hDimEq : ((m + n : ℕ) : ℤ) - k = (n : ℤ) - (k - m) := by omega
  refine ⟨K, hK, hDimEq ▸ hDimK, ι, Uα, hLe, hCov, fun α ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := hExt α
  let ηUα : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op (Uα α)) :=
    η ≫ F.map (homOfLE le_top : Uα α ⟶ ⊤).op
  have hηUα : ηU ≫ F.map (homOfLE (hLe α)).op = ηUα := by
    dsimp only [ηU, ηUα]; rw [Category.assoc, ← F.map_comp]; rfl
  have hCond : curry ψ ≫ (pre (boundary m).ι).app (F.obj (op (Uα α))) =
      stdSimplex.isTerminalObj₀.from Δ[n] ≫ functionSpaceDiagramPoint ηUα := by
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry]
    have hConst : stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{v}) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hConst, uncurry_functionSpaceDiagramPoint]
    calc ((boundary m).ι ▷ (Δ[n] : SSet.{v})) ≫ ψ
        = (hPush.inr ≫ hPush.ι) ≫ ψ := congrArg (· ≫ ψ) hPush.inr_ι.symm
      _ = hPush.inr ≫ (((boundary m).unionProd (boundary n)).ι ≫ ψ) := Category.assoc _ _ _
      _ = hPush.inr ≫ (ζ' ≫ F.map (homOfLE (hLe α)).op) := congrArg (hPush.inr ≫ ·) hψ
      _ = (hPush.inr ≫ ζ') ≫ F.map (homOfLE (hLe α)).op := (Category.assoc _ _ _).symm
      _ = topMap ≫ F.map (homOfLE (hLe α)).op :=
          congrArg (· ≫ _) (hPush.isPushout.inr_desc botMap topMap hAgree)
      _ = CartesianMonoidalCategory.fst (∂Δ[m] : SSet.{v}) (Δ[n] : SSet.{v}) ≫ ηUα := by
          dsimp only [topMap]; rw [Category.assoc, hηUα]
  let ηα : (Δ[n] : SSet.{v}) ⟶ (fiberSheaf F η).obj (op (Uα α)) :=
    pullback.lift (curry ψ) (stdSimplex.isTerminalObj₀.from Δ[n]) hCond
  refine ⟨ηα, ?_⟩
  change (boundary n).ι ≫ ηα = ζ0 ≫ (fiberSheaf F η).map (homOfLE (hLe α)).op
  apply pullback.hom_ext
  · dsimp only [ηα, fiberSheaf]
    rw [Category.assoc, pullback.lift_fst]
    apply uncurry_injective
    have hL : uncurry ((boundary n).ι ≫ curry ψ) = botMap ≫ F.map (homOfLE (hLe α)).op :=
      calc uncurry ((boundary n).ι ≫ curry ψ)
          = ((Δ[m] : SSet.{v}) ◁ (boundary n).ι) ≫ ψ := by
              rw [uncurry_natural_left, uncurry_curry]
        _ = (hPush.inl ≫ hPush.ι) ≫ ψ := congrArg (· ≫ ψ) hPush.inl_ι.symm
        _ = hPush.inl ≫ (((boundary m).unionProd (boundary n)).ι ≫ ψ) := Category.assoc _ _ _
        _ = hPush.inl ≫ (ζ' ≫ F.map (homOfLE (hLe α)).op) := congrArg (hPush.inl ≫ ·) hψ
        _ = (hPush.inl ≫ ζ') ≫ F.map (homOfLE (hLe α)).op := (Category.assoc _ _ _).symm
        _ = botMap ≫ F.map (homOfLE (hLe α)).op :=
              congrArg (· ≫ _) (hPush.isPushout.inl_desc botMap topMap hAgree)
    rw [hL]
    dsimp only [botMap]
    have hR : (ζ0 ≫ relFiberMap (boundary m).ι ηU (F.map (homOfLE (hLe α)).op) ≫
          eqToHom (congrArg (relFiber (boundary m).ι) hηUα)) ≫ pullback.fst _ _ =
        (ζ0 ≫ pullback.fst _ _) ≫ (ihom Δ[m]).map (F.map (homOfLE (hLe α)).op) :=
      calc _ = ζ0 ≫ ((relFiberMap (boundary m).ι ηU (F.map (homOfLE (hLe α)).op) ≫
                  eqToHom (congrArg (relFiber (boundary m).ι) hηUα)) ≫ pullback.fst _ _) :=
                Category.assoc _ _ _
        _ = ζ0 ≫ (relFiberMap (boundary m).ι ηU (F.map (homOfLE (hLe α)).op) ≫
              (eqToHom (congrArg (relFiber (boundary m).ι) hηUα) ≫ pullback.fst _ _)) :=
                congrArg (ζ0 ≫ ·) (Category.assoc _ _ _)
        _ = ζ0 ≫ (relFiberMap (boundary m).ι ηU (F.map (homOfLE (hLe α)).op) ≫
              pullback.fst _ _) :=
                congrArg (fun u ↦ ζ0 ≫ relFiberMap (boundary m).ι ηU (F.map (homOfLE (hLe α)).op) ≫ u)
                  (eqToHom_relFiber_fst (boundary m).ι hηUα)
        _ = ζ0 ≫ (pullback.fst _ _ ≫ (ihom Δ[m]).map (F.map (homOfLE (hLe α)).op)) :=
                congrArg (ζ0 ≫ ·) (relFiberMap_fst (boundary m).ι ηU (F.map (homOfLE (hLe α)).op))
        _ = (ζ0 ≫ pullback.fst _ _) ≫ (ihom Δ[m]).map (F.map (homOfLE (hLe α)).op) :=
                (Category.assoc _ _ _).symm
    rw [hR, uncurry_natural_right]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-! ### Section 5: The Heyting-dimension vanishing theorem (HTT Theorem `7.2.4.14`) -/

/-- Condition (1) of HTT Theorem `7.2.4.14` for a sheaf `F` on `W : CompactOpens X`:
global relative extension up to simplicial homotopy relative to `∂Δ[m]`. -/
@[expose]
def SatisfiesVanishingRel {X : Type u} [TopologicalSpace X] (W : CompactOpens X)
    (F : (Opens W)ᵒᵖ ⥤ SSet.{v}) (k : ℤ) : Prop :=
  ∀ (U V : Opens W), IsCompact (U : Set W) → IsCompact (V : Set W) → (hUV : U ≤ V) →
    ∀ (m : ℕ) (ζ : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op V)) (η : (Δ[m] : SSet.{v}) ⟶ F.obj (op U)),
      (boundary m).ι ≫ η = ζ ≫ F.map (homOfLE hUV).op →
      ∃ (K : Set W) (hK : IsCocompactClosedIn (V : Set W) K)
        (hKSub : K ⊆ (V : Set W) \ (U : Set W)),
        HasHeytingDimLTInt (closure ((↑) '' K : Set X) : Set X) ((m : ℤ) - k) ∧
        ∃ (η' : (Δ[m] : SSet.{v}) ⟶ F.obj (op ⟨(V : Set W) \ K, hK.2.1⟩)),
          (boundary m).ι ≫ η' =
            ζ ≫ F.map (homOfLE (show (⟨(V : Set W) \ K, hK.2.1⟩ : Opens W) ≤ V from
              Set.sdiff_subset)).op ∧
          ∃ (H : SSet.Homotopy
              (η' ≫ F.map (homOfLE (show U ≤ ⟨(V : Set W) \ K, hK.2.1⟩ from
                fun _ hxU ↦ ⟨hUV hxU, fun hxK ↦ (hKSub hxK).2 hxU⟩)).op)
              η),
            ((boundary m).ι ▷ (Δ[1] : SSet.{v})) ≫ H.h =
              CartesianMonoidalCategory.fst (∂Δ[m] : SSet.{v}) Δ[1] ≫
                (ζ ≫ F.map (homOfLE hUV).op)

/-- Condition (2) of HTT Theorem `7.2.4.14` for a sheaf `F` on `W : CompactOpens X`:
global absolute extension `Δ[m] ⟶ F(V \ K)`. -/
@[expose]
def SatisfiesVanishingAbs {X : Type u} [TopologicalSpace X] (W : CompactOpens X)
    (F : (Opens W)ᵒᵖ ⥤ SSet.{v}) (k : ℤ) : Prop :=
  ∀ (V : Opens W), IsCompact (V : Set W) →
    ∀ (m : ℕ) (ζ : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op V)),
      ∃ (K : Set W) (hK : IsCocompactClosedIn (V : Set W) K),
        HasHeytingDimLTInt (closure ((↑) '' K : Set X) : Set X) ((m : ℤ) - k) ∧
        ∃ (η' : (Δ[m] : SSet.{v}) ⟶ F.obj (op ⟨(V : Set W) \ K, hK.2.1⟩)),
          (boundary m).ι ≫ η' =
            ζ ≫ F.map (homOfLE (show (⟨(V : Set W) \ K, hK.2.1⟩ : Opens W) ≤ V from
              Set.sdiff_subset)).op

/-- Base-level `m = 0` relative extension property used in the inductive proof of HTT Theorem
`7.2.4.14`: for any `V : CompactOpens X`, any Heyting Kan sheaf `F` on `V` that is strongly
`k`-connective, any compact open `U : Opens V`, and any vertex `η : Δ[0] ⟶ F(U)`, there exists
`K ⊆ V \ U` cocompact closed in `V` with `dim(closure K) < -k` and a vertex `η' : Δ[0] ⟶ F(V \ K)`
whose restriction to `U` lies in the same `π₀`-component as `η`. -/
private theorem vanishing_zero_aux {X : Type u} [TopologicalSpace X] [hX : IsHeytingSpace X]
    {n : ℕ} (hDimX : HasHeytingDimLE X (n : Ordinal.{u})) :
    ∀ (d : ℕ) (k : ℤ), k = (d : ℤ) - (n : ℤ) - 1 →
      ∀ (V : CompactOpens X) (F : (Opens V)ᵒᵖ ⥤ SSet.{v}),
        IsHeytingKanSheaf F → IsStronglyConnectiveIn V F k →
        ∀ (U : Opens V), IsCompact (U : Set V) →
          ∀ (η : (Δ[0] : SSet.{v}) ⟶ F.obj (op U)),
            ∃ (K : Set V) (hK : IsCocompactClosedIn (Set.univ : Set V) K)
              (hKSub : K ⊆ (U : Set V)ᶜ),
              HasHeytingDimLTInt (closure ((↑) '' K : Set X) : Set X) (-k) ∧
              ∃ (η' : (Δ[0] : SSet.{v}) ⟶ F.obj (op ⟨Kᶜ, by
                  simpa only [← Set.compl_eq_univ_sdiff] using hK.2.1⟩)),
                SSet.π₀.mk (SSet.yonedaEquiv
                  (η' ≫ F.map (homOfLE (show U ≤ ⟨Kᶜ, by
                      simpa only [← Set.compl_eq_univ_sdiff] using hK.2.1⟩ from
                    fun x hxU hxK ↦ hKSub hxK hxU)).op)) =
                SSet.π₀.mk (SSet.yonedaEquiv η) := by
  intro d
  induction d with
  | zero =>
    intro k hk V F _ _ U hUc η
    have hkVal : -k = (n : ℤ) + 1 := by omega
    let K : Set V := (U : Set V)ᶜ
    have hK : IsCocompactClosedIn (Set.univ : Set V) K := by
      refine ⟨Set.subset_univ _, ?_, ?_⟩
      · simpa only [← Set.compl_eq_univ_sdiff, compl_compl, K] using U.isOpen
      · simpa only [← Set.compl_eq_univ_sdiff, compl_compl, K] using hUc
    have hKInX : IsCocompactClosedIn (V : Set X) ((↑) '' K : Set X) := by
      refine ⟨fun _ ⟨x, _, h⟩ ↦ h ▸ x.2, ?_, ?_⟩
      · have hEq : (V : Set X) \ ((↑) '' K : Set X) = ((↑) '' (U : Set V) : Set X) := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_image, Set.mem_compl_iff, Subtype.exists, K]
          constructor
          · rintro ⟨hxV, hxNotK⟩
            refine ⟨x, hxV, ?_, rfl⟩
            by_contra hxNotU
            exact hxNotK ⟨x, hxV, hxNotU, rfl⟩
          · rintro ⟨y, hyV, hyU, rfl⟩
            exact ⟨hyV, fun ⟨z, _, hzNotU, hzy⟩ ↦ hzNotU (by subst hzy; exact hyU)⟩
        rw [hEq]
        exact V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ U.isOpen
      · have hEq : (V : Set X) \ ((↑) '' K : Set X) = ((↑) '' (U : Set V) : Set X) := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_image, Set.mem_compl_iff, Subtype.exists, K]
          constructor
          · rintro ⟨hxV, hxNotK⟩
            refine ⟨x, hxV, ?_, rfl⟩
            by_contra hxNotU
            exact hxNotK ⟨x, hxV, hxNotU, rfl⟩
          · rintro ⟨y, hyV, hyU, rfl⟩
            exact ⟨hyV, fun ⟨z, _, hzNotU, hzy⟩ ↦ hzNotU (by subst hzy; exact hyU)⟩
        rw [hEq]
        exact hUc.image continuous_subtype_val
    have hClCocomp : IsCocompactClosed (closure ((↑) '' K : Set X)) :=
      hKInX.isCocompactClosed_closure V.isOpen V.isCompact
    have hDimK : HasHeytingDimLTInt (closure ((↑) '' K : Set X) : Set X) (-k) := by
      rw [hkVal, hasHeytingDimLTInt_nat_succ]
      exact hDimX.of_cocompactClosed hClCocomp
    have hEqOpen : (⟨Kᶜ, by simpa only [← Set.compl_eq_univ_sdiff] using hK.2.1⟩ : Opens V) = U := by
      ext x; simp [K]
    refine ⟨K, hK, Set.Subset.rfl, hDimK, η ≫ F.map (eqToIso hEqOpen).hom.op, ?_⟩
    rw [Category.assoc, ← F.map_comp]
    have hId : (eqToIso hEqOpen).hom.op ≫
        (homOfLE (show U ≤ ⟨Kᶜ, by simpa only [← Set.compl_eq_univ_sdiff] using hK.2.1⟩ from
          fun _ hxU hxK ↦ hxK hxU)).op = 𝟙 (op U) := rfl
    rw [hId, F.map_id, Category.comp_id]
  | succ d ih =>
    intro k hk V F hF hStrong U hUc η
    have : IsHeytingSpace V := IsHeytingSpace.of_compactOpen V.isOpen V.isCompact
    -- Step 1: Apply strong `k`-connectivity at `m = 0` to `⊤ : Opens V` with unique map `∂Δ[0] ⟶ F(⊤)`.
    let ζ₀ : (∂Δ[0] : SSet.{v}) ⟶ F.obj (op ⊤) := isInitialBoundaryZero.to _
    obtain ⟨K₀, hK₀, hDimK₀, ι₀, Vα₀, hLe₀, hCov₀, hExt₀⟩ :=
      hStrong ⊤ isCompact_univ 0 ζ₀
    -- Replace `K₀` by `K₀' := K₀ \ U` so `K₀' ∩ U = ∅`, and refine `V \ K₀'` by finitely many
    -- compact opens `W 0, ..., W (r - 1)` with points `ψ j : Δ[0] ⟶ F(W j)`.
    have hK₀InX : IsCocompactClosedIn (V : Set X) ((↑) '' K₀ : Set X) := by
      refine ⟨fun _ ⟨x, _, h⟩ ↦ h ▸ x.2, ?_, ?_⟩
      · have hEq : (V : Set X) \ ((↑) '' K₀ : Set X) =
            ((↑) '' ((Set.univ : Set V) \ K₀) : Set X) := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
          constructor
          · rintro ⟨hxV, hxNot⟩
            exact ⟨x, hxV, fun h ↦ hxNot ⟨x, hxV, h, rfl⟩, rfl⟩
          · rintro ⟨y, hyV, hyNot, rfl⟩
            exact ⟨hyV, fun ⟨z, hzV, hz, hzy⟩ ↦
              hyNot ((Subtype.ext hzy : (⟨z, hzV⟩ : V) = ⟨y, hyV⟩) ▸ hz)⟩
        rw [hEq]
        exact V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hK₀.2.1
      · have hEq : (V : Set X) \ ((↑) '' K₀ : Set X) =
            ((↑) '' ((Set.univ : Set V) \ K₀) : Set X) := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
          constructor
          · rintro ⟨hxV, hxNot⟩
            exact ⟨x, hxV, fun h ↦ hxNot ⟨x, hxV, h, rfl⟩, rfl⟩
          · rintro ⟨y, hyV, hyNot, rfl⟩
            exact ⟨hyV, fun ⟨z, hzV, hz, hzy⟩ ↦
              hyNot ((Subtype.ext hzy : (⟨z, hzV⟩ : V) = ⟨y, hyV⟩) ▸ hz)⟩
        rw [hEq]
        exact hK₀.2.2.image continuous_subtype_val
    have hK₀ClCocomp : IsCocompactClosed (closure ((↑) '' K₀ : Set X)) :=
      hK₀InX.isCocompactClosed_closure V.isOpen V.isCompact
    let V₀Open : Opens V := ⟨(Set.univ : Set V) \ K₀, hK₀.2.1⟩
    obtain ⟨r, W, idx, hWc, hWLe, hWCov⟩ :=
      exists_finite_compactOpen_refinement (W := V₀Open) hK₀.2.2 Vα₀ hCov₀
    have hWPt : ∀ j : Fin r, ∃ ψ : (Δ[0] : SSet.{v}) ⟶ F.obj (op (W j)), True := fun j ↦ by
      obtain ⟨ψ₀, _⟩ := hExt₀ (idx j)
      exact ⟨ψ₀ ≫ F.map (homOfLE (hWLe j)).op, trivial⟩
    choose ψ hψ using hWPt
    -- Step 2: Induct over `j = 0, ..., r` adding `W 0, ..., W (j - 1)` one by one to `U`.
    have hAdd : ∀ (j : ℕ) (hj : j ≤ r),
        ∃ (Kj : Set V) (hKj : IsCocompactClosedIn (Set.univ : Set V) Kj)
          (hKjSub : Kj ⊆ (U : Set V)ᶜ),
          HasHeytingDimLTInt (closure ((↑) '' Kj : Set X) : Set X) (-k) ∧
          let Uj : Opens V :=
            ⟨((U : Set V) ∪ ⋃ (l : Fin r) (_ : l.1 < j), (W l : Set V)) \ Kj,
              (U.isOpen.union (isOpen_iUnion fun l ↦ isOpen_iUnion fun _ ↦ (W l).isOpen)).inter
                (by simpa only [← Set.compl_eq_univ_sdiff] using hKj.2.1)⟩
          IsCompact (Uj : Set V) ∧
          ∃ (ηj : (Δ[0] : SSet.{v}) ⟶ F.obj (op Uj)),
            SSet.π₀.mk (SSet.yonedaEquiv
              (ηj ≫ F.map (homOfLE (show U ≤ Uj from
                fun _ hxU ↦ ⟨Or.inl hxU, fun hxK ↦ hKjSub hxK hxU⟩)).op)) =
            SSet.π₀.mk (SSet.yonedaEquiv η) := by
      intro j
      induction j with
      | zero =>
        intro _
        have hEmptyCl : IsEmpty (closure ((↑) '' (∅ : Set V) : Set X) : Set X) := by simp
        have hKj : IsCocompactClosedIn (Set.univ : Set V) ∅ :=
          isCocompactClosedIn_empty isOpen_univ isCompact_univ
        refine ⟨∅, hKj, Set.empty_subset _, hasHeytingDimLTInt_of_isEmpty _ _, ?_, ?_⟩
        · have hEq : ((U : Set V) ∪ ⋃ (l : Fin r) (_ : l.1 < 0), (W l : Set V)) \ ∅ =
              (U : Set V) := by simp
          show IsCompact (((U : Set V) ∪ ⋃ (l : Fin r) (_ : l.1 < 0), (W l : Set V)) \ ∅)
          rw [hEq]
          exact hUc
        · have hEq : (⟨((U : Set V) ∪ ⋃ (l : Fin r) (_ : l.1 < 0), (W l : Set V)) \ ∅,
              (U.isOpen.union (isOpen_iUnion fun l ↦ isOpen_iUnion fun _ ↦ (W l).isOpen)).inter
                (by simpa only [← Set.compl_eq_univ_sdiff] using hKj.2.1)⟩ :
              Opens V) = U := by ext x; simp
          refine ⟨η ≫ F.map (eqToIso hEq).hom.op, ?_⟩
          rw [Category.assoc, ← F.map_comp]
          have hId : (eqToIso hEq).hom.op ≫
              (homOfLE (show U ≤ ⟨((U : Set V) ∪ ⋃ (l : Fin r) (_ : l.1 < 0), (W l : Set V)) \ ∅,
                (U.isOpen.union (isOpen_iUnion fun l ↦ isOpen_iUnion fun _ ↦ (W l).isOpen)).inter
                  (by simpa only [← Set.compl_eq_univ_sdiff] using hKj.2.1)⟩ from
                fun _ hxU ↦ ⟨Or.inl hxU, fun hxK ↦ hxK⟩)).op = 𝟙 (op U) := rfl
          rw [hId, F.map_id, Category.comp_id]
      | succ j ihj =>
        intro hj
        obtain ⟨Kj, hKj, hKjSub, hDimKj, hUjComp, ηj, hηj⟩ := ihj (Nat.le_of_succ_le hj)
        let Uj : Opens V :=
          ⟨((U : Set V) ∪ ⋃ (l : Fin r) (_ : l.1 < j), (W l : Set V)) \ Kj,
            (U.isOpen.union (isOpen_iUnion fun l ↦ isOpen_iUnion fun _ ↦ (W l).isOpen)).inter
              (by simpa only [← Set.compl_eq_univ_sdiff] using hKj.2.1)⟩
        let jFin : Fin r := ⟨j, hj⟩
        let Wj : Opens V := W jFin
        -- Form the intersection compact open `I := Uj ⊓ Wj` in `X`!
        let IX : CompactOpens X :=
          ⟨((↑) '' ((Uj ⊓ Wj : Opens V) : Set V) : Set X),
            V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (Uj ⊓ Wj).isOpen,
            (IsHeytingSpace.isCompact_inter_of_isOpen Uj.isOpen hUjComp Wj.isOpen
              (hWc jFin)).image continuous_subtype_val⟩
        have hIXLeV : (IX : Set X) ⊆ (V : Set X) := fun _ ⟨x, _, h⟩ ↦ h ▸ x.2
        -- Restrict `F` to `IX` and form the path-space fiber sheaf `F' = ∗ ×_{F^{∂Δ¹}} F^{Δ¹}`!
        let F_I : (Opens IX)ᵒᵖ ⥤ SSet.{v} := restrictSheaf hIXLeV F
        have hF_I_sheaf : IsHeytingKanSheaf F_I := hF.restrict hIXLeV
        have hF_I_strong : IsStronglyConnectiveIn IX F_I k := hStrong.restrict hIXLeV
        have hTopEq : openInclusionMap hIXLeV (⊤ : Opens IX) = Uj ⊓ Wj := by
          ext x
          change (x : X) ∈ ((↑) '' (Set.univ : Set IX) : Set X) ↔ x ∈ Uj ⊓ Wj
          simp only [Set.mem_image, Set.mem_univ, true_and]
          constructor
          · rintro ⟨⟨y, ⟨z, hz, rfl⟩⟩, hyx⟩
            exact (Subtype.ext hyx : z = x) ▸ hz
          · intro h
            exact ⟨⟨x.1, ⟨x, h, rfl⟩⟩, rfl⟩
        let eTop : F_I.obj (op ⊤) ≅ F.obj (op (Uj ⊓ Wj)) :=
          F.mapIso (eqToIso hTopEq.symm).op
        let ηI : (Δ[0] : SSet.{v}) ⟶ F_I.obj (op ⊤) :=
          ηj ≫ F.map (homOfLE inf_le_left : Uj ⊓ Wj ⟶ Uj).op ≫ eTop.inv
        let ψI : (Δ[0] : SSet.{v}) ⟶ F_I.obj (op ⊤) :=
          ψ jFin ≫ F.map (homOfLE inf_le_right : Uj ⊓ Wj ⟶ Wj).op ≫ eTop.inv
        let ζI : (∂Δ[1] : SSet.{v}) ⟶ F_I.obj (op ⊤) := boundaryOnePair ηI ψI
        let F' : (Opens IX)ᵒᵖ ⥤ SSet.{v} := fiberSheaf F_I ζI
        have hF'_sheaf : IsHeytingKanSheaf F' := fiberSheaf_isHeytingKanSheaf hF_I_sheaf ζI
        have hF'_strong : IsStronglyConnectiveIn IX F' (k - 1) :=
          hF_I_strong.fiberSheaf_sub ζI
        -- Apply the outer induction hypothesis `ih` to `F'` at `k - 1` with `U = ⊥`!
        have hBotNonempty : Nonempty (F'.obj (op ⊥) _⦋0⦌) := by
          have := hF'_sheaf.kan ⊥
          exact nonempty_obj0_of_isWeaklyContractible hF'_sheaf.empty_contractible
        obtain ⟨vBot⟩ := hBotNonempty
        obtain ⟨Kint, hKint, _, hDimKint, ηPath, _⟩ :=
          ih (k - 1) (by omega) IX F' hF'_sheaf hF'_strong ⊥ isCompact_empty
            (SSet.yonedaEquiv.symm vBot)
        -- `Kint` is cocompact closed in `IX`, so its ambient image `KintX` is cocompact closed in
        -- `IX`, and `closure KintX` has Heyting dimension `< -(k - 1) = (-k) + 1`.
        let KintX : Set X := ((↑) '' Kint : Set X)
        have hKintInIX : IsCocompactClosedIn (IX : Set X) KintX := by
          refine ⟨fun _ ⟨x, _, h⟩ ↦ h ▸ x.2, ?_, ?_⟩
          · have hEq : (IX : Set X) \ KintX = ((↑) '' ((Set.univ : Set IX) \ Kint) : Set X) := by
              ext x
              simp only [Set.mem_sdiff, Set.mem_image, Set.mem_univ, true_and, Subtype.exists,
                KintX]
              constructor
              · rintro ⟨hxI, hxNot⟩
                exact ⟨x, hxI, fun h ↦ hxNot ⟨x, hxI, h, rfl⟩, rfl⟩
              · rintro ⟨y, hyI, hyNot, rfl⟩
                exact ⟨hyI, fun ⟨z, _, hz, hzy⟩ ↦ hyNot (by subst hzy; exact hz)⟩
            rw [hEq]
            exact IX.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hKint.2.1
          · have hEq : (IX : Set X) \ KintX = ((↑) '' ((Set.univ : Set IX) \ Kint) : Set X) := by
              ext x
              simp only [Set.mem_sdiff, Set.mem_image, Set.mem_univ, true_and, Subtype.exists,
                KintX]
              constructor
              · rintro ⟨hxI, hxNot⟩
                exact ⟨x, hxI, fun h ↦ hxNot ⟨x, hxI, h, rfl⟩, rfl⟩
              · rintro ⟨y, hyI, hyNot, rfl⟩
                exact ⟨hyI, fun ⟨z, _, hz, hzy⟩ ↦ hyNot (by subst hzy; exact hz)⟩
            rw [hEq]
            exact hKint.2.2.image continuous_subtype_val
        have hClKintCocomp : IsCocompactClosed (closure KintX) :=
          hKintInIX.isCocompactClosed_closure IX.isOpen IX.isCompact
        have hBdryCocomp : IsCocompactClosed (closure KintX \ KintX) :=
          hKintInIX.isCocompactClosed_closure_diff IX.isOpen IX.isCompact
        have hDimBdry : HasHeytingDimLTInt (closure KintX \ KintX : Set X) (-k) := by
          have hDim1 : HasHeytingDimLTInt (closure KintX : Set X) ((-k) + 1) := by
            have heq : -(k - 1) = (-k) + 1 := by omega
            simpa only [heq] using hDimKint
          exact hKintInIX.hasHeytingDimLTInt_closure_diff IX.isOpen IX.isCompact hDim1
        -- Set `Wj' := Wj \ (Subtype.val ⁻¹' closure KintX)` (compact open in `V`!).
        let Wj' : Opens V :=
          ⟨(Wj : Set V) ∩ ((↑) ⁻¹' (closure KintX)ᶜ),
            Wj.isOpen.inter (hClKintCocomp.1.preimage continuous_subtype_val)⟩
        have hWj'Comp : IsCompact (Wj' : Set V) := by
          rw [Topology.IsInducing.subtypeVal.isCompact_iff]
          have hEq : ((↑) '' (Wj' : Set V) : Set X) =
              ((↑) '' (Wj : Set V) : Set X) ∩ (closure KintX)ᶜ := by
            ext x
            simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
              Wj', Opens.coe_mk]
            constructor
            · rintro ⟨y, ⟨hyW, hyCl⟩, rfl⟩; exact ⟨⟨y, hyW, rfl⟩, hyCl⟩
            · rintro ⟨⟨y, hyW, rfl⟩, hyCl⟩; exact ⟨y, ⟨hyW, hyCl⟩, rfl⟩
          show IsCompact ((↑) '' (Wj' : Set V) : Set X)
          rw [hEq]
          exact hX.isCompact_inter_of_isOpen
            (V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ Wj.isOpen)
            ((hWc jFin).image continuous_subtype_val)
            hClKintCocomp.1 hClKintCocomp.2
        have hWj'Le : Wj' ≤ Wj := fun _ hx ↦ hx.1
        -- Check `Uj ⊓ Wj' = openInclusionMap hIXLeV ⟨Kintᶜ, hKint.2.1⟩`!
        have hInterEq : openInclusionMap hIXLeV ⟨Kintᶜ, by simpa only [← Set.compl_eq_univ_sdiff] using hKint.2.1⟩ =
            Uj ⊓ Wj' := by
          ext x
          change (x : X) ∈ ((↑) '' (Kintᶜ : Set IX) : Set X) ↔ x ∈ Uj ∧ x ∈ Wj ∧ (x : X) ∉ closure KintX
          simp only [Set.mem_image, Set.mem_compl_iff]
          constructor
          · rintro ⟨y, hyNotKint, hyx⟩
            obtain ⟨z, hzIW, hzy⟩ := y.2
            have hzEq : z = x := Subtype.ext (hzy.trans hyx)
            rw [← hzEq]
            refine ⟨hzIW.1, hzIW.2, fun hzCl ↦ ?_⟩
            have hyKintX : (y : X) ∈ KintX :=
              hKintInIX.closure_inter_eq ▸ ⟨hzy ▸ hzCl, y.2⟩
            obtain ⟨w, hwKint, hwy⟩ := hyKintX
            exact hyNotKint (Subtype.ext hwy ▸ hwKint)
          · rintro ⟨hxUj, hxWj, hxNotCl⟩
            refine ⟨⟨x.1, ⟨x, ⟨hxUj, hxWj⟩, rfl⟩⟩, fun hxKint ↦ ?_, rfl⟩
            exact hxNotCl (subset_closure ⟨⟨x.1, ⟨x, ⟨hxUj, hxWj⟩, rfl⟩⟩, hxKint, rfl⟩)
        -- Extract the path in `F(Uj ⊓ Wj')` joining `ηj|_{Uj ⊓ Wj'}` and `ψ jFin|_{Uj ⊓ Wj'}`!
        let σ : (Δ[1] : SSet.{v}) ⟶ F_I.obj (op ⟨Kintᶜ, by simpa only [← Set.compl_eq_univ_sdiff] using hKint.2.1⟩) :=
          (relFiberVertexEquiv (boundary 1).ι _ ηPath).1
        have hσBdry : (boundary 1).ι ≫ σ =
            ζI ≫ F_I.map (homOfLE le_top :
              ⟨Kintᶜ, by simpa only [← Set.compl_eq_univ_sdiff] using hKint.2.1⟩ ⟶ ⊤).op :=
          (relFiberVertexEquiv (boundary 1).ι _ ηPath).2
        let eInt : F_I.obj (op ⟨Kintᶜ, by simpa only [← Set.compl_eq_univ_sdiff] using hKint.2.1⟩) ≅
            F.obj (op (Uj ⊓ Wj')) := F.mapIso (eqToIso hInterEq.symm).op
        have hσBdry' : (boundary 1).ι ≫ (σ ≫ eInt.hom) =
            boundaryOnePair
              (ηj ≫ F.map (homOfLE inf_le_left : Uj ⊓ Wj' ⟶ Uj).op)
              ((ψ jFin ≫ F.map (homOfLE hWj'Le).op) ≫
                F.map (homOfLE inf_le_right : Uj ⊓ Wj' ⟶ Wj').op) := by
          rw [← Category.assoc, hσBdry, Category.assoc]
          dsimp only [ζI]
          rw [boundaryOnePair_comp]
          congr 1
          · dsimp only [ηI, eTop, eInt, F_I, restrictSheaf]
            simp only [Category.assoc, Functor.mapIso_hom, Functor.mapIso_inv, Functor.comp_map,
              ← F.map_comp]
            rfl
          · dsimp only [ψI, eTop, eInt, F_I, restrictSheaf]
            simp only [Category.assoc, Functor.mapIso_hom, Functor.mapIso_inv, Functor.comp_map,
              ← F.map_comp]
            rfl
        have hSameInt :
            SSet.π₀.mk (SSet.yonedaEquiv
              (ηj ≫ F.map (homOfLE inf_le_left : Uj ⊓ Wj' ⟶ Uj).op)) =
            SSet.π₀.mk (SSet.yonedaEquiv
              ((ψ jFin ≫ F.map (homOfLE hWj'Le).op) ≫
                F.map (homOfLE inf_le_right : Uj ⊓ Wj' ⟶ Wj').op)) :=
          piZero_eq_of_boundaryOnePair_ext hσBdry'
        -- Apply Mayer–Vietoris homotopy-pullback gluing on `Uj ⊔ Wj'`!
        have := hF.kan (Uj ⊔ Wj')
        have := hF.kan Uj
        have := hF.kan Wj'
        have := hF.kan (Uj ⊓ Wj')
        obtain ⟨ηGlued, hηGlued⟩ :=
          exists_vertex_sameComponent_of_isHomotopyCartesian
            (hF.mayerVietoris Uj Wj' hUjComp hWj'Comp)
            ηj (ψ jFin ≫ F.map (homOfLE hWj'Le).op) hSameInt
        -- Define `Kadd := ((↑) ⁻¹' (closure KintX \ KintX)) \ (Uj : Set V)` and `Knew := Kj ∪ Kadd`.
        let Kadd : Set V := ((↑) ⁻¹' (closure KintX \ KintX)) \ (Uj : Set V)
        have hKaddCocomp : IsCocompactClosedIn (Set.univ : Set V) Kadd := by
          have hDiff : (Set.univ : Set V) \ Kadd =
              ((↑) ⁻¹' (closure KintX \ KintX)ᶜ) ∪ (Uj : Set V) := by
            ext x
            simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union, Set.mem_preimage,
              Set.mem_compl_iff, Kadd]
            tauto
          refine ⟨Set.subset_univ _, ?_, ?_⟩
          · rw [hDiff]
            exact (hBdryCocomp.1.preimage continuous_subtype_val).union Uj.isOpen
          · rw [hDiff]
            have hPreComp : IsCompact (((↑) ⁻¹' (closure KintX \ KintX)ᶜ : Set V)) := by
              rw [Topology.IsInducing.subtypeVal.isCompact_iff]
              have hEq : ((↑) '' ((↑) ⁻¹' (closure KintX \ KintX)ᶜ : Set V) : Set X) =
                  (closure KintX \ KintX)ᶜ ∩ (V : Set X) := by
                ext x
                simp only [Set.mem_image, Set.mem_preimage, Set.mem_compl_iff, Set.mem_inter_iff,
                  Subtype.exists]
                constructor
                · rintro ⟨a, ha, haNot, rfl⟩; exact ⟨haNot, ha⟩
                · rintro ⟨hxNot, hxV⟩; exact ⟨x, hxV, hxNot, rfl⟩
              show IsCompact ((↑) '' ((↑) ⁻¹' (closure KintX \ KintX)ᶜ : Set V) : Set X)
              rw [hEq]
              exact hX.isCompact_inter_of_isOpen hBdryCocomp.1 hBdryCocomp.2 V.isOpen V.isCompact
            exact hPreComp.union hUjComp
        let Knew : Set V := Kj ∪ Kadd
        have hKnew : IsCocompactClosedIn (Set.univ : Set V) Knew := hKj.union hKaddCocomp
        have hKnewSub : Knew ⊆ (U : Set V)ᶜ := by
          rintro x (hxKj | hxKadd) hxU
          · exact hKjSub hxKj hxU
          · exact hxKadd.2 ⟨Or.inl hxU, fun hxKj' ↦ hKjSub hxKj' hxU⟩
        have hKnewInX : IsCocompactClosedIn (V : Set X) ((↑) '' Knew : Set X) := by
          refine ⟨fun _ ⟨x, _, h⟩ ↦ h ▸ x.2, ?_, ?_⟩
          · have hEq : (V : Set X) \ ((↑) '' Knew : Set X) =
                ((↑) '' ((Set.univ : Set V) \ Knew) : Set X) := by
              ext x
              simp only [Set.mem_sdiff, Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
              constructor
              · rintro ⟨hxV, hxNot⟩; exact ⟨x, hxV, fun h ↦ hxNot ⟨x, hxV, h, rfl⟩, rfl⟩
              · rintro ⟨y, hyV, hyNot, rfl⟩
                exact ⟨hyV, fun ⟨z, hzV, hz, hzy⟩ ↦
                  hyNot ((Subtype.ext hzy : (⟨z, hzV⟩ : V) = ⟨y, hyV⟩) ▸ hz)⟩
            rw [hEq]
            exact V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hKnew.2.1
          · have hEq : (V : Set X) \ ((↑) '' Knew : Set X) =
                ((↑) '' ((Set.univ : Set V) \ Knew) : Set X) := by
              ext x
              simp only [Set.mem_sdiff, Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
              constructor
              · rintro ⟨hxV, hxNot⟩; exact ⟨x, hxV, fun h ↦ hxNot ⟨x, hxV, h, rfl⟩, rfl⟩
              · rintro ⟨y, hyV, hyNot, rfl⟩
                exact ⟨hyV, fun ⟨z, hzV, hz, hzy⟩ ↦
                  hyNot ((Subtype.ext hzy : (⟨z, hzV⟩ : V) = ⟨y, hyV⟩) ▸ hz)⟩
            rw [hEq]
            exact hKnew.2.2.image continuous_subtype_val
        have hKjInX : IsCocompactClosedIn (V : Set X) ((↑) '' Kj : Set X) := by
          refine ⟨fun _ ⟨x, _, h⟩ ↦ h ▸ x.2, ?_, ?_⟩
          · have hEq : (V : Set X) \ ((↑) '' Kj : Set X) =
                ((↑) '' ((Set.univ : Set V) \ Kj) : Set X) := by
              ext x
              simp only [Set.mem_sdiff, Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
              constructor
              · rintro ⟨hxV, hxNot⟩; exact ⟨x, hxV, fun h ↦ hxNot ⟨x, hxV, h, rfl⟩, rfl⟩
              · rintro ⟨y, hyV, hyNot, rfl⟩
                exact ⟨hyV, fun ⟨z, hzV, hz, hzy⟩ ↦
                  hyNot ((Subtype.ext hzy : (⟨z, hzV⟩ : V) = ⟨y, hyV⟩) ▸ hz)⟩
            rw [hEq]
            exact V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hKj.2.1
          · have hEq : (V : Set X) \ ((↑) '' Kj : Set X) =
                ((↑) '' ((Set.univ : Set V) \ Kj) : Set X) := by
              ext x
              simp only [Set.mem_sdiff, Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
              constructor
              · rintro ⟨hxV, hxNot⟩; exact ⟨x, hxV, fun h ↦ hxNot ⟨x, hxV, h, rfl⟩, rfl⟩
              · rintro ⟨y, hyV, hyNot, rfl⟩
                exact ⟨hyV, fun ⟨z, hzV, hz, hzy⟩ ↦
                  hyNot ((Subtype.ext hzy : (⟨z, hzV⟩ : V) = ⟨y, hyV⟩) ▸ hz)⟩
            rw [hEq]
            exact hKj.2.2.image continuous_subtype_val
        have hUnionDim : IsCocompactClosed (closure ((↑) '' Kj : Set X) ∪ (closure KintX \ KintX)) ∧
            HasHeytingDimLTInt
              (closure ((↑) '' Kj : Set X) ∪ (closure KintX \ KintX) : Set X) (-k) := by
          let Fam : Bool → Set X := fun b ↦
            match b with
            | false => closure ((↑) '' Kj : Set X)
            | true => closure KintX \ KintX
          have hFamC : ∀ b, IsCocompactClosed (Fam b) := fun b ↦
            match b with
            | false => hKjInX.isCocompactClosed_closure V.isOpen V.isCompact
            | true => hBdryCocomp
          have hFamD : ∀ b, HasHeytingDimLTInt (Fam b) (-k) := fun b ↦
            match b with
            | false => hDimKj
            | true => hDimBdry
          have hEq : (⋃ b, Fam b) = closure ((↑) '' Kj : Set X) ∪ (closure KintX \ KintX) := by
            ext x; simp [Fam]
          have hRes := HasHeytingDimLTInt.of_finite_iUnion_cocompactClosed hFamC hFamD
          rwa [hEq] at hRes
        have hKnewClSub : closure ((↑) '' Knew : Set X) ⊆
            closure ((↑) '' Kj : Set X) ∪ (closure KintX \ KintX) := by
          refine closure_minimal ?_ hUnionDim.1.isClosed
          rintro _ ⟨x, hxKj | hxKadd, rfl⟩
          · exact Or.inl (subset_closure ⟨x, hxKj, rfl⟩)
          · exact Or.inr hxKadd.1
        have hDimKnew : HasHeytingDimLTInt (closure ((↑) '' Knew : Set X) : Set X) (-k) :=
          hUnionDim.2.of_cocompactClosed_subset
            (hKnewInX.isCocompactClosed_closure V.isOpen V.isCompact) hUnionDim.1 hKnewClSub
        let Usucc : Opens V :=
          ⟨((U : Set V) ∪ ⋃ (l : Fin r) (_ : l.1 < j + 1), (W l : Set V)) \ Knew,
            (U.isOpen.union (isOpen_iUnion fun l ↦ isOpen_iUnion fun _ ↦ (W l).isOpen)).inter
              (by simpa only [← Set.compl_eq_univ_sdiff] using hKnew.2.1)⟩
        have hUsuccComp : IsCompact (Usucc : Set V) := by
          have hUnionComp : IsCompact ((U : Set V) ∪ ⋃ (l : Fin r) (_ : l.1 < j + 1), (W l : Set V)) :=
            hUc.union (isCompact_iUnion fun l ↦ isCompact_iUnion fun _ ↦ hWc l)
          have hUnionOpen : IsOpen ((U : Set V) ∪ ⋃ (l : Fin r) (_ : l.1 < j + 1), (W l : Set V)) :=
            U.isOpen.union (isOpen_iUnion fun l ↦ isOpen_iUnion fun _ ↦ (W l).isOpen)
          exact IsHeytingSpace.isCompact_inter_of_isOpen hUnionOpen hUnionComp
            (by simpa only [← Set.compl_eq_univ_sdiff] using hKnew.2.1)
            (by simpa only [← Set.compl_eq_univ_sdiff] using hKnew.2.2)
        have hUsuccLe : Usucc ≤ Uj ⊔ Wj' := by
          intro x ⟨hxCov, hxNotKnew⟩
          have hxNotKj : x ∉ Kj := fun h ↦ hxNotKnew (Or.inl h)
          have hxNotKadd : x ∉ Kadd := fun h ↦ hxNotKnew (Or.inr h)
          rcases hxCov with hxU | hxW
          · exact Or.inl ⟨Or.inl hxU, hxNotKj⟩
          · obtain ⟨l, hlj, hxl⟩ := Set.mem_iUnion₂.mp hxW
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlj with hlt | heq
            · exact Or.inl ⟨Or.inr (Set.mem_iUnion₂.mpr ⟨l, hlt, hxl⟩), hxNotKj⟩
            · have hlEq : l = jFin := Fin.ext heq
              rw [hlEq] at hxl
              by_cases hxUj : x ∈ (Uj : Set V)
              · exact Or.inl hxUj
              · refine Or.inr ⟨hxl, fun hxCl ↦ hxNotKadd ⟨⟨hxCl, ?_⟩, hxUj⟩⟩
                rintro ⟨y, _, hyx⟩
                have hyI : y.1 ∈ (IX : Set X) := y.2
                obtain ⟨z, hzIW, hzy⟩ := hyI
                have hzx : z = x := Subtype.ext (hzy.trans hyx)
                exact hxUj (hzx ▸ hzIW.1)
        refine ⟨Knew, hKnew, hKnewSub, hDimKnew, hUsuccComp,
          ηGlued ≫ F.map (homOfLE hUsuccLe).op, ?_⟩
        have hComp : (ηGlued ≫ F.map (homOfLE hUsuccLe).op) ≫
            F.map (homOfLE (show U ≤ Usucc from
              fun x hxU ↦ ⟨Or.inl hxU, fun hxK ↦ hKnewSub hxK hxU⟩)).op =
            (ηGlued ≫ F.map (homOfLE le_sup_left : Uj ⟶ Uj ⊔ Wj').op) ≫
              F.map (homOfLE (show U ≤ Uj from
                fun x hxU ↦ ⟨Or.inl hxU, fun hxK ↦ hKjSub hxK hxU⟩)).op := by
          rw [Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp]
          rfl
        rw [hComp]
        have hMapEq := congrArg (SSet.mapπ₀ (F.map (homOfLE (show U ≤ Uj from
          fun x hxU ↦ ⟨Or.inl hxU, fun hxK ↦ hKjSub hxK hxU⟩)).op)) hηGlued
        simpa only [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, hηj] using hMapEq
    -- Combine `j = r` with `K₀ \ U`!
    obtain ⟨Kr, hKr, hKrSub, hDimKr, _, ηr, hηr⟩ := hAdd r le_rfl
    let K₀' : Set V := K₀ \ (U : Set V)
    have hK₀' : IsCocompactClosedIn (Set.univ : Set V) K₀' := by
      have hDiff : (Set.univ : Set V) \ K₀' = ((Set.univ : Set V) \ K₀) ∪ (U : Set V) := by
        ext x; simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union, K₀']; tauto
      refine ⟨Set.subset_univ _, ?_, ?_⟩
      · rw [hDiff]; exact hK₀.2.1.union U.isOpen
      · rw [hDiff]; exact hK₀.2.2.union hUc
    let Kfin : Set V := K₀' ∪ Kr
    have hKfin : IsCocompactClosedIn (Set.univ : Set V) Kfin := hK₀'.union hKr
    have hKfinSub : Kfin ⊆ (U : Set V)ᶜ := by
      rintro x (hxK₀' | hxKr) hxU
      · exact hxK₀'.2 hxU
      · exact hKrSub hxKr hxU
    have hKfinInX : IsCocompactClosedIn (V : Set X) ((↑) '' Kfin : Set X) := by
      refine ⟨fun _ ⟨x, _, h⟩ ↦ h ▸ x.2, ?_, ?_⟩
      · have hEq : (V : Set X) \ ((↑) '' Kfin : Set X) =
            ((↑) '' ((Set.univ : Set V) \ Kfin) : Set X) := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
          constructor
          · rintro ⟨hxV, hxNot⟩; exact ⟨x, hxV, fun h ↦ hxNot ⟨x, hxV, h, rfl⟩, rfl⟩
          · rintro ⟨y, hyV, hyNot, rfl⟩
            exact ⟨hyV, fun ⟨z, hzV, hz, hzy⟩ ↦
              hyNot ((Subtype.ext hzy : (⟨z, hzV⟩ : V) = ⟨y, hyV⟩) ▸ hz)⟩
        rw [hEq]
        exact V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hKfin.2.1
      · have hEq : (V : Set X) \ ((↑) '' Kfin : Set X) =
            ((↑) '' ((Set.univ : Set V) \ Kfin) : Set X) := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
          constructor
          · rintro ⟨hxV, hxNot⟩; exact ⟨x, hxV, fun h ↦ hxNot ⟨x, hxV, h, rfl⟩, rfl⟩
          · rintro ⟨y, hyV, hyNot, rfl⟩
            exact ⟨hyV, fun ⟨z, hzV, hz, hzy⟩ ↦
              hyNot ((Subtype.ext hzy : (⟨z, hzV⟩ : V) = ⟨y, hyV⟩) ▸ hz)⟩
        rw [hEq]
        exact hKfin.2.2.image continuous_subtype_val
    have hKrInX : IsCocompactClosedIn (V : Set X) ((↑) '' Kr : Set X) := by
      refine ⟨fun _ ⟨x, _, h⟩ ↦ h ▸ x.2, ?_, ?_⟩
      · have hEq : (V : Set X) \ ((↑) '' Kr : Set X) =
            ((↑) '' ((Set.univ : Set V) \ Kr) : Set X) := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
          constructor
          · rintro ⟨hxV, hxNot⟩; exact ⟨x, hxV, fun h ↦ hxNot ⟨x, hxV, h, rfl⟩, rfl⟩
          · rintro ⟨y, hyV, hyNot, rfl⟩
            exact ⟨hyV, fun ⟨z, hzV, hz, hzy⟩ ↦
              hyNot ((Subtype.ext hzy : (⟨z, hzV⟩ : V) = ⟨y, hyV⟩) ▸ hz)⟩
        rw [hEq]
        exact V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hKr.2.1
      · have hEq : (V : Set X) \ ((↑) '' Kr : Set X) =
            ((↑) '' ((Set.univ : Set V) \ Kr) : Set X) := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
          constructor
          · rintro ⟨hxV, hxNot⟩; exact ⟨x, hxV, fun h ↦ hxNot ⟨x, hxV, h, rfl⟩, rfl⟩
          · rintro ⟨y, hyV, hyNot, rfl⟩
            exact ⟨hyV, fun ⟨z, hzV, hz, hzy⟩ ↦
              hyNot ((Subtype.ext hzy : (⟨z, hzV⟩ : V) = ⟨y, hyV⟩) ▸ hz)⟩
        rw [hEq]
        exact hKr.2.2.image continuous_subtype_val
    have hDimK₀' : HasHeytingDimLTInt (closure ((↑) '' K₀ : Set X) : Set X) (-k) := by
      simpa only [Nat.cast_zero, zero_sub] using hDimK₀
    have hUnionFin : IsCocompactClosed (closure ((↑) '' K₀ : Set X) ∪ closure ((↑) '' Kr : Set X)) ∧
        HasHeytingDimLTInt
          (closure ((↑) '' K₀ : Set X) ∪ closure ((↑) '' Kr : Set X) : Set X) (-k) := by
      let Fam : Bool → Set X := fun b ↦
        match b with
        | false => closure ((↑) '' K₀ : Set X)
        | true => closure ((↑) '' Kr : Set X)
      have hFamC : ∀ b, IsCocompactClosed (Fam b) := fun b ↦
        match b with
        | false => hK₀ClCocomp
        | true => hKrInX.isCocompactClosed_closure V.isOpen V.isCompact
      have hFamD : ∀ b, HasHeytingDimLTInt (Fam b) (-k) := fun b ↦
        match b with
        | false => hDimK₀'
        | true => hDimKr
      have hEq : (⋃ b, Fam b) = closure ((↑) '' K₀ : Set X) ∪ closure ((↑) '' Kr : Set X) := by
        ext x; simp [Fam]
      have hRes := HasHeytingDimLTInt.of_finite_iUnion_cocompactClosed hFamC hFamD
      rwa [hEq] at hRes
    have hKfinClSub : closure ((↑) '' Kfin : Set X) ⊆
        closure ((↑) '' K₀ : Set X) ∪ closure ((↑) '' Kr : Set X) := by
      refine closure_minimal ?_ hUnionFin.1.isClosed
      rintro _ ⟨x, hxK₀' | hxKr, rfl⟩
      · exact Or.inl (subset_closure ⟨x, hxK₀'.1, rfl⟩)
      · exact Or.inr (subset_closure ⟨x, hxKr, rfl⟩)
    have hDimKfin : HasHeytingDimLTInt (closure ((↑) '' Kfin : Set X) : Set X) (-k) :=
      hUnionFin.2.of_cocompactClosed_subset
        (hKfinInX.isCocompactClosed_closure V.isOpen V.isCompact) hUnionFin.1 hKfinClSub
    let Ur : Opens V :=
      ⟨((U : Set V) ∪ ⋃ (l : Fin r) (_ : l.1 < r), (W l : Set V)) \ Kr,
        (U.isOpen.union (isOpen_iUnion fun l ↦ isOpen_iUnion fun _ ↦ (W l).isOpen)).inter
          (by simpa only [← Set.compl_eq_univ_sdiff] using hKr.2.1)⟩
    have hOpenEq : (⟨Kfinᶜ, by simpa only [← Set.compl_eq_univ_sdiff] using hKfin.2.1⟩ : Opens V) = Ur := by
      ext x
      change x ∉ K₀' ∪ Kr ↔ x ∈ ((U : Set V) ∪ ⋃ (l : Fin r) (_ : l.1 < r), (W l : Set V)) \ Kr
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_iUnion, K₀']
      have hxW : (∃ i : Fin r, ∃ (_ : i.1 < r), x ∈ (W i : Set V)) ↔
          x ∈ (Set.univ : Set V) \ K₀ := by
        have h1 : (∃ i : Fin r, ∃ (_ : i.1 < r), x ∈ (W i : Set V)) ↔
            x ∈ ⋃ l : Fin r, (W l : Set V) := by
          simp only [Set.mem_iUnion]
          exact ⟨fun ⟨l, _, h⟩ ↦ ⟨l, h⟩, fun ⟨l, h⟩ ↦ ⟨l, l.2, h⟩⟩
        rw [h1, hWCov]
        rfl
      rw [hxW]
      simp only [Set.mem_sdiff, Set.mem_univ, true_and]
      tauto
    refine ⟨Kfin, hKfin, hKfinSub, hDimKfin,
      ηr ≫ F.map (eqToIso hOpenEq).hom.op, ?_⟩
    rw [Category.assoc, ← F.map_comp]
    exact hηr

/-- Helper: applying `relFiberVertexEquiv` after a restriction map in `fiberSheaf` agrees with
postcomposing by the underlying restriction map of `F`. -/
private theorem relFiberVertexEquiv_fiberSheaf_map {X : Type u} [TopologicalSpace X]
    {V : CompactOpens X} {F : (Opens V)ᵒᵖ ⥤ SSet.{v}} {m : ℕ}
    (ζ : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op ⊤)) {U₁ U₂ : Opens V} (h : U₁ ≤ U₂)
    (v : (Δ[0] : SSet.{v}) ⟶ (fiberSheaf F ζ).obj (op U₂)) :
    (relFiberVertexEquiv (boundary m).ι _ (v ≫ (fiberSheaf F ζ).map (homOfLE h).op)).1 =
      (relFiberVertexEquiv (boundary m).ι _ v).1 ≫ F.map (homOfLE h).op := by
  apply (functionSpaceVertexEquiv Δ[m] (F.obj (op U₁))).injective
  apply SSet.yonedaEquiv.symm.injective
  change functionSpaceDiagramPoint _ = functionSpaceDiagramPoint _
  have h1 : functionSpaceDiagramPoint (relFiberVertexEquiv (boundary m).ι _
      (v ≫ (fiberSheaf F ζ).map (homOfLE h).op)).1 =
      (v ≫ (fiberSheaf F ζ).map (homOfLE h).op) ≫ pullback.fst _ _ := by
    simp only [relFiberVertexEquiv, functionSpaceDiagramPoint, Equiv.coe_fn_mk,
      Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rfl
  have h2 : (v ≫ (fiberSheaf F ζ).map (homOfLE h).op) ≫ pullback.fst _ _ =
      (v ≫ pullback.fst _ _) ≫ (ihom Δ[m]).map (F.map (homOfLE h).op) := by
    dsimp only [fiberSheaf]
    have hEq : (ζ ≫ F.map (homOfLE le_top : U₂ ⟶ ⊤).op) ≫ F.map (homOfLE h).op =
        ζ ≫ F.map (homOfLE le_top : U₁ ⟶ ⊤).op := by
      rw [Category.assoc, ← F.map_comp]
      exact congrArg (ζ ≫ F.map ·) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    calc (v ≫ relFiberMap (boundary m).ι _ (F.map (homOfLE h).op) ≫
            eqToHom (congrArg (relFiber (boundary m).ι) hEq)) ≫ pullback.fst _ _
        = v ≫ (relFiberMap (boundary m).ι _ (F.map (homOfLE h).op) ≫
            (eqToHom (congrArg (relFiber (boundary m).ι) hEq) ≫ pullback.fst _ _)) :=
              (Category.assoc _ _ _).trans (congrArg (v ≫ ·) (Category.assoc _ _ _))
      _ = v ≫ (relFiberMap (boundary m).ι _ (F.map (homOfLE h).op) ≫
            pullback.fst _ _) :=
              congrArg (fun u ↦ v ≫ relFiberMap (boundary m).ι _ (F.map (homOfLE h).op) ≫ u)
                (eqToHom_relFiber_fst (boundary m).ι hEq)
      _ = v ≫ (pullback.fst _ _ ≫ (ihom Δ[m]).map (F.map (homOfLE h).op)) :=
              congrArg (v ≫ ·) (relFiberMap_fst (boundary m).ι _ _)
      _ = (v ≫ pullback.fst _ _) ≫ (ihom Δ[m]).map (F.map (homOfLE h).op) :=
              (Category.assoc _ _ _).symm
  have h3 : (v ≫ pullback.fst _ _) =
      functionSpaceDiagramPoint (relFiberVertexEquiv (boundary m).ι _ v).1 := by
    simp only [relFiberVertexEquiv, functionSpaceDiagramPoint, Equiv.coe_fn_mk,
      Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rfl
  have h4 : functionSpaceDiagramPoint (relFiberVertexEquiv (boundary m).ι _ v).1 ≫
        (ihom Δ[m]).map (F.map (homOfLE h).op) =
      functionSpaceDiagramPoint ((relFiberVertexEquiv (boundary m).ι _ v).1 ≫
        F.map (homOfLE h).op) := by
    apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply]
    exact functionSpaceVertexEquiv_post _ _
  exact h1.trans (h2.trans ((congrArg (· ≫ _) h3).trans h4))

/-- Helper for the high-degree case `(n : ℤ) + 1 ≤ (m : ℤ) - k` of HTT Theorem `7.2.4.14`. -/
private theorem isStronglyConnectiveIn_to_vanishingRel_high {X : Type u} [TopologicalSpace X]
    [IsHeytingSpace X] {n : ℕ} (hDimX : HasHeytingDimLE X (n : Ordinal.{u}))
    (W : CompactOpens X) {F : (Opens W)ᵒᵖ ⥤ SSet.{v}} (k : ℤ)
    {U V : Opens W} (hUc : IsCompact (U : Set W)) (hVc : IsCompact (V : Set W)) (hUV : U ≤ V)
    {m : ℕ} (hBig : (n : ℤ) + 1 ≤ (m : ℤ) - k)
    (ζ : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op V)) (η : (Δ[m] : SSet.{v}) ⟶ F.obj (op U))
    (hη : (boundary m).ι ≫ η = ζ ≫ F.map (homOfLE hUV).op) :
    ∃ (K : Set W) (hK : IsCocompactClosedIn (V : Set W) K)
      (hKSub : K ⊆ (V : Set W) \ (U : Set W)),
      HasHeytingDimLTInt (closure ((↑) '' K : Set X) : Set X) ((m : ℤ) - k) ∧
      ∃ (η' : (Δ[m] : SSet.{v}) ⟶ F.obj (op ⟨(V : Set W) \ K, hK.2.1⟩)),
        (boundary m).ι ≫ η' =
          ζ ≫ F.map (homOfLE (show (⟨(V : Set W) \ K, hK.2.1⟩ : Opens W) ≤ V from
            Set.sdiff_subset)).op ∧
        ∃ (H : SSet.Homotopy
            (η' ≫ F.map (homOfLE (show U ≤ ⟨(V : Set W) \ K, hK.2.1⟩ from
              fun _ hxU ↦ ⟨hUV hxU, fun hxK ↦ (hKSub hxK).2 hxU⟩)).op)
            η),
          ((boundary m).ι ▷ (Δ[1] : SSet.{v})) ≫ H.h =
            CartesianMonoidalCategory.fst (∂Δ[m] : SSet.{v}) Δ[1] ≫
              (ζ ≫ F.map (homOfLE hUV).op) := by
  let K : Set W := (V : Set W) \ (U : Set W)
  have hK : IsCocompactClosedIn (V : Set W) K := by
    have hDiff : (V : Set W) \ K = (U : Set W) := by
      ext x; simp only [Set.mem_sdiff, K]
      exact ⟨fun ⟨hxV, h⟩ ↦ by by_contra hxU; exact h ⟨hxV, hxU⟩,
        fun hxU ↦ ⟨hUV hxU, fun h ↦ h.2 hxU⟩⟩
    refine ⟨Set.sdiff_subset, ?_, ?_⟩
    · rw [hDiff]; exact U.isOpen
    · rw [hDiff]; exact hUc
  have hVOpenX : IsOpen ((↑) '' (V : Set W) : Set X) :=
    W.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ V.isOpen
  have hVCompX : IsCompact ((↑) '' (V : Set W) : Set X) := hVc.image continuous_subtype_val
  have hKInX : IsCocompactClosedIn ((↑) '' (V : Set W) : Set X) ((↑) '' K : Set X) := by
    refine ⟨Set.image_mono hK.1, ?_, ?_⟩
    · rw [← Set.image_sdiff Subtype.val_injective]
      exact W.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hK.2.1
    · rw [← Set.image_sdiff Subtype.val_injective]
      exact hK.2.2.image continuous_subtype_val
  have hDimK : HasHeytingDimLTInt (closure ((↑) '' K : Set X) : Set X) ((m : ℤ) - k) :=
    ((hasHeytingDimLTInt_nat_succ n).2
      (hDimX.of_cocompactClosed (hKInX.isCocompactClosed_closure hVOpenX hVCompX))).mono hBig
  have hEqOpen : (⟨(V : Set W) \ K, hK.2.1⟩ : Opens W) = U := by
    ext x; simp only [Opens.coe_mk, Set.mem_sdiff, K]
    exact ⟨fun ⟨hxV, h⟩ ↦ by by_contra hxU; exact h ⟨hxV, hxU⟩,
      fun hxU ↦ ⟨hUV hxU, fun h ↦ h.2 hxU⟩⟩
  let η' : (Δ[m] : SSet.{v}) ⟶ F.obj (op ⟨(V : Set W) \ K, hK.2.1⟩) :=
    η ≫ F.map (eqToIso hEqOpen).hom.op
  have hη' : (boundary m).ι ≫ η' =
      ζ ≫ F.map (homOfLE (show (⟨(V : Set W) \ K, hK.2.1⟩ : Opens W) ≤ V from
        Set.sdiff_subset)).op := by
    dsimp only [η']
    rw [← Category.assoc, hη, Category.assoc, ← F.map_comp]
    exact congrArg (ζ ≫ F.map ·) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  have hRestEq : η' ≫ F.map (homOfLE (show U ≤ ⟨(V : Set W) \ K, hK.2.1⟩ from
      fun _ hxU ↦ ⟨hUV hxU, fun hxK ↦ hxK.2 hxU⟩)).op = η := by
    dsimp only [η']
    rw [Category.assoc, ← F.map_comp]
    have hId : (eqToIso hEqOpen).hom.op ≫
        (homOfLE (show U ≤ ⟨(V : Set W) \ K, hK.2.1⟩ from
          fun _ hxU ↦ ⟨hUV hxU, fun hxK ↦ hxK.2 hxU⟩)).op = 𝟙 (op U) :=
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    rw [hId, F.map_id, Category.comp_id]
  refine ⟨K, hK, Set.Subset.rfl, hDimK, η', hη', ?_⟩
  rw [hRestEq]
  refine ⟨SSet.RelativeMorphism.Homotopy.refl _, ?_⟩
  change ((boundary m).ι ▷ (Δ[1] : SSet.{v})) ≫ (CartesianMonoidalCategory.fst Δ[m] Δ[1] ≫ η) = _
  rw [← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, hη]

/-- Helper: construct a vertex `v : Δ[0] ⟶ (fiberSheaf F_V ζV)(U)` from a boundary extension `ηV`
without exposing `relFiberVertexEquiv.symm` as a transparent `let`-binding in downstream proofs. -/
private theorem exists_fiberSheaf_vertex {X : Type u} [TopologicalSpace X]
    {VX : CompactOpens X} {F_V : (Opens VX)ᵒᵖ ⥤ SSet.{v}} {m : ℕ}
    (ζV : (∂Δ[m] : SSet.{v}) ⟶ F_V.obj (op ⊤)) {U : Opens VX}
    (ηV : (Δ[m] : SSet.{v}) ⟶ F_V.obj (op U))
    (hηV : (boundary m).ι ≫ ηV = ζV ≫ F_V.map (homOfLE le_top : U ⟶ ⊤).op) :
    ∃ v : (Δ[0] : SSet.{v}) ⟶ (fiberSheaf F_V ζV).obj (op U),
      (relFiberVertexEquiv (boundary m).ι (ζV ≫ F_V.map (homOfLE le_top : U ⟶ ⊤).op) v).1 = ηV := by
  let e := relFiberVertexEquiv (boundary m).ι (ζV ≫ F_V.map (homOfLE le_top : U ⟶ ⊤).op)
  exact ⟨e.symm ⟨ηV, hηV⟩, congrArg Subtype.val (e.apply_symm_apply ⟨ηV, hηV⟩)⟩

/-- Helper: a `π₀`-equality in `fiberSheaf F_V ζV` over `U₁ ≤ U₂` yields a simplicial homotopy
relative to `∂Δ[m]` between the restricted extension `η'V|_{U₁}` and `ηV`. -/
private theorem exists_relHomotopy_of_fiberSheaf_piZero_eq {X : Type u} [TopologicalSpace X]
    {VX : CompactOpens X} {F_V : (Opens VX)ᵒᵖ ⥤ SSet.{v}} {m : ℕ}
    (ζV : (∂Δ[m] : SSet.{v}) ⟶ F_V.obj (op ⊤))
    {U₁ U₂ : Opens VX} (h : U₁ ≤ U₂)
    (hKan : ((fiberSheaf F_V ζV).obj (op U₁)).KanComplex)
    (v' : (Δ[0] : SSet.{v}) ⟶ (fiberSheaf F_V ζV).obj (op U₂))
    (v₁ : (Δ[0] : SSet.{v}) ⟶ (fiberSheaf F_V ζV).obj (op U₁))
    (hv' : SSet.π₀.mk (SSet.yonedaEquiv (v' ≫ (fiberSheaf F_V ζV).map (homOfLE h).op)) =
      SSet.π₀.mk (SSet.yonedaEquiv v₁)) :
    ∃ H : SSet.Homotopy
        ((relFiberVertexEquiv (boundary m).ι (ζV ≫ F_V.map (homOfLE le_top : U₂ ⟶ ⊤).op) v').1 ≫
          F_V.map (homOfLE h).op)
        (relFiberVertexEquiv (boundary m).ι (ζV ≫ F_V.map (homOfLE le_top : U₁ ⟶ ⊤).op) v₁).1,
      ((boundary m).ι ▷ (Δ[1] : SSet.{v})) ≫ H.h =
        CartesianMonoidalCategory.fst (∂Δ[m] : SSet.{v}) Δ[1] ≫
          (ζV ≫ F_V.map (homOfLE le_top : U₁ ⟶ ⊤).op) := by
  have : ((fiberSheaf F_V ζV).obj (op U₁)).KanComplex := hKan
  obtain ⟨eEdge⟩ := (piZero_mk_eq_iff_nonempty_edge _ _).1 hv'
  dsimp only [fiberSheaf] at eEdge
  obtain ⟨H0, hH0⟩ := exists_relHomotopy_of_relFiber_edge (boundary m).ι _ eEdge
  have hStart := relFiberVertexEquiv_fiberSheaf_map ζV h v'
  exact ⟨mkHomotopy H0.h (H0.h₀.trans hStart) H0.h₁, hH0⟩

/-- Helper: relative vanishing on `⊤ : Opens VX` for an abstract Heyting Kan sheaf `F_V` on `VX`,
decoupling `fiberSheaf` / `relFiber` from `restrictSheaf` transport. -/
private theorem vanishing_rel_on_self {X : Type u} [TopologicalSpace X] [IsHeytingSpace X]
    {n : ℕ} (hDimX : HasHeytingDimLE X (n : Ordinal.{u}))
    (VX : CompactOpens X) {F_V : (Opens VX)ᵒᵖ ⥤ SSet.{v}}
    (hF_V : IsHeytingKanSheaf F_V) {k : ℤ} (hF_V_strong : IsStronglyConnectiveIn VX F_V k)
    {m : ℕ} (hLow : ¬ ((n : ℤ) + 1 ≤ (m : ℤ) - k))
    (UV : Opens VX) (hUVc : IsCompact (UV : Set VX))
    (ζV : (∂Δ[m] : SSet.{v}) ⟶ F_V.obj (op ⊤))
    (ηV : (Δ[m] : SSet.{v}) ⟶ F_V.obj (op UV))
    (hηV : (boundary m).ι ≫ ηV = ζV ≫ F_V.map (homOfLE le_top : UV ⟶ ⊤).op) :
    ∃ (KV : Set VX) (hKV : IsCocompactClosedIn (Set.univ : Set VX) KV)
      (hKVSub : KV ⊆ (UV : Set VX)ᶜ),
      HasHeytingDimLTInt (closure ((↑) '' KV : Set X) : Set X) (-(k - (m : ℤ))) ∧
      ∃ (η'V : (Δ[m] : SSet.{v}) ⟶ F_V.obj (op ⟨KVᶜ, by
          simpa only [← Set.compl_eq_univ_sdiff] using hKV.2.1⟩)),
        (boundary m).ι ≫ η'V =
          ζV ≫ F_V.map (homOfLE le_top :
            ⟨KVᶜ, by simpa only [← Set.compl_eq_univ_sdiff] using hKV.2.1⟩ ⟶ ⊤).op ∧
        ∃ H0 : SSet.Homotopy
            (η'V ≫ F_V.map (homOfLE (show UV ≤ ⟨KVᶜ, by
                simpa only [← Set.compl_eq_univ_sdiff] using hKV.2.1⟩ from
              fun _ hxU hxK ↦ hKVSub hxK hxU)).op) ηV,
          ((boundary m).ι ▷ (Δ[1] : SSet.{v})) ≫ H0.h =
            CartesianMonoidalCategory.fst (∂Δ[m] : SSet.{v}) Δ[1] ≫
              (ζV ≫ F_V.map (homOfLE le_top : UV ⟶ ⊤).op) := by
  let F' : (Opens VX)ᵒᵖ ⥤ SSet.{v} := fiberSheaf F_V ζV
  have hF'_sheaf : IsHeytingKanSheaf F' := fiberSheaf_isHeytingKanSheaf hF_V ζV
  have hF'_strong : IsStronglyConnectiveIn VX F' (k - m) := hF_V_strong.fiberSheaf_sub ζV
  obtain ⟨vη, hEnd⟩ := exists_fiberSheaf_vertex ζV ηV hηV
  let d : ℕ := (k - m + (n : ℤ) + 1).toNat
  have hd : k - m = (d : ℤ) - (n : ℤ) - 1 := by omega
  obtain ⟨KV, hKV, hKVSub, hDimKV, v', hv'⟩ :=
    vanishing_zero_aux hDimX d (k - m) hd VX F' hF'_sheaf hF'_strong UV hUVc vη
  have hKVOpen : IsOpen (KVᶜ : Set VX) := by simpa only [← Set.compl_eq_univ_sdiff] using hKV.2.1
  let UKV : Opens VX := ⟨KVᶜ, hKVOpen⟩
  have hUV_KV : UV ≤ UKV := fun _ hxU hxK ↦ hKVSub hxK hxU
  obtain ⟨H0, hH0⟩ := exists_relHomotopy_of_fiberSheaf_piZero_eq ζV hUV_KV
    (hF'_sheaf.kan UV) v' vη hv'
  refine ⟨KV, hKV, hKVSub, hDimKV,
    (relFiberVertexEquiv (boundary m).ι (ζV ≫ F_V.map (homOfLE le_top : UKV ⟶ ⊤).op) v').1,
    (relFiberVertexEquiv (boundary m).ι (ζV ≫ F_V.map (homOfLE le_top : UKV ⟶ ⊤).op) v').2,
    mkHomotopy H0.h H0.h₀ (H0.h₁.trans hEnd), hH0⟩

/-- Helper for implication `(3) → (1)` of HTT Theorem `7.2.4.14` on `W : CompactOpens X`. -/
private theorem isStronglyConnectiveIn_to_vanishingRel {X : Type u} [TopologicalSpace X]
    [IsHeytingSpace X] {n : ℕ} (hDimX : HasHeytingDimLE X (n : Ordinal.{u}))
    (W : CompactOpens X) {F : (Opens W)ᵒᵖ ⥤ SSet.{v}} (hF : IsHeytingKanSheaf F) (k : ℤ)
    (hStrong : IsStronglyConnectiveIn W F k) :
    SatisfiesVanishingRel W F k := by
  intro U V hUc hVc hUV m ζ η hη
  by_cases hBig : (n : ℤ) + 1 ≤ (m : ℤ) - k
  · exact isStronglyConnectiveIn_to_vanishingRel_high hDimX W k hUc hVc hUV hBig ζ η hη
  · let VX : CompactOpens X :=
      ⟨((↑) '' (V : Set W) : Set X),
        W.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ V.isOpen,
        hVc.image continuous_subtype_val⟩
    have hVXLeW : (VX : Set X) ⊆ (W : Set X) := fun _ ⟨x, _, h⟩ ↦ h ▸ x.2
    have hVXSubV : ∀ y : VX, Set.inclusion hVXLeW y ∈ (V : Set W) := fun y ↦ by
      obtain ⟨z, hzV, hzy⟩ := y.2
      exact (Subtype.ext hzy : z = Set.inclusion hVXLeW y) ▸ hzV
    have hVSubVX : ∀ x : W, x ∈ (V : Set W) → (x : X) ∈ (VX : Set X) := fun x hxV ↦ ⟨x, hxV, rfl⟩
    let F_V : (Opens VX)ᵒᵖ ⥤ SSet.{v} := restrictSheaf hVXLeW F
    have hF_V_sheaf : IsHeytingKanSheaf F_V := hF.restrict hVXLeW
    have hF_V_strong : IsStronglyConnectiveIn VX F_V k := hStrong.restrict hVXLeW
    have hTopEq : openInclusionMap hVXLeW (⊤ : Opens VX) = V := by
      ext x
      change (x : X) ∈ ((↑) '' (Set.univ : Set VX) : Set X) ↔ x ∈ V
      simp only [Set.mem_image, Set.mem_univ, true_and]
      constructor
      · rintro ⟨⟨y, ⟨z, hzV, rfl⟩⟩, hyx⟩
        exact (Subtype.ext hyx : z = x) ▸ hzV
      · intro hxV
        exact ⟨⟨x.1, ⟨x, hxV, rfl⟩⟩, rfl⟩
    let eTop : F_V.obj (op ⊤) ≅ F.obj (op V) := F.mapIso (eqToIso hTopEq.symm).op
    let ζV : (∂Δ[m] : SSet.{v}) ⟶ F_V.obj (op ⊤) := ζ ≫ eTop.inv
    let UV : Opens VX :=
      ⟨(Set.inclusion hVXLeW) ⁻¹' (U : Set W),
        U.isOpen.preimage (continuous_subtype_val.subtype_mk _)⟩
    have hUVEq : openInclusionMap hVXLeW UV = U := by
      ext x
      change (x : X) ∈ ((↑) '' (UV : Set VX) : Set X) ↔ x ∈ U
      simp only [Set.mem_image]
      constructor
      · rintro ⟨y, hyU, hyx⟩
        exact (Subtype.ext hyx : Set.inclusion hVXLeW y = x) ▸ hyU
      · intro hxU
        exact ⟨⟨x.1, ⟨x, hUV hxU, rfl⟩⟩, hxU, rfl⟩
    have hUVComp : IsCompact (UV : Set VX) := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have hEq : ((↑) '' (UV : Set VX) : Set X) = ((↑) '' (U : Set W) : Set X) := by
        ext x
        simp only [Set.mem_image, UV, Opens.coe_mk, Set.mem_preimage, Set.inclusion,
          Subtype.exists]
        constructor
        · rintro ⟨y, hyVX, hyU, rfl⟩; exact ⟨y, hVXLeW hyVX, hyU, rfl⟩
        · rintro ⟨y, hyW, hyU, rfl⟩; exact ⟨y, ⟨⟨y, hyW⟩, hUV hyU, rfl⟩, hyU, rfl⟩
      show IsCompact ((↑) '' (UV : Set VX) : Set X)
      rw [hEq]
      exact hUc.image continuous_subtype_val
    let eU : F_V.obj (op UV) ≅ F.obj (op U) := F.mapIso (eqToIso hUVEq.symm).op
    let ηV : (Δ[m] : SSet.{v}) ⟶ F_V.obj (op UV) := η ≫ eU.inv
    have hηV : (boundary m).ι ≫ ηV =
        ζV ≫ F_V.map (homOfLE le_top : UV ⟶ ⊤).op := by
      dsimp only [ηV, ζV, eTop, eU, F_V, restrictSheaf]
      rw [← Category.assoc, hη]
      simp only [Category.assoc, Functor.mapIso_inv, Functor.comp_map, ← F.map_comp]
      exact congrArg (ζ ≫ F.map ·) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    obtain ⟨KV, hKV, hKVSub, hDimKV, η'V, hη'V, H0, hH0⟩ :=
      vanishing_rel_on_self hDimX VX hF_V_sheaf hF_V_strong hBig UV hUVComp ζV ηV hηV
    have hKVOpen : IsOpen (KVᶜ : Set VX) := by simpa only [← Set.compl_eq_univ_sdiff] using hKV.2.1
    let UKV : Opens VX := ⟨KVᶜ, hKVOpen⟩
    have hUV_KV : UV ≤ UKV := fun _ hxU hxK ↦ hKVSub hxK hxU
    let K : Set W := (Set.inclusion hVXLeW) '' KV
    have hKImg : ((↑) '' K : Set X) = ((↑) '' KV : Set X) := by
      ext x
      simp only [Set.mem_image, Subtype.exists, K, Set.inclusion]
      constructor
      · rintro ⟨y, _, ⟨z, hzVX, hzKV, hyz⟩, rfl⟩
        exact ⟨z, hzVX, hzKV, congrArg Subtype.val hyz⟩
      · rintro ⟨z, hzVX, hzKV, rfl⟩
        exact ⟨z, hVXLeW hzVX, ⟨z, hzVX, hzKV, rfl⟩, rfl⟩
    have hDiffEq : (V : Set W) \ K = (openInclusionMap hVXLeW UKV : Set W) := by
      ext x
      change (x ∈ V ∧ x ∉ K) ↔ (x : X) ∈ ((↑) '' (KVᶜ : Set VX) : Set X)
      simp only [Set.mem_image, Set.mem_compl_iff, K]
      constructor
      · rintro ⟨hxV, hxNotK⟩
        refine ⟨⟨x.1, hVSubVX x hxV⟩, fun hxKV ↦ hxNotK ⟨⟨x.1, hVSubVX x hxV⟩, hxKV, rfl⟩, rfl⟩
      · rintro ⟨y, hyNotKV, hyx⟩
        have hyEq : Set.inclusion hVXLeW y = x := Subtype.ext hyx
        refine ⟨hyEq ▸ hVXSubV y, ?_⟩
        rintro ⟨w, hwKV, hwx⟩
        have hwEq : w = y := Subtype.ext ((congrArg Subtype.val hwx).trans hyx.symm)
        exact hyNotKV (hwEq ▸ hwKV)
    have hK : IsCocompactClosedIn (V : Set W) K := by
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨y, _, rfl⟩; exact hVXSubV y
      · rw [hDiffEq]; exact (openInclusionMap hVXLeW UKV).isOpen
      · rw [hDiffEq]
        exact isCompact_openInclusionMap hVXLeW (U := UKV)
          (show IsCompact (KVᶜ : Set VX) by simpa only [← Set.compl_eq_univ_sdiff] using hKV.2.2)
    have hKSub : K ⊆ (V : Set W) \ (U : Set W) := by
      rintro _ ⟨y, hyKV, rfl⟩
      exact ⟨hVXSubV y, fun hxU ↦ hKVSub hyKV hxU⟩
    have hDimK : HasHeytingDimLTInt (closure ((↑) '' K : Set X) : Set X) ((m : ℤ) - k) := by
      have hEqInt : -(k - (m : ℤ)) = (m : ℤ) - k := by omega
      rw [hKImg, ← hEqInt]
      exact hDimKV
    let UK : Opens W := ⟨(V : Set W) \ K, hK.2.1⟩
    have hUK_V : UK ≤ V := Set.sdiff_subset
    have hU_UK : U ≤ UK := fun _ hxU ↦ ⟨hUV hxU, fun hxK ↦ (hKSub hxK).2 hxU⟩
    have hOpenEq : openInclusionMap hVXLeW UKV = UK := by
      ext x; exact (Set.ext_iff.mp hDiffEq x).symm
    let eDiff : F_V.obj (op UKV) ≅ F.obj (op UK) := F.mapIso (eqToIso hOpenEq.symm).op
    let η' : (Δ[m] : SSet.{v}) ⟶ F.obj (op UK) := η'V ≫ eDiff.hom
    have hη' : (boundary m).ι ≫ η' = ζ ≫ F.map (homOfLE hUK_V).op := by
      dsimp only [η']
      rw [← Category.assoc, hη'V]
      dsimp only [ζV, eTop, eDiff, F_V, restrictSheaf]
      simp only [Category.assoc, Functor.mapIso_hom, Functor.mapIso_inv, Functor.comp_map,
        ← F.map_comp]
      exact congrArg (ζ ≫ F.map ·) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    have hPost0 : (η'V ≫ F_V.map (homOfLE hUV_KV).op) ≫ eU.hom =
        η' ≫ F.map (homOfLE hU_UK).op := by
      let η'V0 : (Δ[m] : SSet.{v}) ⟶ F.obj (op (openInclusionMap hVXLeW UKV)) := η'V
      change (η'V0 ≫ F.map _) ≫ F.map _ = (η'V0 ≫ F.map _) ≫ F.map _
      rw [Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp]
      exact congrArg (η'V0 ≫ F.map ·) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    have hPost1 : ηV ≫ eU.hom = η :=
      (Category.assoc η eU.inv eU.hom).trans ((congrArg (η ≫ ·) eU.inv_hom_id).trans (Category.comp_id η))
    let Hfin : SSet.Homotopy (η' ≫ F.map (homOfLE hU_UK).op) η :=
      mkHomotopy (H0.h ≫ eU.hom)
        (by rw [← Category.assoc, H0.h₀, hPost0])
        (by rw [← Category.assoc, H0.h₁, hPost1])
    refine ⟨K, hK, hKSub, hDimK, η', hη', Hfin, ?_⟩
    change ((boundary m).ι ▷ (Δ[1] : SSet.{v})) ≫ (H0.h ≫ eU.hom) = _
    rw [← Category.assoc, hH0, Category.assoc]
    congr 1
    dsimp only [ζV, eTop, eU, F_V, restrictSheaf]
    simp only [Category.assoc, Functor.mapIso_hom, Functor.mapIso_inv, Functor.comp_map,
      ← F.map_comp]
    exact congrArg (ζ ≫ F.map ·) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- **HTT Theorem `7.2.4.14` (Heyting-dimension vanishing theorem on a compact open `W ⊆ X`).**
Let `X` be a Heyting space of Heyting dimension `≤ n`, let `W ⊆ X` be a compact open subset, and
let `F : (Opens W)ᵒᵖ ⥤ SSet.{v}` be a Heyting sheaf of Kan complexes on `W`. Then for any integer
`k : ℤ`, the following three conditions are equivalent:
1. `SatisfiesVanishingRel W F k` (relative global extension up to homotopy rel `∂Δ^m`);
2. `SatisfiesVanishingAbs W F k` (absolute global extension `Δ^m ⟶ F(V \ K)`);
3. `IsStronglyConnectiveIn W F k` (strong `k`-connectivity). -/
theorem isStronglyConnectiveIn_tfae {X : Type u} [TopologicalSpace X] [IsHeytingSpace X]
    {n : ℕ} (hDimX : HasHeytingDimLE X (n : Ordinal.{u}))
    (W : CompactOpens X) {F : (Opens W)ᵒᵖ ⥤ SSet.{v}} (hF : IsHeytingKanSheaf F) (k : ℤ) :
    List.TFAE [SatisfiesVanishingRel W F k, SatisfiesVanishingAbs W F k,
      IsStronglyConnectiveIn W F k] := by
  tfae_have 1 → 2 := by
    intro hRel V hVc m ζ
    have : (F.obj (op ⊥)).KanComplex := hF.kan ⊥
    obtain ⟨ηBot, hηBot⟩ := exists_extension_boundary_of_isWeaklyContractible
      hF.empty_contractible m (ζ ≫ F.map (homOfLE bot_le : (⊥ : Opens W) ⟶ V).op)
    obtain ⟨K, hK, _, hDimK, η', hη', _⟩ :=
      hRel ⊥ V isCompact_empty hVc bot_le m ζ ηBot hηBot
    exact ⟨K, hK, hDimK, η', hη'⟩
  tfae_have 2 → 3 := by
    intro hAbs U hUc m ζ
    obtain ⟨K, hK, hDimK, η', hη'⟩ := hAbs U hUc m ζ
    refine ⟨K, hK, hDimK, PUnit.{u + 1}, fun _ ↦ ⟨(U : Set W) \ K, hK.2.1⟩,
      fun _ ↦ Set.sdiff_subset, Set.iUnion_const _, fun _ ↦ ⟨η', hη'⟩⟩
  tfae_have 3 → 1 := isStronglyConnectiveIn_to_vanishingRel hDimX W hF k
  tfae_finish

/-- Global Condition (1) of HTT Theorem `7.2.4.14` for `F : (Opens X)ᵒᵖ ⥤ SSet.{v}`. -/
@[expose]
def SatisfiesGlobalVanishingRel {X : Type u} [TopologicalSpace X]
    (F : (Opens X)ᵒᵖ ⥤ SSet.{v}) (k : ℤ) : Prop :=
  ∀ (U V : Opens X), IsCompact (U : Set X) → IsCompact (V : Set X) → (hUV : U ≤ V) →
    ∀ (m : ℕ) (ζ : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op V)) (η : (Δ[m] : SSet.{v}) ⟶ F.obj (op U)),
      (boundary m).ι ≫ η = ζ ≫ F.map (homOfLE hUV).op →
      ∃ (K : Set X) (hK : IsCocompactClosedIn (V : Set X) K)
        (hKSub : K ⊆ (V : Set X) \ (U : Set X)),
        HasHeytingDimLTInt (closure K : Set X) ((m : ℤ) - k) ∧
        ∃ (η' : (Δ[m] : SSet.{v}) ⟶ F.obj (op ⟨(V : Set X) \ K, hK.2.1⟩)),
          (boundary m).ι ≫ η' =
            ζ ≫ F.map (homOfLE (show (⟨(V : Set X) \ K, hK.2.1⟩ : Opens X) ≤ V from
              Set.sdiff_subset)).op ∧
          ∃ (H : SSet.Homotopy
              (η' ≫ F.map (homOfLE (show U ≤ ⟨(V : Set X) \ K, hK.2.1⟩ from
                fun _ hxU ↦ ⟨hUV hxU, fun hxK ↦ (hKSub hxK).2 hxU⟩)).op)
              η),
            ((boundary m).ι ▷ (Δ[1] : SSet.{v})) ≫ H.h =
              CartesianMonoidalCategory.fst (∂Δ[m] : SSet.{v}) Δ[1] ≫
                (ζ ≫ F.map (homOfLE hUV).op)

/-- Global Condition (2) of HTT Theorem `7.2.4.14` for `F : (Opens X)ᵒᵖ ⥤ SSet.{v}`. -/
@[expose]
def SatisfiesGlobalVanishingAbs {X : Type u} [TopologicalSpace X]
    (F : (Opens X)ᵒᵖ ⥤ SSet.{v}) (k : ℤ) : Prop :=
  ∀ (V : Opens X), IsCompact (V : Set X) →
    ∀ (m : ℕ) (ζ : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op V)),
      ∃ (K : Set X) (hK : IsCocompactClosedIn (V : Set X) K),
        HasHeytingDimLTInt (closure K : Set X) ((m : ℤ) - k) ∧
        ∃ (η' : (Δ[m] : SSet.{v}) ⟶ F.obj (op ⟨(V : Set X) \ K, hK.2.1⟩)),
          (boundary m).ι ≫ η' =
            ζ ≫ F.map (homOfLE (show (⟨(V : Set X) \ K, hK.2.1⟩ : Opens X) ≤ V from
              Set.sdiff_subset)).op

/-- **HTT Theorem `7.2.4.14` (global form on `X`).** -/
theorem isStronglyConnective_tfae {X : Type u} [TopologicalSpace X] [IsHeytingSpace X]
    {n : ℕ} (hDimX : HasHeytingDimLE X (n : Ordinal.{u}))
    {F : (Opens X)ᵒᵖ ⥤ SSet.{v}} (hF : IsHeytingKanSheaf F) (k : ℤ) :
    List.TFAE [SatisfiesGlobalVanishingRel F k, SatisfiesGlobalVanishingAbs F k,
      IsStronglyConnective F k] := by
  let e : ((⊤ : CompactOpens X) : Set X) ≃ₜ X := Homeomorph.Set.univ X
  let FT : (Opens (⊤ : CompactOpens X))ᵒᵖ ⥤ SSet.{v} := transportSheaf e F
  have hFT : IsHeytingKanSheaf FT := hF.transport e
  have hTfae := isStronglyConnectiveIn_tfae hDimX (⊤ : CompactOpens X) hFT k
  tfae_have 1 → 2 := by
    intro hRel V hVc m ζ
    have : (F.obj (op ⊥)).KanComplex := hF.kan ⊥
    obtain ⟨ηBot, hηBot⟩ := exists_extension_boundary_of_isWeaklyContractible
      hF.empty_contractible m (ζ ≫ F.map (homOfLE bot_le : (⊥ : Opens X) ⟶ V).op)
    obtain ⟨K, hK, _, hDimK, η', hη', _⟩ :=
      hRel ⊥ V isCompact_empty hVc bot_le m ζ ηBot hηBot
    exact ⟨K, hK, hDimK, η', hη'⟩
  tfae_have 2 → 3 := by
    intro hAbs U hUc m ζ
    obtain ⟨K, hK, hDimK, η', hη'⟩ := hAbs U hUc m ζ
    refine ⟨K, hK, hDimK, PUnit.{u + 1}, fun _ ↦ ⟨(U : Set X) \ K, hK.2.1⟩,
      fun _ ↦ Set.sdiff_subset, Set.iUnion_const _, fun _ ↦ ⟨η', hη'⟩⟩
  tfae_have 3 → 1 := by
    intro hStrong U V hUc hVc hUV m ζ η hη
    have hStrongT : IsStronglyConnectiveIn (⊤ : CompactOpens X) FT k :=
      (isStronglyConnective_iff_in_top F k).1 hStrong
    have hRelT : SatisfiesVanishingRel (⊤ : CompactOpens X) FT k :=
      (hTfae.out 3 1).mp hStrongT
    let U' : Opens (⊤ : CompactOpens X) := Opens.comap (⟨e, e.continuous⟩ : C(_, _)) U
    let V' : Opens (⊤ : CompactOpens X) := Opens.comap (⟨e, e.continuous⟩ : C(_, _)) V
    have hU'c : IsCompact (U' : Set (⊤ : CompactOpens X)) := by
      have hEq : (U' : Set (⊤ : CompactOpens X)) = e.symm '' (U : Set X) := by
        ext x; simp only [U', Opens.coe_comap, Set.mem_preimage, Set.mem_image]
        exact ⟨fun h ↦ ⟨x.1, h, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by cases hyx; exact hy⟩
      rw [hEq]; exact hUc.image e.symm.continuous
    have hV'c : IsCompact (V' : Set (⊤ : CompactOpens X)) := by
      have hEq : (V' : Set (⊤ : CompactOpens X)) = e.symm '' (V : Set X) := by
        ext x; simp only [V', Opens.coe_comap, Set.mem_preimage, Set.mem_image]
        exact ⟨fun h ↦ ⟨x.1, h, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by cases hyx; exact hy⟩
      rw [hEq]; exact hVc.image e.symm.continuous
    have hU'V' : U' ≤ V' := fun x hx ↦ hUV hx
    have hMapU : Opens.comap (⟨e.symm, e.symm.continuous⟩ : C(_, _)) U' = U := by ext x; rfl
    have hMapV : Opens.comap (⟨e.symm, e.symm.continuous⟩ : C(_, _)) V' = V := by ext x; rfl
    let ζ' : (∂Δ[m] : SSet.{v}) ⟶ FT.obj (op V') :=
      ζ ≫ F.map (eqToIso hMapV).hom.op
    let η'0 : (Δ[m] : SSet.{v}) ⟶ FT.obj (op U') :=
      η ≫ F.map (eqToIso hMapU).hom.op
    have hη'0 : (boundary m).ι ≫ η'0 = ζ' ≫ FT.map (homOfLE hU'V').op := by
      dsimp only [η'0, ζ', FT, transportSheaf]
      rw [← Category.assoc, hη]
      simp only [Category.assoc, Functor.comp_map, ← F.map_comp]
      rfl
    obtain ⟨K', hK', hK'Sub, hDimK', ηT, hηT, HT, hHT⟩ :=
      hRelT U' V' hU'c hV'c hU'V' m ζ' η'0 hη'0
    let K : Set X := ((↑) '' K' : Set X)
    have hDiffEq : (V : Set X) \ K =
        (Opens.comap (⟨e.symm, e.symm.continuous⟩ : C(_, _)) ⟨(V' : Set (⊤ : CompactOpens X)) \ K', hK'.2.1⟩ : Set X) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_image, Subtype.exists, K, Opens.coe_comap, Opens.coe_mk,
        Set.mem_preimage]
      constructor
      · rintro ⟨hxV, hxNotK⟩
        exact ⟨hxV, fun hxK' ↦ hxNotK ⟨x, trivial, hxK', rfl⟩⟩
      · rintro ⟨hxV, hxNotK'⟩
        exact ⟨hxV, fun ⟨y, _, hyK', hyx⟩ ↦ hxNotK' (by subst hyx; exact hyK')⟩
    have hK : IsCocompactClosedIn (V : Set X) K := by
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩; exact hK'.1 hx
      · rw [hDiffEq]; exact (Opens.comap (⟨e.symm, e.symm.continuous⟩ : C(_, _)) _).isOpen
      · have hImg : (V : Set X) \ K = ((↑) '' ((V' : Set (⊤ : CompactOpens X)) \ K') : Set X) := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_image, Subtype.exists, K]
          constructor
          · rintro ⟨hxV, hxNotK⟩
            exact ⟨x, trivial, ⟨hxV, fun hxK' ↦ hxNotK ⟨x, trivial, hxK', rfl⟩⟩, rfl⟩
          · rintro ⟨y, _, ⟨hyV, hyNotK'⟩, rfl⟩
            exact ⟨hyV, fun ⟨z, _, hzK', hzy⟩ ↦ hyNotK' (by subst hzy; exact hzK')⟩
        rw [hImg]
        exact hK'.2.2.image continuous_subtype_val
    have hKSub : K ⊆ (V : Set X) \ (U : Set X) := by
      rintro _ ⟨x, hxK', rfl⟩; exact hK'Sub hxK'
    have hOpenEq : Opens.comap (⟨e.symm, e.symm.continuous⟩ : C(_, _)) ⟨(V' : Set (⊤ : CompactOpens X)) \ K', hK'.2.1⟩ =
        ⟨(V : Set X) \ K, hK.2.1⟩ := by
      ext x; exact (Set.ext_iff.mp hDiffEq x).symm
    let eDiff : FT.obj (op ⟨(V' : Set (⊤ : CompactOpens X)) \ K', hK'.2.1⟩) ≅
        F.obj (op ⟨(V : Set X) \ K, hK.2.1⟩) := F.mapIso (eqToIso hOpenEq.symm).op
    let ηFin : (Δ[m] : SSet.{v}) ⟶ F.obj (op ⟨(V : Set X) \ K, hK.2.1⟩) :=
      ηT ≫ eDiff.hom
    have hηFin : (boundary m).ι ≫ ηFin =
        ζ ≫ F.map (homOfLE (show (⟨(V : Set X) \ K, hK.2.1⟩ : Opens X) ≤ V from
          Set.sdiff_subset)).op := by
      dsimp only [ηFin]
      rw [← Category.assoc, hηT]
      dsimp only [ζ', eDiff, FT, transportSheaf]
      simp only [Category.assoc, Functor.mapIso_hom, Functor.comp_map, ← F.map_comp]
      rfl
    let eUInv : FT.obj (op U') ⟶ F.obj (op U) := F.map (eqToIso hMapU.symm).hom.op
    let HFin : SSet.Homotopy
        (ηFin ≫ F.map (homOfLE (show U ≤ ⟨(V : Set X) \ K, hK.2.1⟩ from
          fun _ hxU ↦ ⟨hUV hxU, fun hxK ↦ (hKSub hxK).2 hxU⟩)).op) η :=
      mkHomotopy (HT.h ≫ eUInv)
        (by
          rw [← Category.assoc, HT.h₀]
          let ηT' : (Δ[m] : SSet.{v}) ⟶ F.obj (op (Opens.comap (⟨e.symm, e.symm.continuous⟩ : C(_, _))
              ⟨(V' : Set (⊤ : CompactOpens X)) \ K', hK'.2.1⟩)) := ηT
          change (ηT' ≫ F.map _) ≫ F.map _ = (ηT' ≫ F.map _) ≫ F.map _
          rw [Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp]
          rfl)
        (by
          rw [← Category.assoc, HT.h₁]
          dsimp only [η'0, eUInv, FT, transportSheaf]
          rw [Category.assoc, ← F.map_comp]
          have hId : (eqToIso hMapU).hom.op ≫ (eqToIso hMapU.symm).hom.op = 𝟙 (op U) := rfl
          rw [hId, F.map_id, Category.comp_id])
    refine ⟨K, hK, hKSub, hDimK', ηFin, hηFin, HFin, ?_⟩
    change ((boundary m).ι ▷ (Δ[1] : SSet.{v})) ≫ (HT.h ≫ eUInv) = _
    rw [← Category.assoc, hHT, Category.assoc]
    congr 1
    dsimp only [ζ', eUInv, FT, transportSheaf]
    simp only [Category.assoc, Functor.comp_map, ← F.map_comp]
    rfl
  tfae_finish

/-! ### Section 6: Pushforward, global sections, and homotopy dimension (HTT Corollaries `7.2.4.15`–`7.2.4.17`) -/

/-- Pushforward presheaf `π_* F` along a continuous map `π : X → Y`. -/
@[expose]
def pushforwardSheaf {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : Continuous π) (F : (Opens X)ᵒᵖ ⥤ SSet.{v}) :
    (Opens Y)ᵒᵖ ⥤ SSet.{v} :=
  (OrderHomClass.mono (Opens.comap (⟨π, hπ⟩ : C(X, Y)))).functor.op ⋙ F

/-- Pushforward along a spectral map `π : X → Y` preserves Heyting sheaves of Kan complexes. -/
theorem IsHeytingKanSheaf.pushforward {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {π : X → Y} (hSpec : IsSpectralMap π) {F : (Opens X)ᵒᵖ ⥤ SSet.{v}}
    (hF : IsHeytingKanSheaf F) :
    IsHeytingKanSheaf (pushforwardSheaf hSpec.continuous F) where
  kan U := hF.kan (Opens.comap (⟨π, hSpec.continuous⟩ : C(X, Y)) U)
  empty_contractible := by
    have hBot : Opens.comap (⟨π, hSpec.continuous⟩ : C(X, Y)) ⊥ = ⊥ := by ext x; simp
    change IsWeaklyContractible (F.obj (op (Opens.comap (⟨π, hSpec.continuous⟩ : C(X, Y)) ⊥)))
    rw [hBot]
    exact hF.empty_contractible
  mayerVietoris U W hU hW :=
    hF.mayerVietoris (Opens.comap (⟨π, hSpec.continuous⟩ : C(X, Y)) U) (Opens.comap (⟨π, hSpec.continuous⟩ : C(X, Y)) W)
      (hSpec.isCompact_preimage_of_isOpen U.isOpen hU)
      (hSpec.isCompact_preimage_of_isOpen W.isOpen hW)

/-- **HTT Corollary `7.2.4.15` (spectral-map case).**
Let `π : X → Y` be a continuous spectral map (`IsSpectralMap π`, ensuring preimages of compact
opens are compact open so Theorem `7.2.4.14` applies to `π⁻¹(V)`) between finite-dimensional
Heyting spaces such that for every `r : ℕ` and every cocompact closed subset `K ⊆ X` of Heyting
dimension `≤ r`, `π '' K` is contained in a cocompact closed subset `L ⊆ Y` of Heyting dimension
`≤ r`. Then `π_*` carries strongly `k`-connective sheaves on `X` to strongly `k`-connective
sheaves on `Y`.
(Note: the printed statement assumes only continuity of `π`, which does not imply `IsSpectralMap`;
this theorem establishes the spectral-map case.) -/
theorem pushforwardSheaf_isStronglyConnective {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [IsHeytingSpace X] [IsHeytingSpace Y]
    {nX nY : ℕ} (hDimX : HasHeytingDimLE X (nX : Ordinal.{u}))
    (hDimY : HasHeytingDimLE Y (nY : Ordinal.{u}))
    (π : X → Y) (hSpec : IsSpectralMap π)
    (hImgDim : ∀ (r : ℕ) (K : Set X), IsCocompactClosed K →
      HasHeytingDimLE K (r : Ordinal.{u}) →
      ∃ L : Set Y, IsCocompactClosed L ∧ π '' K ⊆ L ∧ HasHeytingDimLE L (r : Ordinal.{u}))
    {F : (Opens X)ᵒᵖ ⥤ SSet.{v}} (hF : IsHeytingKanSheaf F) {k : ℤ}
    (hStrong : IsStronglyConnective F k) :
    IsStronglyConnective (pushforwardSheaf hSpec.continuous F) k := by
  have hAbsX : SatisfiesGlobalVanishingAbs F k :=
    ((isStronglyConnective_tfae hDimX hF k).out 3 2).mp hStrong
  have hAbsY : SatisfiesGlobalVanishingAbs (pushforwardSheaf hSpec.continuous F) k := by
    intro V hVc m ζ
    let U : Opens X := Opens.comap (⟨π, hSpec.continuous⟩ : C(X, Y)) V
    have hUc : IsCompact (U : Set X) := hSpec.isCompact_preimage_of_isOpen V.isOpen hVc
    let ζ' : (∂Δ[m] : SSet.{v}) ⟶ F.obj (op U) := ζ
    obtain ⟨K, hK, hDimK, η', hη'⟩ := hAbsX U hUc m ζ'
    have hClKCocomp : IsCocompactClosed (closure K) :=
      hK.isCocompactClosed_closure U.isOpen hUc
    -- Obtain a cocompact closed `L ⊆ Y` containing `π '' closure K` with `dim L < m - k`.
    have hL : ∃ L : Set Y, IsCocompactClosed L ∧ π '' closure K ⊆ L ∧
        HasHeytingDimLTInt L ((m : ℤ) - k) := by
      by_cases hPos : 0 < (m : ℤ) - k
      · let r : ℕ := ((m : ℤ) - k - 1).toNat
        have hr : (r : ℤ) + 1 = (m : ℤ) - k := by omega
        rw [← hr, hasHeytingDimLTInt_nat_succ] at hDimK
        obtain ⟨L, hLC, hSub, hDimL⟩ := hImgDim r (closure K) hClKCocomp hDimK
        exact ⟨L, hLC, hSub, by rw [← hr, hasHeytingDimLTInt_nat_succ]; exact hDimL⟩
      · have hEmpty : IsEmpty (closure K : Set X) :=
          (hasHeytingDimLTInt_of_nonpos (not_lt.mp hPos)).1 hDimK
        have hClEmpty : closure K = ∅ := Set.isEmpty_coe_sort.mp hEmpty
        refine ⟨∅, isCocompactClosed_empty Y, by rw [hClEmpty, Set.image_empty], ?_⟩
        exact hasHeytingDimLTInt_of_isEmpty _ _
    obtain ⟨L, hLC, hLSub, hDimL⟩ := hL
    let LV : Set Y := L ∩ (V : Set Y)
    have hLV : IsCocompactClosedIn (V : Set Y) LV := hLC.inter_compactOpen V.isOpen hVc
    have hDimLV : HasHeytingDimLTInt (closure LV : Set Y) ((m : ℤ) - k) :=
      hDimL.of_cocompactClosed_subset (hLV.isCocompactClosed_closure V.isOpen hVc) hLC
        (closure_minimal Set.inter_subset_left hLC.isClosed)
    have hPreSub : (Opens.comap (⟨π, hSpec.continuous⟩ : C(X, Y)) ⟨(V : Set Y) \ LV, hLV.2.1⟩ : Opens X) ≤
        ⟨(U : Set X) \ K, hK.2.1⟩ := by
      intro x ⟨hxV, hxNotLV⟩
      exact ⟨hxV, fun hxK ↦ hxNotLV ⟨hLSub ⟨x, subset_closure hxK, rfl⟩, hxV⟩⟩
    refine ⟨LV, hLV, hDimLV, η' ≫ F.map (homOfLE hPreSub).op, ?_⟩
    change (boundary m).ι ≫ η' ≫ F.map (homOfLE hPreSub).op =
      ζ' ≫ F.map (homOfLE (show Opens.comap (⟨π, hSpec.continuous⟩ : C(X, Y))
        ⟨(V : Set Y) \ LV, hLV.2.1⟩ ≤ U from fun _ h ↦ h.1)).op
    rw [← Category.assoc, hη', Category.assoc, ← F.map_comp]
    rfl
  exact ((isStronglyConnective_tfae hDimY (hF.pushforward hSpec) k).out 2 3).mp hAbsY

/-- **HTT Corollary `7.2.4.16`.**
Let `X` be a Heyting space of finite Heyting dimension (`HasHeytingDimLE X (n : Ordinal)`) and let
`F` be a strongly `k`-connective Heyting sheaf of Kan complexes on `X`. Then the Kan complex of
global sections `F(⊤)` is `k`-connective. -/
theorem isKanConnective_globalSections {X : Type u} [TopologicalSpace X] [IsHeytingSpace X]
    {n : ℕ} (hDimX : HasHeytingDimLE X (n : Ordinal.{u}))
    {F : (Opens X)ᵒᵖ ⥤ SSet.{v}} (hF : IsHeytingKanSheaf F) {k : ℤ}
    (hStrong : IsStronglyConnective F k) :
    IsKanConnective (F.obj (op ⊤)) k := by
  have hAbs : SatisfiesGlobalVanishingAbs F k :=
    ((isStronglyConnective_tfae hDimX hF k).out 3 2).mp hStrong
  intro m hm ζ
  obtain ⟨K, hK, hDimK, η', hη'⟩ := hAbs ⊤ isCompact_univ m ζ
  have hNonpos : (m : ℤ) - k ≤ 0 := by omega
  have hEmpty : IsEmpty (closure K : Set X) :=
    (hasHeytingDimLTInt_of_nonpos hNonpos).1 hDimK
  have hKEmpty : K = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hxK
    exact hEmpty.false ⟨x, subset_closure hxK⟩
  have hOpenEq : (⟨((⊤ : Opens X) : Set X) \ K, hK.2.1⟩ : Opens X) = ⊤ := by
    ext x; simp [hKEmpty]
  refine ⟨η' ≫ F.map (eqToIso hOpenEq.symm).hom.op, ?_⟩
  rw [← Category.assoc, hη', Category.assoc, ← F.map_comp]
  have hId : (homOfLE (show (⟨((⊤ : Opens X) : Set X) \ K, hK.2.1⟩ : Opens X) ≤ ⊤ from
      Set.sdiff_subset)).op ≫ (eqToIso hOpenEq.symm).hom.op = 𝟙 (op ⊤) := rfl
  rw [hId, F.map_id, Category.comp_id]

/-- **HTT Corollary `7.2.4.17` (part 1: surjectivity on `π₀`).**
Let `X` be a Heyting space of Heyting dimension `≤ n` and let `F` be a (locally) `n`-connective
Heyting sheaf of Kan complexes on `X`. Then for every compact open subset `U ⊆ X`, the restriction
map `π₀(F(⊤)) → π₀(F(U))` is surjective. -/
theorem mapπ₀_globalSections_surjective_of_locallyConnective {X : Type u} [TopologicalSpace X]
    [IsHeytingSpace X] {n : ℕ} (hDimX : HasHeytingDimLE X (n : Ordinal.{u}))
    {F : (Opens X)ᵒᵖ ⥤ SSet.{v}} (hF : IsHeytingKanSheaf F)
    (hConn : IsLocallyKanConnective F (n : ℤ))
    (U : Opens X) (hUc : IsCompact (U : Set X)) :
    Function.Surjective (SSet.mapπ₀ (F.map (homOfLE le_top : U ⟶ ⊤).op)) := by
  have hStrong0 : IsStronglyConnective F 0 := by
    simpa only [sub_self] using hConn.isStronglyConnective_sub hDimX
  have hRel : SatisfiesGlobalVanishingRel F 0 :=
    ((isStronglyConnective_tfae hDimX hF 0).out 3 1).mp hStrong0
  intro y
  obtain ⟨y₀, rfl⟩ := SSet.π₀.mk_surjective y
  let ζ₀ : (∂Δ[0] : SSet.{v}) ⟶ F.obj (op ⊤) := isInitialBoundaryZero.to _
  let η₀ : (Δ[0] : SSet.{v}) ⟶ F.obj (op U) := SSet.yonedaEquiv.symm y₀
  have hη₀ : (boundary 0).ι ≫ η₀ = ζ₀ ≫ F.map (homOfLE le_top : U ⟶ ⊤).op :=
    isInitialBoundaryZero.hom_ext _ _
  obtain ⟨K, hK, _, hDimK, η', _, H, _⟩ :=
    hRel U ⊤ hUc isCompact_univ le_top 0 ζ₀ η₀ hη₀
  have hEmpty : IsEmpty (closure K : Set X) :=
    (hasHeytingDimLTInt_of_nonpos (by omega : ((0 : ℕ) : ℤ) - 0 ≤ 0)).1 hDimK
  have hKEmpty : K = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hxK
    exact hEmpty.false ⟨x, subset_closure hxK⟩
  have hOpenEq : (⟨((⊤ : Opens X) : Set X) \ K, hK.2.1⟩ : Opens X) = ⊤ := by
    ext x; simp [hKEmpty]
  let x₀ : F.obj (op ⊤) _⦋0⦌ := SSet.yonedaEquiv (η' ≫ F.map (eqToIso hOpenEq.symm).hom.op)
  refine ⟨SSet.π₀.mk x₀, ?_⟩
  rw [SSet.mapπ₀_mk]
  have hEqRest : (η' ≫ F.map (eqToIso hOpenEq.symm).hom.op) ≫
      F.map (homOfLE le_top : U ⟶ ⊤).op =
      η' ≫ F.map (homOfLE (fun x hxU ↦ ⟨trivial, fun hxK ↦ (by rw [hKEmpty] at hxK; exact hxK)⟩ :
        (U : Set X) ⊆ ((⊤ : Opens X) : Set X) \ K)).op := by
    rw [Category.assoc, ← F.map_comp]
    rfl
  have hEdge := edge_of_homotopy_point H
  have hSrc : SSet.yonedaEquiv ((η' ≫ F.map (eqToIso hOpenEq.symm).hom.op) ≫
      F.map (homOfLE le_top : U ⟶ ⊤).op) =
      (F.map (homOfLE le_top : U ⟶ ⊤).op).app (op ⦋0⦌) x₀ := by
    dsimp only [x₀]
    exact SSet.yonedaEquiv_comp _ _
  have hTgt : SSet.yonedaEquiv η₀ = y₀ := Equiv.apply_symm_apply _ _
  rw [← hSrc, hEqRest, ← hTgt]
  exact SSet.π₀.sound hEdge

/-- **HTT Corollary `7.2.4.17` (part 2: global sections nonemptiness / homotopy dimension `≤ n`).**
Every (locally) `n`-connective Heyting sheaf of Kan complexes on a Heyting space `X` of Heyting
dimension `≤ n` has a nonempty space of global sections `F(⊤)`. -/
theorem nonempty_globalSections_of_locallyConnective {X : Type u} [TopologicalSpace X]
    [IsHeytingSpace X] {n : ℕ} (hDimX : HasHeytingDimLE X (n : Ordinal.{u}))
    {F : (Opens X)ᵒᵖ ⥤ SSet.{v}} (hF : IsHeytingKanSheaf F)
    (hConn : IsLocallyKanConnective F (n : ℤ)) :
    Nonempty (F.obj (op ⊤) _⦋0⦌) := by
  have : (F.obj (op ⊥)).KanComplex := hF.kan ⊥
  obtain ⟨vBot⟩ := nonempty_obj0_of_isWeaklyContractible hF.empty_contractible
  obtain ⟨y, _⟩ := mapπ₀_globalSections_surjective_of_locallyConnective hDimX hF hConn
    ⊥ isCompact_empty (SSet.π₀.mk vBot)
  obtain ⟨x, _⟩ := SSet.π₀.mk_surjective y
  exact ⟨x⟩

end

end HigherToposTheory
