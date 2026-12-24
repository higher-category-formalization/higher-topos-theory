module

public import HigherToposTheory.Chapter7.InductiveAndInverseLimitDim
public import Mathlib.Geometry.Convex.ConvexSpace.Topology

import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Covering-Dimension Upper Bound for Finite Real Polyhedral Complexes (HTT §7.2.3)

Reusable topological covering-dimension upper bounds for real coordinate spaces, faces of finite
real standard simplices, finite real polyhedral complexes, and their cofiltered inverse limits
(toward **HTT Remark 7.2.3.3**, April 9, 2017,
[PDF p. 756](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=756), printed p. 738).

## Main results

1. **Real coordinate spaces `Fin n → ℝ`** (via the Kuhn open-star cover of `ℝⁿ` by integer lattice
   points and a two-piece even/odd compact annulus decomposition):
   - `hasCoveringDimLE_of_isCompact_fin_real`: every compact subset `K ⊆ Fin n → ℝ` satisfies
     `HasCoveringDimLE K n`.
   - `hasCoveringDimLE_Icc_fin_real`: every closed box `Set.Icc a b ⊆ Fin n → ℝ` satisfies
     `HasCoveringDimLE (Set.Icc a b) n`.
   - `hasCoveringDimLE_fin_real` and `coveringDim_fin_real_le`: `HasCoveringDimLE (Fin n → ℝ) n`
     and `coveringDim (Fin n → ℝ) ≤ n`.
   - `hasCoveringDimLE_of_isClosed_fin_real`: every closed subset `s ⊆ Fin n → ℝ` satisfies
     `HasCoveringDimLE s n`.
2. **Simplex faces and finite real polyhedral complexes**:
   - `stdSimplexFace I`: the closed face `{w : StdSimplex ℝ (Fin m) | w.weights.support ⊆ I}`.
   - `stdSimplexComplex F`: the finite union `⋃ I ∈ F, stdSimplexFace I`.
   - `isClosed_stdSimplexFace`, `isClosed_stdSimplexComplex`, `isCompact_stdSimplexFace`,
     `isCompact_stdSimplexComplex`, `compactSpace_stdSimplexComplex`, `t2Space_stdSimplexComplex`.
   - `hasCoveringDimLE_stdSimplexFace`: every face `I : Finset (Fin m)` with `I.card ≤ n + 1`
     satisfies `HasCoveringDimLE (stdSimplexFace I) n` (by deleting one pivot coordinate and
     embedding into `Fin (I.card - 1) → ℝ`).
   - `hasCoveringDimLE_stdSimplexComplex` and `coveringDim_stdSimplexComplex_le`: every finite
     family `F : Finset (Finset (Fin m))` whose faces satisfy `I.card ≤ n + 1` has
     `HasCoveringDimLE (stdSimplexComplex F) n` and `coveringDim (stdSimplexComplex F) ≤ n`.
3. **Transfer to homeomorphic stages and cofiltered inverse limits**:
   - `hasCoveringDimLE_of_homeomorph_stdSimplexComplex`: any space homeomorphic to
     `stdSimplexComplex F` (with `∀ I ∈ F, I.card ≤ n + 1`) has `HasCoveringDimLE X n`.
   - `hasCoveringDimLE_of_isCofilteredLimit_polyhedral`: any cofiltered inverse limit in `TopCat`
     of spaces homeomorphic to finite real polyhedral complexes of combinatorial dimension `≤ n`
     has `HasCoveringDimLE c.pt n`.

## Proof outline

For `v : Fin n → ℤ`, the open Kuhn star
`kuhnStar n v = {x : Fin n → ℝ | (∀ i, |x i - v i| < 1) ∧ (∀ i j, (x i - v i) - (x j - v j) < 1)}`
is an open subset of `Metric.ball (fun i ↦ (v i : ℝ)) 1`. These stars cover `Fin n → ℝ` (each `x`
lies in `kuhnStar n (fun i ↦ ⌊x i⌋)`), and at any `x` the sets
`S(v) = {i : Fin n | v i = ⌊x i⌋ + 1}` for `x ∈ kuhnStar n v` are upper sets of the total preorder
`i ↦ x i - ⌊x i⌋`, hence form a chain of subsets of `Fin n` of size at most `n + 1`. Scaling by
`ε = δ / 3` from a Lebesgue number `δ > 0` yields an open refinement of order `≤ n + 1` for every
compact `K ⊆ Fin n → ℝ`. Splitting `Fin n → ℝ` into two closed unions of pairwise-disjoint open
compact annuli and applying `HasFiniteCoveringDimLE.union_isClosed` yields
`HasCoveringDimLE (Fin n → ℝ) n`. Finally, each simplex face `stdSimplexFace I` embeds into
`Fin (I.card - 1) → ℝ` by dropping a pivot vertex and reconstructing its weight as `1` minus the
remaining sum, and `HasCoveringDimLE.iUnion_finset_isClosed` gives the bound for
`stdSimplexComplex F`.
-/

public section

open CategoryTheory Convexity Set TopologicalSpace Topology
open scoped Topology

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Kuhn open-star cover and covering dimension of `Fin n → ℝ` -/

/-- The open Kuhn star around an integer lattice point `v : Fin n → ℤ` in `Fin n → ℝ`:
the points `x` whose coordinate offsets `x i - v i` lie in `(-1, 1)` and have pairwise
differences strictly less than `1`. -/
private def kuhnStar (n : ℕ) (v : Fin n → ℤ) : Set (Fin n → ℝ) :=
  {x | (∀ i, |x i - (v i : ℝ)| < 1) ∧ ∀ i j, (x i - (v i : ℝ)) - (x j - (v j : ℝ)) < 1}

private theorem isOpen_kuhnStar (n : ℕ) (v : Fin n → ℤ) : IsOpen (kuhnStar n v) := by
  have hEq : kuhnStar n v =
      (⋂ i : Fin n, {x : Fin n → ℝ | |x i - (v i : ℝ)| < 1}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n,
        {x : Fin n → ℝ | (x i - (v i : ℝ)) - (x j - (v j : ℝ)) < 1}) := by
    ext x
    simp [kuhnStar]
  rw [hEq]
  refine (isOpen_iInter_of_finite fun i ↦ ?_).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_)
  · exact isOpen_lt (((continuous_apply i).sub continuous_const).abs) continuous_const
  · exact isOpen_lt
      (((continuous_apply i).sub continuous_const).sub
        ((continuous_apply j).sub continuous_const))
      continuous_const

private theorem iUnion_kuhnStar_eq_univ (n : ℕ) : (⋃ v : Fin n → ℤ, kuhnStar n v) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨fun i ↦ ⌊x i⌋, ?_, ?_⟩
  · intro i
    have h0 : 0 ≤ x i - (⌊x i⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le (x i))
    have h1 : x i - (⌊x i⌋ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x i))
    rw [abs_of_nonneg h0]
    exact h1
  · intro i j
    have hi : x i - (⌊x i⌋ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x i))
    have hj : 0 ≤ x j - (⌊x j⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le (x j))
    linarith

private theorem hasCoverOrderLE_kuhnStar (n : ℕ) : HasCoverOrderLE (kuhnStar n) n := by
  classical
  rw [hasCoverOrderLE_iff_forall_notMem]
  intro x g hg hMem
  let c : Fin n → ℤ := fun i ↦ ⌊x i⌋
  let f : Fin n → ℝ := fun i ↦ x i - (c i : ℝ)
  have hBound : ∀ (v : Fin n → ℤ), x ∈ kuhnStar n v → ∀ i, v i = c i ∨ v i = c i + 1 := by
    intro v hv i
    have hAbs : |x i - (v i : ℝ)| < 1 := hv.1 i
    have hLo : (c i : ℝ) ≤ x i := Int.floor_le (x i)
    have hHi : x i < (c i : ℝ) + 1 := Int.lt_floor_add_one (x i)
    have hvLo : (c i : ℝ) - 1 < (v i : ℝ) := by linarith [(abs_lt.mp hAbs).2]
    have hvHi : (v i : ℝ) < (c i : ℝ) + 2 := by linarith [(abs_lt.mp hAbs).1]
    have hIntLo : c i - 1 < v i := by exact_mod_cast hvLo
    have hIntHi : v i < c i + 2 := by exact_mod_cast hvHi
    omega
  let S : (Fin n → ℤ) → Finset (Fin n) := fun v ↦ Finset.univ.filter fun i ↦ v i = c i + 1
  have hInjS : ∀ (v w : Fin n → ℤ), x ∈ kuhnStar n v → x ∈ kuhnStar n w → S v = S w → v = w := by
    intro v w hv hw hEq
    funext i
    rcases hBound v hv i with hv0 | hv1 <;> rcases hBound w hw i with hw0 | hw1
    · rw [hv0, hw0]
    · have hiw : i ∈ S w := by simp [S, hw1]
      rw [← hEq] at hiw
      have : v i = c i + 1 := (Finset.mem_filter.mp hiw).2
      omega
    · have hiv : i ∈ S v := by simp [S, hv1]
      rw [hEq] at hiv
      have : w i = c i + 1 := (Finset.mem_filter.mp hiv).2
      omega
    · rw [hv1, hw1]
  have hUpper : ∀ (v : Fin n → ℤ), x ∈ kuhnStar n v → ∀ {i j : Fin n},
      j ∈ S v → f j ≤ f i → i ∈ S v := by
    intro v hv i j hj hle
    by_contra hi
    have hvj : v j = c j + 1 := (Finset.mem_filter.mp hj).2
    have hvi : v i = c i := by
      rcases hBound v hv i with h0 | h1
      · exact h0
      · exact (hi (by simp [S, h1])).elim
    have hDiff : (x i - (v i : ℝ)) - (x j - (v j : ℝ)) < 1 := hv.2 i j
    have hviR : (v i : ℝ) = (c i : ℝ) := by exact_mod_cast hvi
    have hvjR : (v j : ℝ) = (c j : ℝ) + 1 := by exact_mod_cast hvj
    rw [hviR, hvjR] at hDiff
    dsimp only [f] at hle
    linarith
  have hTotal : ∀ (v w : Fin n → ℤ), x ∈ kuhnStar n v → x ∈ kuhnStar n w →
      S v ⊆ S w ∨ S w ⊆ S v := by
    intro v w hv hw
    by_contra hNot
    push Not at hNot
    obtain ⟨i, hiv, hiw⟩ := Finset.not_subset.mp hNot.1
    obtain ⟨j, hjw, hjv⟩ := Finset.not_subset.mp hNot.2
    rcases le_total (f i) (f j) with hij | hji
    · exact hjv (hUpper v hv hiv hij)
    · exact hiw (hUpper w hw hjw hji)
  let cardMap : Fin (n + 2) → Fin (n + 1) := fun k ↦
    ⟨(S (g k)).card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (S (g k)))⟩
  have hCardLt : Fintype.card (Fin (n + 1)) < Fintype.card (Fin (n + 2)) := by simp
  obtain ⟨k₁, k₂, hne, hEqCard⟩ := Fintype.exists_ne_map_eq_of_card_lt cardMap hCardLt
  have hCardEq : (S (g k₁)).card = (S (g k₂)).card := congrArg Fin.val hEqCard
  have hSEq : S (g k₁) = S (g k₂) := by
    rcases hTotal (g k₁) (g k₂) (hMem k₁) (hMem k₂) with hSub | hSub
    · exact Finset.eq_of_subset_of_card_le hSub hCardEq.ge
    · exact (Finset.eq_of_subset_of_card_le hSub hCardEq.le).symm
  exact hne (hg (hInjS (g k₁) (g k₂) (hMem k₁) (hMem k₂) hSEq))

/-- Every compact subset of `Fin n → ℝ` has covering dimension `≤ n`. -/
theorem hasCoveringDimLE_of_isCompact_fin_real {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K) :
    HasCoveringDimLE K n := by
  classical
  by_cases hEmpty : IsEmpty K
  · exact (hasCoveringDimLE_zero_of_subsingleton K).mono (Nat.zero_le n)
  · have : Nonempty K := not_isEmpty_iff.mp hEmpty
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    rw [hasCoveringDimLE_iff_exists_refinement]
    intro α U hUo hU
    obtain ⟨δ, hδ, hBall⟩ :=
      lebesgue_number_lemma_of_metric (isCompact_univ : IsCompact (Set.univ : Set K)) hUo
        (by rw [hU])
    let ε : ℝ := δ / 3
    have hε : 0 < ε := by positivity
    let scale : K → Fin n → ℝ := fun x i ↦ ε⁻¹ * x.1 i
    have hScaleCont : Continuous scale :=
      continuous_pi fun i ↦ continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)
    let W : (Fin n → ℤ) → Set K := fun v ↦ scale ⁻¹' kuhnStar n v
    have hWo : ∀ v, IsOpen (W v) := fun v ↦ (isOpen_kuhnStar n v).preimage hScaleCont
    have hWcov : (⋃ v, W v) = Set.univ := by
      rw [← Set.preimage_iUnion, iUnion_kuhnStar_eq_univ, Set.preimage_univ]
    have hWord : HasCoverOrderLE W n := (hasCoverOrderLE_kuhnStar n).preimage scale
    have hRef : ∀ v : Fin n → ℤ, ∃ a : α, W v ⊆ U a := by
      intro v
      by_cases hNE : (W v).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hNE
        obtain ⟨a, ha⟩ := hBall x₀ (Set.mem_univ x₀)
        refine ⟨a, fun x hx ↦ ha ?_⟩
        rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hδ]
        intro i
        have h1 : |ε⁻¹ * x.1 i - (v i : ℝ)| < 1 := hx.1 i
        have h2 : |ε⁻¹ * x₀.1 i - (v i : ℝ)| < 1 := hx₀.1 i
        have h1' : |x.1 i - ε * (v i : ℝ)| < ε := by
          calc
            |x.1 i - ε * (v i : ℝ)| = |ε * (ε⁻¹ * x.1 i - (v i : ℝ))| := by
              congr 1; field_simp [hε.ne']
            _ = ε * |ε⁻¹ * x.1 i - (v i : ℝ)| := by rw [abs_mul, abs_of_pos hε]
            _ < ε * 1 := mul_lt_mul_of_pos_left h1 hε
            _ = ε := mul_one ε
        have h2' : |x₀.1 i - ε * (v i : ℝ)| < ε := by
          calc
            |x₀.1 i - ε * (v i : ℝ)| = |ε * (ε⁻¹ * x₀.1 i - (v i : ℝ))| := by
              congr 1; field_simp [hε.ne']
            _ = ε * |ε⁻¹ * x₀.1 i - (v i : ℝ)| := by rw [abs_mul, abs_of_pos hε]
            _ < ε * 1 := mul_lt_mul_of_pos_left h2 hε
            _ = ε := mul_one ε
        rw [Real.dist_eq]
        have hTri : |x.1 i - x₀.1 i| ≤ |x.1 i - ε * (v i : ℝ)| + |x₀.1 i - ε * (v i : ℝ)| := by
          have hSub : x.1 i - x₀.1 i = (x.1 i - ε * (v i : ℝ)) - (x₀.1 i - ε * (v i : ℝ)) := by
            ring
          rw [hSub]
          exact abs_sub _ _
        dsimp only [ε] at h1' h2'
        linarith
      · obtain ⟨x₀⟩ := ‹Nonempty K›
        obtain ⟨a, _⟩ := hBall x₀ (Set.mem_univ x₀)
        exact ⟨a, fun x hx ↦ (hNE ⟨x, hx⟩).elim⟩
    choose π hπ using hRef
    exact ⟨Fin n → ℤ, W, π, hWo, hWcov, hπ, hWord⟩

/-- Every closed box `Set.Icc a b ⊆ Fin n → ℝ` has covering dimension `≤ n`. -/
theorem hasCoveringDimLE_Icc_fin_real {n : ℕ} (a b : Fin n → ℝ) :
    HasCoveringDimLE (Set.Icc a b) n :=
  hasCoveringDimLE_of_isCompact_fin_real isCompact_Icc

/-- If a topological space `X` is covered by pairwise disjoint open sets each of covering
dimension `≤ n`, then `X` itself has covering dimension `≤ n`. -/
theorem hasCoveringDimLE_of_pairwise_disjoint_open_cover {X : Type u} [TopologicalSpace X]
    {ι : Type v} (O : ι → Set X) (hOo : ∀ i, IsOpen (O i))
    (hDisj : Pairwise fun i j ↦ Disjoint (O i) (O j))
    (hCov : (⋃ i, O i) = Set.univ) {n : ℕ} (hDim : ∀ i, HasCoveringDimLE (O i) n) :
    HasCoveringDimLE X n := by
  intro α U hUo hU
  have hPiece : ∀ i : ι, ∃ V : α → Set (O i),
      (∀ a, IsOpen (V a)) ∧ (⋃ a, V a) = Set.univ ∧
      (∀ a, V a ⊆ ((↑) : O i → X) ⁻¹' U a) ∧ HasCoverOrderLE V n := by
    intro i
    exact hDim i α (fun a ↦ ((↑) : O i → X) ⁻¹' U a)
      (fun a ↦ (hUo a).preimage continuous_subtype_val)
      (by rw [← Set.preimage_iUnion, hU, Set.preimage_univ])
  choose V hVo hVcov hVsub hVord using hPiece
  let W : α → Set X := fun a ↦ ⋃ i : ι, ((↑) : O i → X) '' V i a
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro a
    exact isOpen_iUnion fun i ↦ (hOo i).isOpenMap_subtype_val _ (hVo i a)
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hCov ▸ Set.mem_univ x : x ∈ ⋃ i, O i)
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hVcov i ▸ Set.mem_univ (⟨x, hi⟩ : O i))
    exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨i, ⟨x, hi⟩, ha, rfl⟩⟩
  · intro a x hx
    obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
    exact hVsub i a hy
  · rw [hasCoverOrderLE_iff_forall_notMem]
    intro x f hf hMem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hCov ▸ Set.mem_univ x : x ∈ ⋃ i, O i)
    have hMemI : ∀ k : Fin (n + 2), (⟨x, hi⟩ : O i) ∈ V i (f k) := by
      intro k
      obtain ⟨j, y, hy, hyx⟩ := Set.mem_iUnion.mp (hMem k)
      have hij : j = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hDisj hne) (hyx ▸ y.2) hi
      subst hij
      have hyEq : y = ⟨x, hi⟩ := Subtype.ext hyx
      rwa [← hyEq]
    exact (hasCoverOrderLE_iff_forall_notMem.mp (hVord i)) ⟨x, hi⟩ f hf hMemI

/-- Closed spherical shell `{x : Fin n → ℝ | k ≤ dist x 0 ≤ k + 1}`. -/
private def realAnnulus (n k : ℕ) : Set (Fin n → ℝ) :=
  {x | (k : ℝ) ≤ dist x 0 ∧ dist x 0 ≤ (k : ℝ) + 1}

private theorem isCompact_realAnnulus (n k : ℕ) : IsCompact (realAnnulus n k) := by
  have hClosed : IsClosed (realAnnulus n k) :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const)
  have hSub : realAnnulus n k ⊆
      Set.Icc (fun _ : Fin n ↦ -((k : ℝ) + 1)) (fun _ : Fin n ↦ (k : ℝ) + 1) := by
    intro x hx
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hle : |x i| ≤ (k : ℝ) + 1 := by
        calc
          |x i| = dist (x i) 0 := by simp
          _ ≤ dist x 0 := dist_le_pi_dist x 0 i
          _ ≤ (k : ℝ) + 1 := hx.2
      linarith [(abs_le.mp hle).1]
    · have hle : |x i| ≤ (k : ℝ) + 1 := by
        calc
          |x i| = dist (x i) 0 := by simp
          _ ≤ dist x 0 := dist_le_pi_dist x 0 i
          _ ≤ (k : ℝ) + 1 := hx.2
      linarith [(abs_le.mp hle).2]
  exact IsCompact.of_isClosed_subset isCompact_Icc hClosed hSub

private theorem isClosed_iUnion_even_realAnnulus (n : ℕ) :
    IsClosed (⋃ k : ℕ, realAnnulus n (2 * k)) := by
  rw [← isOpen_compl_iff]
  have hCompl : (⋃ k : ℕ, realAnnulus n (2 * k))ᶜ =
      ⋃ k : ℕ, {x : Fin n → ℝ | (2 * k + 1 : ℝ) < dist x 0 ∧ dist x 0 < (2 * k + 2 : ℝ)} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, realAnnulus, Set.mem_ofPred_eq, not_exists]
    constructor
    · intro hx
      let m : ℕ := Nat.floor (dist x 0)
      have hmLo : (m : ℝ) ≤ dist x 0 := Nat.floor_le dist_nonneg
      have hmHi : dist x 0 < (m : ℝ) + 1 := Nat.lt_floor_add_one (dist x 0)
      rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩
      · exfalso
        rw [hk] at hmLo hmHi
        exact hx k ⟨by push_cast at hmLo ⊢; linarith, by push_cast at hmHi ⊢; linarith⟩
      · rw [hk] at hmLo hmHi
        refine ⟨k, ?_, ?_⟩
        · have hne : dist x 0 ≠ (2 * k + 1 : ℝ) := by
            intro heq
            exact hx k ⟨by push_cast; linarith, by push_cast; linarith⟩
          have hmLo' : (2 * k + 1 : ℝ) ≤ dist x 0 := by push_cast at hmLo ⊢; linarith
          exact lt_of_le_of_ne hmLo' hne.symm
        · push_cast at hmHi ⊢; linarith
    · rintro ⟨k, hLo, hHi⟩ j ⟨hjLo, hjHi⟩
      have h1 : (2 * k + 1 : ℝ) < (2 * j : ℝ) + 1 := by
        have hjHi' : dist x 0 ≤ (2 * j : ℝ) + 1 := by push_cast at hjHi ⊢; linarith
        linarith
      have h2 : (2 * j : ℝ) < (2 * k + 2 : ℝ) := by
        have hjLo' : (2 * j : ℝ) ≤ dist x 0 := by push_cast at hjLo ⊢; linarith
        linarith
      have hkj : k < j := by
        have : (k : ℝ) < (j : ℝ) := by linarith
        exact_mod_cast this
      have hjk : j < k + 1 := by
        have : (j : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
  rw [hCompl]
  exact isOpen_iUnion fun k ↦
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)

/-- Every Euclidean coordinate space `Fin n → ℝ` has covering dimension `≤ n`. -/
theorem hasCoveringDimLE_fin_real (n : ℕ) : HasCoveringDimLE (Fin n → ℝ) n := by
  let A : Set (Fin n → ℝ) := ⋃ k : ℕ, realAnnulus n (2 * k)
  let B : Set (Fin n → ℝ) := ⋃ k : ℕ, realAnnulus n (2 * k + 1)
  have hAc : IsClosed A := isClosed_iUnion_even_realAnnulus n
  have hAB : A ∪ B = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    let m : ℕ := Nat.floor (dist x 0)
    have hmLo : (m : ℝ) ≤ dist x 0 := Nat.floor_le dist_nonneg
    have hmHi : dist x 0 < (m : ℝ) + 1 := Nat.lt_floor_add_one (dist x 0)
    rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩
    · rw [hk] at hmLo hmHi
      exact Or.inl (Set.mem_iUnion.mpr ⟨k, hmLo, hmHi.le⟩)
    · rw [hk] at hmLo hmHi
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, hmLo, hmHi.le⟩)
  have hDimA : HasCoveringDimLE A n := by
    let O : ℕ → Set A := fun k ↦ Subtype.val ⁻¹' realAnnulus n (2 * k)
    refine hasCoveringDimLE_of_pairwise_disjoint_open_cover O ?_ ?_ ?_ ?_
    · intro k
      have hEq : O k =
          Subtype.val ⁻¹' {x : Fin n → ℝ | (2 * k : ℝ) - 1 < dist x 0 ∧ dist x 0 < (2 * k + 2 : ℝ)} := by
        ext ⟨x, hx⟩
        simp only [O, Set.mem_preimage, realAnnulus, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩
          push_cast at h1 h2
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨hLo, hHi⟩
          obtain ⟨j, hjLo, hjHi⟩ := Set.mem_iUnion.mp hx
          have hkj : j = k := by
            push_cast at hjLo hjHi
            have h1 : (2 * k : ℝ) - 1 < (2 * j : ℝ) + 1 := by linarith
            have h2 : (2 * j : ℝ) < (2 * k + 2 : ℝ) := by linarith
            have hj1 : k < j + 1 := by
              have : (k : ℝ) < ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
              exact_mod_cast this
            have hj2 : j < k + 1 := by
              have : (j : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
              exact_mod_cast this
            omega
          subst hkj
          exact ⟨hjLo, hjHi⟩
      rw [hEq]
      exact ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
        (isOpen_lt (continuous_id.dist continuous_const) continuous_const)).preimage
        continuous_subtype_val
    · intro j k hjk
      refine Set.disjoint_left.mpr fun x hxj hxk ↦ ?_
      have hjLo : (2 * j : ℝ) ≤ dist x.1 0 := by exact_mod_cast hxj.1
      have hjHi : dist x.1 0 ≤ (2 * j : ℝ) + 1 := by exact_mod_cast hxj.2
      have hkLo : (2 * k : ℝ) ≤ dist x.1 0 := by exact_mod_cast hxk.1
      have hkHi : dist x.1 0 ≤ (2 * k : ℝ) + 1 := by exact_mod_cast hxk.2
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        linarith
      · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        linarith
    · refine Set.eq_univ_of_forall fun ⟨x, hx⟩ ↦ ?_
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨k, hk⟩
    · intro k
      let e : O k ≃ₜ realAnnulus n (2 * k) :=
        { toFun := fun z ↦ ⟨z.1.1, z.2⟩
          invFun := fun z ↦ ⟨⟨z.1, Set.mem_iUnion.mpr ⟨k, z.2⟩⟩, z.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
      exact (hasCoveringDimLE_of_isCompact_fin_real (isCompact_realAnnulus n (2 * k))).of_homeomorph
        e.symm
  have hDimB : HasCoveringDimLE B n := by
    let O : ℕ → Set B := fun k ↦ Subtype.val ⁻¹' realAnnulus n (2 * k + 1)
    refine hasCoveringDimLE_of_pairwise_disjoint_open_cover O ?_ ?_ ?_ ?_
    · intro k
      have hEq : O k =
          Subtype.val ⁻¹' {x : Fin n → ℝ | (2 * k : ℝ) < dist x 0 ∧ dist x 0 < (2 * k + 3 : ℝ)} := by
        ext ⟨x, hx⟩
        simp only [O, Set.mem_preimage, realAnnulus, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩
          push_cast at h1 h2
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨hLo, hHi⟩
          obtain ⟨j, hjLo, hjHi⟩ := Set.mem_iUnion.mp hx
          have hkj : j = k := by
            push_cast at hjLo hjHi
            have h1 : (2 * k : ℝ) < (2 * j + 2 : ℝ) := by linarith
            have h2 : (2 * j + 1 : ℝ) < (2 * k + 3 : ℝ) := by linarith
            have hj1 : k < j + 1 := by
              have : (k : ℝ) < ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
              exact_mod_cast this
            have hj2 : j < k + 1 := by
              have : (j : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
              exact_mod_cast this
            omega
          subst hkj
          exact ⟨hjLo, hjHi⟩
      rw [hEq]
      exact ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
        (isOpen_lt (continuous_id.dist continuous_const) continuous_const)).preimage
        continuous_subtype_val
    · intro j k hjk
      refine Set.disjoint_left.mpr fun x hxj hxk ↦ ?_
      have hjLo : (2 * j + 1 : ℝ) ≤ dist x.1 0 := by have := hxj.1; push_cast at this; linarith
      have hjHi : dist x.1 0 ≤ (2 * j + 2 : ℝ) := by have := hxj.2; push_cast at this; linarith
      have hkLo : (2 * k + 1 : ℝ) ≤ dist x.1 0 := by have := hxk.1; push_cast at this; linarith
      have hkHi : dist x.1 0 ≤ (2 * k + 2 : ℝ) := by have := hxk.2; push_cast at this; linarith
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        linarith
      · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        linarith
    · refine Set.eq_univ_of_forall fun ⟨x, hx⟩ ↦ ?_
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨k, hk⟩
    · intro k
      let e : O k ≃ₜ realAnnulus n (2 * k + 1) :=
        { toFun := fun z ↦ ⟨z.1.1, z.2⟩
          invFun := fun z ↦ ⟨⟨z.1, Set.mem_iUnion.mpr ⟨k, z.2⟩⟩, z.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
      exact (hasCoveringDimLE_of_isCompact_fin_real
        (isCompact_realAnnulus n (2 * k + 1))).of_homeomorph e.symm
  have hFin : HasFiniteCoveringDimLE (Fin n → ℝ) n :=
    HasFiniteCoveringDimLE.union_isClosed hAc hAB hDimA.toFinite hDimB.toFinite
  exact hasCoveringDimLE_iff_hasFiniteCoveringDimLE_t2.mpr hFin

/-- `coveringDim (Fin n → ℝ) ≤ n`. -/
theorem coveringDim_fin_real_le (n : ℕ) : coveringDim (Fin n → ℝ) ≤ (n : ℕ∞) :=
  (coveringDim_le_nat_iff (Fin n → ℝ) n).mpr (hasCoveringDimLE_fin_real n)

/-- Every closed subset of `Fin n → ℝ` has covering dimension `≤ n`. -/
theorem hasCoveringDimLE_of_isClosed_fin_real {n : ℕ} {s : Set (Fin n → ℝ)} (hs : IsClosed s) :
    HasCoveringDimLE s n :=
  (hasCoveringDimLE_fin_real n).of_isClosed hs

/-! ### Section 2: Simplex faces and finite real polyhedral complexes -/

/-- The closed face of the real standard simplex `StdSimplex ℝ (Fin m)` spanned by a vertex
subset `I : Finset (Fin m)`. -/
@[expose]
def stdSimplexFace {m : ℕ} (I : Finset (Fin m)) : Set (StdSimplex ℝ (Fin m)) :=
  {w | w.weights.support ⊆ I}

/-- The geometric carrier of a finite family `F : Finset (Finset (Fin m))` of faces of the real
standard simplex `StdSimplex ℝ (Fin m)`. -/
@[expose]
def stdSimplexComplex {m : ℕ} (F : Finset (Finset (Fin m))) : Set (StdSimplex ℝ (Fin m)) :=
  {w | ∃ I ∈ F, w.weights.support ⊆ I}

theorem stdSimplexComplex_eq_biUnion {m : ℕ} (F : Finset (Finset (Fin m))) :
    stdSimplexComplex F = ⋃ I ∈ F, stdSimplexFace I := by
  ext w
  simp [stdSimplexComplex, stdSimplexFace]

theorem isClosed_stdSimplexFace {m : ℕ} (I : Finset (Fin m)) : IsClosed (stdSimplexFace I) := by
  have hEq : stdSimplexFace I =
      ⋂ i : {j : Fin m // j ∉ I}, {w : StdSimplex ℝ (Fin m) | w.weights i.1 = 0} := by
    ext w
    simp only [stdSimplexFace, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hw i
      exact Finsupp.notMem_support_iff.mp fun hi ↦ i.2 (hw hi)
    · intro hw j hj
      by_contra hji
      exact (Finsupp.mem_support_iff.mp hj) (hw ⟨j, hji⟩)
  rw [hEq]
  exact isClosed_iInter fun i ↦
    isClosed_eq (StdSimplex.continuous_weights_apply ℝ i.1) continuous_const

theorem isClosed_stdSimplexComplex {m : ℕ} (F : Finset (Finset (Fin m))) :
    IsClosed (stdSimplexComplex F) := by
  rw [stdSimplexComplex_eq_biUnion]
  exact F.finite_toSet.isClosed_biUnion fun I _ ↦ isClosed_stdSimplexFace I

/-- Every finite real standard simplex `StdSimplex ℝ (Fin m)` is compact. -/
theorem isCompact_univ_stdSimplex_fin (m : ℕ) :
    IsCompact (Set.univ : Set (StdSimplex ℝ (Fin m))) := by
  let coor : StdSimplex ℝ (Fin m) → (Fin m → ℝ) := fun w j ↦ w.weights j
  have emb : Topology.IsClosedEmbedding coor :=
    StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (Fin m)
  have hRange : IsCompact (Set.range coor) :=
    IsCompact.of_isClosed_subset (s := Set.Icc (0 : Fin m → ℝ) 1) isCompact_Icc emb.isClosed_range
      (by rintro _ ⟨w, rfl⟩; exact ⟨fun j ↦ w.weights_nonneg j, fun j ↦ w.weights_apply_le_one j⟩)
  have hPre : coor ⁻¹' Set.range coor = Set.univ := Set.preimage_range coor
  rw [← hPre]
  exact emb.isCompact_preimage hRange

theorem isCompact_stdSimplexFace {m : ℕ} (I : Finset (Fin m)) :
    IsCompact (stdSimplexFace I) :=
  (isCompact_univ_stdSimplex_fin m).of_isClosed_subset (isClosed_stdSimplexFace I) (Set.subset_univ _)

theorem isCompact_stdSimplexComplex {m : ℕ} (F : Finset (Finset (Fin m))) :
    IsCompact (stdSimplexComplex F) :=
  (isCompact_univ_stdSimplex_fin m).of_isClosed_subset (isClosed_stdSimplexComplex F)
    (Set.subset_univ _)

theorem compactSpace_stdSimplexComplex {m : ℕ} (F : Finset (Finset (Fin m))) :
    CompactSpace (stdSimplexComplex F) :=
  isCompact_iff_compactSpace.mp (isCompact_stdSimplexComplex F)

theorem t2Space_stdSimplexComplex {m : ℕ} (F : Finset (Finset (Fin m))) :
    T2Space (stdSimplexComplex F) := by
  have emb : Topology.IsEmbedding (fun w : stdSimplexComplex F ↦ fun j : Fin m ↦ w.1.weights j) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin m)).comp .subtypeVal
  exact emb.t2Space

/-- Every face `stdSimplexFace I` supported on at most `n + 1` vertices has covering dimension
`≤ n`. -/
theorem hasCoveringDimLE_stdSimplexFace {m n : ℕ} {I : Finset (Fin m)} (hCard : I.card ≤ n + 1) :
    HasCoveringDimLE (stdSimplexFace I) n := by
  classical
  let A := stdSimplexFace I
  let wt : A → (Fin m → ℝ) := fun w i ↦ w.1.weights i
  have ew : Topology.IsEmbedding wt :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin m)).comp .subtypeVal
  by_cases hI : I.Nonempty
  · obtain ⟨a, ha⟩ := hI
    let T : Finset (Fin m) := I.erase a
    let e := Fintype.equivFin (↑T : Type)
    let k : ℕ := Fintype.card (↑T : Type)
    let f : A → (Fin k → ℝ) := fun w j ↦ wt w (e.symm j).1
    let g : (Fin k → ℝ) → (Fin m → ℝ) := fun v i ↦
      if hi : i ∈ T then v (e ⟨i, hi⟩)
      else if i = a then 1 - ∑ j : Fin k, v j
      else 0
    have cf : Continuous f :=
      continuous_pi fun j ↦ (continuous_apply (e.symm j).1).comp ew.continuous
    have cg : Continuous g := continuous_pi fun i ↦ by
      dsimp only [g]
      split
      · exact continuous_apply _
      · split
        · change Continuous fun v : Fin k → ℝ ↦ (1 : ℝ) - ∑ j : Fin k, v j
          exact continuous_const.sub (continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j)
        · exact continuous_const
    have hRecover : ∀ w : A, g (f w) = wt w := by
      intro w
      funext i
      by_cases hi : i ∈ T
      · simp [g, hi, f]
      by_cases hia : i = a
      · subst i
        have hSum : ∑ j : Fin k, f w j = ∑ i ∈ T, wt w i := by
          calc
            ∑ j : Fin k, f w j = ∑ t : T, wt w t.1 := by
              simpa [f] using (Equiv.sum_comp e.symm fun t : T ↦ wt w t.1)
            _ = ∑ i ∈ T, wt w i := Finset.sum_coe_sort T _
        have hOne : ∑ i ∈ I, wt w i = 1 := by
          rw [← w.1.total_of_fintype]
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj
          exact Finsupp.notMem_support_iff.mp fun hp ↦ hj (w.2 hp)
        have hErase := Finset.sum_erase_add I (fun j ↦ wt w j) ha
        change ∑ j ∈ T, wt w j + wt w a = ∑ j ∈ I, wt w j at hErase
        simp [g, hi, hSum]
        linarith
      · have hNotI : i ∉ I := fun hii ↦ hi (Finset.mem_erase.mpr ⟨hia, hii⟩)
        have hZero : wt w i = 0 := Finsupp.notMem_support_iff.mp fun hp ↦ hNotI (w.2 hp)
        simp [g, hi, hia, hZero]
    have hgf : g ∘ f = wt := funext hRecover
    have hEmb : Topology.IsEmbedding f := Topology.IsEmbedding.of_comp cf cg (hgf ▸ ew)
    have : CompactSpace A := isCompact_iff_compactSpace.mp (isCompact_stdSimplexFace I)
    have hRangeCompact : IsCompact (Set.range f) := isCompact_range cf
    have hDimRange : HasCoveringDimLE (Set.range f) k :=
      hasCoveringDimLE_of_isCompact_fin_real hRangeCompact
    have hDimA : HasCoveringDimLE A k := hDimRange.of_homeomorph hEmb.toHomeomorph.symm
    have hkLe : k ≤ n := by
      dsimp only [k, T]
      rw [Fintype.card_coe, Finset.card_erase_of_mem ha]
      omega
    exact hDimA.mono hkLe
  · have hEmpty : IsEmpty A := ⟨fun w ↦ by
      have hSupp : w.1.weights.support = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ hI ⟨i, w.2 hi⟩
      exact w.1.weights_ne_zero (Finsupp.support_eq_empty.mp hSupp)⟩
    exact (hasCoveringDimLE_zero_of_subsingleton A).mono (Nat.zero_le n)

/-- Every finite union `stdSimplexComplex F` of faces of `StdSimplex ℝ (Fin m)` each supported on
at most `n + 1` vertices has Book covering dimension `≤ n`. -/
theorem hasCoveringDimLE_stdSimplexComplex {m n : ℕ} {F : Finset (Finset (Fin m))}
    (hOrder : ∀ I ∈ F, I.card ≤ n + 1) :
    HasCoveringDimLE (stdSimplexComplex F) n := by
  let K := stdSimplexComplex F
  have : CompactSpace K := compactSpace_stdSimplexComplex F
  have : T2Space K := t2Space_stdSimplexComplex F
  let C : F → Set K := fun I ↦ Subtype.val ⁻¹' stdSimplexFace I.1
  have hClosed : ∀ I ∈ (Finset.univ : Finset F), IsClosed (C I) := fun I _ ↦
    (isClosed_stdSimplexFace I.1).preimage continuous_subtype_val
  have hCover : (⋃ I ∈ (Finset.univ : Finset F), C I) = Set.univ := by
    refine Set.eq_univ_of_forall fun ⟨w, I, hI, hw⟩ ↦ ?_
    exact Set.mem_biUnion (Finset.mem_univ (⟨I, hI⟩ : F)) (show (⟨w, I, hI, hw⟩ : K) ∈ C ⟨I, hI⟩ from hw)
  have hDim : ∀ I ∈ (Finset.univ : Finset F), HasCoveringDimLE (C I) n := by
    intro I _
    let e : C I ≃ₜ stdSimplexFace I.1 :=
      { toFun := fun z ↦ ⟨z.1.1, z.2⟩
        invFun := fun z ↦ ⟨⟨z.1, I.1, I.2, z.2⟩, z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    exact (hasCoveringDimLE_stdSimplexFace (hOrder I.1 I.2)).of_homeomorph e.symm
  exact HasCoveringDimLE.iUnion_finset_isClosed (Finset.univ : Finset F) C hClosed hCover hDim

/-- `coveringDim (stdSimplexComplex F) ≤ n` whenever every face `I ∈ F` has `I.card ≤ n + 1`. -/
theorem coveringDim_stdSimplexComplex_le {m n : ℕ} {F : Finset (Finset (Fin m))}
    (hOrder : ∀ I ∈ F, I.card ≤ n + 1) :
    coveringDim (stdSimplexComplex F) ≤ (n : ℕ∞) :=
  (coveringDim_le_nat_iff (stdSimplexComplex F) n).mpr (hasCoveringDimLE_stdSimplexComplex hOrder)

/-! ### Section 3: Transfer to homeomorphic stages and cofiltered inverse limits -/

/-- Any topological space homeomorphic to a finite real polyhedral complex of combinatorial
dimension `≤ n` has Book covering dimension `≤ n`. -/
theorem hasCoveringDimLE_of_homeomorph_stdSimplexComplex {X : Type u} [TopologicalSpace X]
    {m n : ℕ} {F : Finset (Finset (Fin m))} (e : X ≃ₜ stdSimplexComplex F)
    (hOrder : ∀ I ∈ F, I.card ≤ n + 1) :
    HasCoveringDimLE X n :=
  (hasCoveringDimLE_stdSimplexComplex hOrder).of_homeomorph e.symm

/-- **HTT Remark 7.2.3.3 (forward bound for finite real polyhedral stages).** Any cofiltered
inverse limit in `TopCat` of spaces homeomorphic to finite real polyhedral complexes of
combinatorial dimension `≤ n` has Book covering dimension `≤ n`. -/
theorem hasCoveringDimLE_of_isCofilteredLimit_polyhedral {J : Type v} [Category.{w} J]
    [IsCofiltered J] (D : J ⥤ TopCat.{max v u}) {n : ℕ}
    (hPoly : ∀ j : J, ∃ (m : ℕ) (F : Finset (Finset (Fin m))),
      Nonempty ((D.obj j : Type (max v u)) ≃ₜ stdSimplexComplex F) ∧ ∀ I ∈ F, I.card ≤ n + 1)
    {c : Limits.Cone D} (hc : Limits.IsLimit c) :
    HasCoveringDimLE c.pt n := by
  have hCompact : ∀ j : J, CompactSpace (D.obj j) := fun j ↦ by
    obtain ⟨m, F, ⟨e⟩, _⟩ := hPoly j
    have : CompactSpace (stdSimplexComplex F) := compactSpace_stdSimplexComplex F
    exact e.symm.compactSpace
  have hT2 : ∀ j : J, T2Space (D.obj j) := fun j ↦ by
    obtain ⟨m, F, ⟨e⟩, _⟩ := hPoly j
    have : T2Space (stdSimplexComplex F) := t2Space_stdSimplexComplex F
    exact e.isEmbedding.t2Space
  have hDim : ∀ j : J, HasCoveringDimLE (D.obj j) n := fun j ↦ by
    obtain ⟨m, F, ⟨e⟩, hOrder⟩ := hPoly j
    exact hasCoveringDimLE_of_homeomorph_stdSimplexComplex e hOrder
  exact hasCoveringDimLE_of_isCofilteredLimit_compactT2 D hCompact hT2 hDim hc

end

end HigherToposTheory
