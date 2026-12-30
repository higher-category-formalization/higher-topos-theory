module

public import HigherToposTheory.Chapter7.CellLikeANRSourceReduction
public import HigherToposTheory.Chapter7.CellLikeANRSubdivision

import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Metrizable.Basic

/-!
# Haver (1975) Lemma 3, fine homotopy equivalences, and unconditional HTT 7.3.6.6 input `(c)`

This module completes the proof of W. E. Haver's theorem (*Mappings between ANRs that are fine
homotopy equivalences*, Pacific J. Math. 58, 1975, pp. 457–461) for locally compact, `σ`-compact
ANRs and thereby **unconditionally discharges input `(c)`** (`CellLikeRestrictionHomotopyEquivalence`)
of [HTT Proposition 7.3.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=800):

1. **Radial cone extension on a closed simplex** (`extend_from_boundary_of_nullHomotopic`):
   any null-homotopic continuous map from the boundary `∂|τ|` of a closed simplex `|τ|` (`τ.card ≥ 2`)
   into a space `U` extends continuously across `|τ|`.
2. **Haver (1975), Lemma 3** (`haver_lemma3_approx_lift`): given a locally finite complex `K`, a
   subcomplex `L`, a continuous map `f : C(|K|, Y)`, a continuous lift `g₀ : C(|L|, X)` of `f|_{|L|}`
   across a closed `UV^∞`-mapping `p : C(X, Y)`, and a `UV^∞` star-refinement chain `𝒰` with `𝒰 0 = α`
   such that every `|κ|` maps under `f` into some member of `𝒰 (2 * K.maxDim κ)`, there exists a
   continuous `g : C(|K|, X)` extending `g₀` on `|L|` such that `p.comp g` is `α`-close to `f`.
3. **Haver's theorem for locally compact, `σ`-compact ANRs**
   (`isFineHomotopyEquivalence_of_isProperMap_isUVInfinityMap`): every proper `UV^∞`-mapping
   between locally compact, `σ`-compact ANRs is a fine homotopy equivalence.
4. **Unconditional input `(c)` of HTT Proposition 7.3.6.6**
   (`cellLikeRestrictionHomotopyEquivalence`, `cellLike_tfae_of_openSubsetsHaveCWHomotopyType_unconditional_c`):
   for every proper map `p : C(X, Y)` of (not necessarily separable) locally compact ANRs whose
   fibres have trivial sheaf shape, every open restriction `p.restrictPreimage U` is a homotopy
   equivalence.
-/

public section

open TopologicalSpace Topology Set
open HigherToposTheory.CellLikeANRGeometry
open HigherToposTheory.CellLikeANRHaver
open HigherToposTheory.CellLikeANRFineHomotopy
open HigherToposTheory.CellLikeANRSubdivision
open HigherToposTheory.CellLikeANRSourceReduction
open scoped unitInterval BigOperators

universe u

namespace HigherToposTheory.CellLikeANRHaverProof

noncomputable section

/-! ### 1. Radial cone extension from `∂|τ|` to `|τ|` -/

section ConeExtension

open scoped Classical

variable {V : Type*}

/-- Boundary `∂|τ|` of a closed simplex `K.closedSimplex τ`: points of `K.closedSimplex τ`
having at least one zero barycentric coordinate in `τ`. -/
private def simplexBoundary (K : LocallyFiniteComplex V) (τ : Finset V) : Set K.Realization :=
  {x ∈ K.closedSimplex τ | ∃ v ∈ τ, x.1 v = 0}

private theorem simplexBoundary_eq_biUnion (K : LocallyFiniteComplex V) (τ : Finset V) :
    simplexBoundary K τ = ⋃ v ∈ τ, K.closedSimplex (τ.erase v) := by
  ext x
  simp only [simplexBoundary, Set.mem_ofPred_eq, Set.mem_iUnion, LocallyFiniteComplex.closedSimplex]
  constructor
  · rintro ⟨hxτ, v, hvτ, hxv0⟩
    refine ⟨v, hvτ, fun w hne ↦ Finset.mem_erase.2 ⟨fun hEq ↦ hne (hEq ▸ hxv0), hxτ w hne⟩⟩
  · rintro ⟨v, hvτ, hxer⟩
    refine ⟨fun w hne ↦ Finset.mem_of_mem_erase (hxer w hne), v, hvτ, ?_⟩
    by_contra hne
    exact (Finset.notMem_erase v τ) (hxer v hne)

private theorem isClosed_simplexBoundary (K : LocallyFiniteComplex V) (τ : Finset V) :
    IsClosed (simplexBoundary K τ) := by
  rw [simplexBoundary_eq_biUnion]
  exact τ.finite_toSet.isClosed_biUnion fun v _ ↦ K.isClosed_closedSimplex (τ.erase v)

private theorem isCompact_simplexBoundary (K : LocallyFiniteComplex V) (τ : Finset V) :
    IsCompact (simplexBoundary K τ) :=
  (K.isCompact_closedSimplex τ).of_isClosed_subset (isClosed_simplexBoundary K τ) fun _ h ↦ h.1

/-- Continuous minimum coordinate on a nonempty finite set `τ`. -/
private theorem continuous_finset_inf' {α : Type*} [TopologicalSpace α]
    (τ : Finset V) (hτne : τ.Nonempty) (f : V → α → ℝ) (hf : ∀ v ∈ τ, Continuous (f v)) :
    Continuous (fun x ↦ τ.inf' hτne (fun v ↦ f v x)) := by
  induction τ using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hτne).elim
  | insert a s ha ih =>
    by_cases hsne : s.Nonempty
    · have hEq : (fun x ↦ (insert a s).inf' hτne (fun v ↦ f v x)) =
          fun x ↦ min (f a x) (s.inf' hsne (fun v ↦ f v x)) := by
        funext x
        exact Finset.inf'_insert hsne (fun v ↦ f v x)
      rw [hEq]
      exact (hf a (Finset.mem_insert_self a s)).min
        (ih hsne fun v hv ↦ hf v (Finset.mem_insert_of_mem hv))
    · rw [Finset.not_nonempty_iff_eq_empty] at hsne
      subst hsne
      have hEq : (fun x ↦ (insert a (∅ : Finset V)).inf' hτne (fun v ↦ f v x)) = fun x ↦ f a x := by
        funext x; simp
      rw [hEq]
      exact hf a (Finset.mem_singleton_self a)

/-- **Radial cone extension on a single simplex `|τ|` (`τ.card ≥ 2`):** any null-homotopic
continuous map `g : C(simplexBoundary K τ, U)` extends continuously to `G : C(K.closedSimplex τ, U)`. -/
private theorem extend_from_boundary_of_nullHomotopic
    (K : LocallyFiniteComplex V) {τ : Finset V} (hτ : τ ∈ K.simplices) (_hτ2 : 2 ≤ τ.card)
    {U : Type u} [TopologicalSpace U] {g : C(simplexBoundary K τ, U)} {u₀ : U}
    (hNull : g.Homotopic (ContinuousMap.const _ u₀)) :
    ∃ G : C(K.closedSimplex τ, U),
      ∀ (x : K.closedSimplex τ) (hx : x.1 ∈ simplexBoundary K τ), G x = g ⟨x.1, hx⟩ := by
  obtain ⟨H⟩ := hNull
  have hτne : τ.Nonempty := K.nonempty_of_mem hτ
  have hcardPos : (0 : ℝ) < (τ.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hτne)
  -- Radial height `t(x) = |τ| * min_{v ∈ τ} x(v) ∈ [0, 1]`.
  let tFun : K.closedSimplex τ → ℝ := fun x ↦ (τ.card : ℝ) * τ.inf' hτne x.1.1
  have htCont : Continuous tFun :=
    continuous_const.mul (continuous_finset_inf' τ hτne
      (fun v (x : K.closedSimplex τ) ↦ x.1.1 v) fun v _ ↦
        (continuous_apply v).comp (continuous_subtype_val.comp continuous_subtype_val))
  have htMemI : ∀ x : K.closedSimplex τ, tFun x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    refine ⟨mul_nonneg hcardPos.le ((Finset.le_inf'_iff _ _).2 fun v _ ↦ x.1.2.1 v), ?_⟩
    calc (τ.card : ℝ) * τ.inf' hτne x.1.1
        = ∑ _v ∈ τ, τ.inf' hτne x.1.1 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ τ, x.1.1 v := Finset.sum_le_sum fun v hv ↦ Finset.inf'_le x.1.1 hv
      _ = 1 := K.sum_eq_one_of_mem_closedSimplex x.2
  have htZeroIff : ∀ x : K.closedSimplex τ, tFun x = 0 ↔ x.1 ∈ simplexBoundary K τ := fun x ↦ by
    dsimp only [tFun]
    rw [mul_eq_zero, or_iff_right hcardPos.ne']
    constructor
    · intro h0
      obtain ⟨v, hvτ, hvEq⟩ := Finset.exists_mem_eq_inf' hτne x.1.1
      exact ⟨x.2, v, hvτ, hvEq.symm.trans h0⟩
    · rintro ⟨-, v, hvτ, hxv0⟩
      exact le_antisymm ((Finset.inf'_le x.1.1 hvτ).trans_eq hxv0)
        ((Finset.le_inf'_iff _ _).2 fun w _ ↦ x.1.2.1 w)
  -- Radial projection `π(x) ∈ simplexBoundary K τ` for `tFun x < 1`.
  let projFun : (x : K.closedSimplex τ) → tFun x < 1 → V → ℝ := fun x _ v ↦
    if v ∈ τ then (x.1.1 v - τ.inf' hτne x.1.1) / (1 - tFun x) else 0
  have hprojMem : ∀ (x : K.closedSimplex τ) (hx : tFun x < 1),
      projFun x hx ∈ K.Realization := fun x hx ↦ by
    have hdenom : 0 < 1 - tFun x := sub_pos.2 hx
    refine ⟨fun v ↦ by
      dsimp only [projFun]; split_ifs with hv
      · exact div_nonneg (sub_nonneg.2 (Finset.inf'_le x.1.1 hv)) hdenom.le
      · exact le_refl 0,
      τ, hτ, fun v hne ↦ by by_contra hnot; exact hne (ite_eq_right hnot), ?_⟩
    dsimp only [projFun]
    rw [Finset.sum_congr rfl fun v hv ↦ ite_eq_left hv]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, K.sum_eq_one_of_mem_closedSimplex x.2,
      Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hdenom.ne'
  have hprojBdry : ∀ (x : K.closedSimplex τ) (hx : tFun x < 1),
      (⟨projFun x hx, hprojMem x hx⟩ : K.Realization) ∈ simplexBoundary K τ := fun x hx ↦ by
    obtain ⟨vMin, hvMinτ, hvMinEq⟩ := Finset.exists_mem_eq_inf' hτne x.1.1
    refine ⟨fun v hne ↦ by by_contra hnot; exact hne (ite_eq_right hnot), vMin, hvMinτ, ?_⟩
    change (if vMin ∈ τ then (x.1.1 vMin - τ.inf' hτne x.1.1) / (1 - tFun x) else 0) = 0
    rw [ite_eq_left hvMinτ, hvMinEq, sub_self, zero_div]
  let projB : {x : K.closedSimplex τ // tFun x < 1} → simplexBoundary K τ :=
    fun x ↦ ⟨⟨projFun x.1 x.2, hprojMem x.1 x.2⟩, hprojBdry x.1 x.2⟩
  have hprojB_cont : Continuous projB := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun v ↦ ?_) _) _
    by_cases hv : v ∈ τ
    · have hEq : (fun x : {x : K.closedSimplex τ // tFun x < 1} ↦ projFun x.1 x.2 v) =
          fun x ↦ (x.1.1.1 v - τ.inf' hτne x.1.1.1) / (1 - tFun x.1) := by
        funext x; dsimp only [projFun]; exact ite_eq_left hv
      rw [hEq]
      have hNum : Continuous (fun x : {x : K.closedSimplex τ // tFun x < 1} ↦
          x.1.1.1 v - τ.inf' hτne x.1.1.1) :=
        ((continuous_apply v).comp (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_subtype_val))).sub
          (continuous_finset_inf' τ hτne
            (fun w (x : {x : K.closedSimplex τ // tFun x < 1}) ↦ x.1.1.1 w) fun w _ ↦
              (continuous_apply w).comp (continuous_subtype_val.comp
                (continuous_subtype_val.comp continuous_subtype_val)))
      exact hNum.div (continuous_const.sub (htCont.comp continuous_subtype_val)) fun x ↦ (sub_pos.2 x.2).ne'
    · have hEq : (fun x : {x : K.closedSimplex τ // tFun x < 1} ↦ projFun x.1 x.2 v) = fun _ ↦ 0 := by
        funext x; dsimp only [projFun]; exact ite_eq_right hv
      rw [hEq]
      exact continuous_const
  -- Define `Gfun` on `K.closedSimplex τ`:
  let Gfun : K.closedSimplex τ → U := fun x ↦
    if hx : tFun x < 1 then H (⟨tFun x, htMemI x⟩, projB ⟨x, hx⟩) else u₀
  have hGcont : Continuous Gfun := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    by_cases hx : tFun x < 1
    · let O : Set (K.closedSimplex τ) := {y | tFun y < 1}
      have hO_open : IsOpen O := isOpen_lt htCont continuous_const
      have hContOn : ContinuousWithinAt Gfun O x := by
        rw [continuousWithinAt_iff_continuousAt_domRestrict Gfun hx]
        have hEq : O.domRestrict Gfun =
            fun y : O ↦ H (⟨tFun y.1, htMemI y.1⟩, projB y) := by
          funext y; exact dite_eq_left y.2
        rw [hEq]
        exact (H.continuous.comp (((htCont.comp continuous_subtype_val).subtype_mk _).prodMk hprojB_cont)).continuousAt
      exact hContOn.continuousAt (hO_open.mem_nhds hx)
    · -- At the barycenter (`tFun x = 1`), use the tube lemma on compact `simplexBoundary K τ`!
      have htEq1 : tFun x = 1 := le_antisymm (htMemI x).2 (not_lt.1 hx)
      have hGx : Gfun x = u₀ := dite_eq_right hx
      rw [ContinuousAt, hGx, tendsto_nhds]
      intro W hW hu₀W
      have hTube : ({(1 : I)} : Set I) ×ˢ (Set.univ : Set (simplexBoundary K τ)) ⊆ H ⁻¹' W := by
        rintro ⟨s, y⟩ ⟨hs, -⟩
        have hs1 : s = 1 := hs
        subst hs1
        change H (1, y) ∈ W
        simpa [H.apply_one y] using hu₀W
      have : CompactSpace (simplexBoundary K τ) := isCompact_iff_compactSpace.1 (isCompact_simplexBoundary K τ)
      obtain ⟨T₀, _, hT₀_open, -, h1T₀, hUniv, hProdSub⟩ :=
        generalized_tube_lemma isCompact_singleton isCompact_univ (hW.preimage H.continuous) hTube
      obtain ⟨δ, hδ_pos, hBall⟩ := Metric.isOpen_iff.1 hT₀_open (1 : I) (h1T₀ rfl)
      let O : Set (K.closedSimplex τ) := {y | 1 - δ < tFun y}
      have hO_open : IsOpen O := isOpen_lt continuous_const htCont
      have hxO : x ∈ O := by show 1 - δ < tFun x; linarith
      refine Filter.mem_of_superset (hO_open.mem_nhds hxO) fun y hyO ↦ ?_
      change Gfun y ∈ W
      dsimp only [Gfun]
      split_ifs with hy
      · have hMemT₀ : (⟨tFun y, htMemI y⟩ : I) ∈ T₀ := by
          refine hBall ?_
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
          change abs (tFun y - 1) < δ
          have hy1 : tFun y ≤ 1 := (htMemI y).2
          have hy2 : 1 - δ < tFun y := hyO
          rw [abs_of_nonpos (by linarith)]
          linarith
        exact hProdSub ⟨hMemT₀, hUniv trivial⟩
      · exact hu₀W
  refine ⟨⟨Gfun, hGcont⟩, fun x hxBdry ↦ ?_⟩
  have ht0 : tFun x = 0 := (htZeroIff x).2 hxBdry
  have hlt1 : tFun x < 1 := by linarith
  change Gfun x = g ⟨x.1, hxBdry⟩
  dsimp only [Gfun]
  rw [dite_eq_left hlt1]
  have htSub : (⟨tFun x, htMemI x⟩ : I) = 0 := Subtype.ext ht0
  have hProjEq : projB ⟨x, hlt1⟩ = ⟨x.1, hxBdry⟩ := by
    apply Subtype.ext; apply Subtype.ext; funext v
    change projFun x hlt1 v = x.1.1 v
    dsimp only [projFun]
    have hInf0 : τ.inf' hτne x.1.1 = 0 := by
      have := ht0; dsimp only [tFun] at this
      exact (mul_eq_zero.1 this).resolve_left hcardPos.ne'
    split_ifs with hv
    · rw [hInf0, ht0]; simp
    · symm; by_contra hne; exact hv (x.2 v hne)
  rw [htSub, hProjEq]
  exact H.apply_zero ⟨x.1, hxBdry⟩

end ConeExtension

/-! ### 2. Haver (1975), Lemma 3: Relative skeleton-by-skeleton approximate lifting -/

section HaverLemma3

open scoped Classical

variable {V : Type*}

/-- Realization `|L| ⊆ |K|` of a subcomplex `L` of `K`. -/
def subcomplexRealization {K : LocallyFiniteComplex V} (L : Subcomplex K) : Set K.Realization :=
  ⋃ κ ∈ L.simplices, K.closedSimplex κ

/-- Support finset of a point `x ∈ K.Realization`. -/
private def pointSupp {K : LocallyFiniteComplex V} (x : K.Realization) : Finset V :=
  (by
    obtain ⟨-, κ, -, hsupp, -⟩ := x.2
    exact κ.finite_toSet.subset fun v hv ↦ hsupp v hv : {v : V | x.1 v ≠ 0}.Finite).toFinset

private theorem mem_pointSupp_iff {K : LocallyFiniteComplex V} (x : K.Realization) (v : V) :
    v ∈ pointSupp x ↔ x.1 v ≠ 0 :=
  Set.Finite.mem_toFinset _

private theorem pointSupp_mem_simplices {K : LocallyFiniteComplex V} (x : K.Realization) :
    pointSupp x ∈ K.simplices := by
  obtain ⟨-, κ, hκK, hsupp, -⟩ := x.2
  obtain ⟨v₀, hv₀⟩ := K.exists_pos_coord x
  exact K.down_closed hκK (fun v hv ↦ hsupp v ((mem_pointSupp_iff x v).1 hv))
    ⟨v₀, (mem_pointSupp_iff x v₀).2 hv₀.ne'⟩

private theorem mem_closedSimplex_pointSupp {K : LocallyFiniteComplex V} (x : K.Realization) :
    x ∈ K.closedSimplex (pointSupp x) := fun v hv ↦ (mem_pointSupp_iff x v).2 hv

private theorem pointSupp_subset_of_mem_closedSimplex {K : LocallyFiniteComplex V}
    {κ : Finset V} {x : K.Realization} (hx : x ∈ K.closedSimplex κ) :
    pointSupp x ⊆ κ := fun v hv ↦ hx v ((mem_pointSupp_iff x v).1 hv)

private theorem mem_subcomplexRealization_iff {K : LocallyFiniteComplex V} {L : Subcomplex K}
    {x : K.Realization} :
    x ∈ subcomplexRealization L ↔ pointSupp x ∈ L.simplices := by
  constructor
  · intro hx
    obtain ⟨κ, hκL, hxκ⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨v₀, hv₀⟩ := K.exists_pos_coord x
    exact L.down_closed hκL (pointSupp_subset_of_mem_closedSimplex hxκ)
      ⟨v₀, (mem_pointSupp_iff x v₀).2 hv₀.ne'⟩
  · intro hL
    exact Set.mem_iUnion₂.2 ⟨pointSupp x, hL, mem_closedSimplex_pointSupp x⟩

/-- `r`-skeleton union `|L|` inside `K.Realization`. -/
private def skelUnion {K : LocallyFiniteComplex V} (L : Subcomplex K) (r : ℕ) :
    Set K.Realization :=
  {x : K.Realization | (pointSupp x).card ≤ r + 1} ∪ subcomplexRealization L

private theorem skelUnion_mono {K : LocallyFiniteComplex V} (L : Subcomplex K) {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) : skelUnion L r₁ ⊆ skelUnion L r₂ := fun _ hx ↦ by
  rcases hx with hx1 | hxL
  · exact Or.inl (hx1.trans (Nat.add_le_add_right h 1))
  · exact Or.inr hxL

private theorem closedSimplex_subset_skelUnion {K : LocallyFiniteComplex V} (L : Subcomplex K)
    {κ : Finset V} {r : ℕ} (h : κ.card ≤ r + 1 ∨ κ ∈ L.simplices) :
    K.closedSimplex κ ⊆ skelUnion L r := fun x hx ↦ by
  rcases h with hcard | hL
  · exact Or.inl ((Finset.card_le_card (pointSupp_subset_of_mem_closedSimplex hx)).trans hcard)
  · exact Or.inr (Set.mem_iUnion₂.2 ⟨κ, hL, hx⟩)

private theorem refinement_of_uvChain {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {p : C(X, Y)} {𝒰 : ℕ → Set (Set Y)}
    (hChain : ∀ n, IsUVInfinityStarRefinement p (𝒰 (n + 1)) (𝒰 n)) {n m : ℕ} (hnm : n ≤ m) :
    IsRefinement (𝒰 m) (𝒰 n) := by
  induction hnm with
  | refl => exact fun V hV ↦ ⟨V, hV, Set.Subset.rfl⟩
  | step _ ih => exact (hChain _).isStarRefinement.isRefinement.trans ih

/-- **Haver (1975), Lemma 3 (relative approximate lifting across closed `UV^∞`-maps).**
Let `K` be a locally finite complex, `L` a subcomplex of `K`, `p : C(X, Y)` a closed `UV^∞`-mapping,
`f : C(K.Realization, Y)`, and `g₀ : C(subcomplexRealization L, X)` a continuous lift of `f` on `|L|`.
Suppose `𝒰 : ℕ → Set (Set Y)` is a `UV^∞` star-refinement chain starting at `𝒰 0 = α` such that
every closed simplex `|κ|` of `K` maps under `f` into some member of `𝒰 (2 * K.maxDim κ)`.
Then there exists `g : C(K.Realization, X)` extending `g₀` on `|L|` with `MapsClose (p.comp g) f α`. -/
theorem haver_lemma3_approx_lift (K : LocallyFiniteComplex V) (L : Subcomplex K)
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {p : C(X, Y)} (hUV : IsUVInfinityMap p)
    (f : C(K.Realization, Y))
    (g₀ : C(subcomplexRealization L, X)) (hg₀ : ∀ z : subcomplexRealization L, p (g₀ z) = f z.1)
    {𝒰 : ℕ → Set (Set Y)} (hChain : ∀ n, IsUVInfinityStarRefinement p (𝒰 (n + 1)) (𝒰 n))
    (hFine : ∀ κ ∈ K.simplices, ∃ U ∈ 𝒰 (2 * K.maxDim κ), f '' K.closedSimplex κ ⊆ U) :
    ∃ g : C(K.Realization, X),
      (∀ z : subcomplexRealization L, g z.1 = g₀ z) ∧
      MapsClose (p.comp g) f (𝒰 0) := by
  by_cases hXne : Nonempty X
  · obtain ⟨xDummy⟩ := hXne
    -- Stage `r` data: total map `g : K.Realization → X` continuous on all `r`-simplices and `L`,
    -- agreeing with `g₀` on `|L|`, and satisfying the `2 * (K.maxDim κ - r)` cover bound!
    let Stage : ℕ → Type _ := fun r ↦
      { g : K.Realization → X //
        (∀ κ ∈ K.simplices, (κ.card ≤ r + 1 ∨ κ ∈ L.simplices) → ContinuousOn g (K.closedSimplex κ)) ∧
        (∀ z : subcomplexRealization L, g z.1 = g₀ z) ∧
        (∀ κ ∈ K.simplices, ∃ U ∈ 𝒰 (2 * (K.maxDim κ - r)),
          f '' K.closedSimplex κ ⊆ U ∧ ∀ x ∈ K.closedSimplex κ, x ∈ skelUnion L r → p (g x) ∈ U) }
    -- Base stage `r = 0`:
    let g0Fun : K.Realization → X := fun x ↦
      if hxL : x ∈ subcomplexRealization L then g₀ ⟨x, hxL⟩
      else (hUV.1 (f x)).choose
    have hg0_p : ∀ x : K.Realization, p (g0Fun x) = f x := fun x ↦ by
      dsimp only [g0Fun]
      split_ifs with hxL
      · exact hg₀ ⟨x, hxL⟩
      · exact (hUV.1 (f x)).choose_spec
    have hStage0 : Stage 0 := by
      refine ⟨g0Fun, ?_, fun z ↦ dite_eq_left z.2, ?_⟩
      · intro κ hκ hCase
        rcases hCase with hCard1 | hL
        · -- `κ.card ≤ 1` → `K.closedSimplex κ` is a subsingleton!
          have hSub : (K.closedSimplex κ).Subsingleton := by
            intro x₁ hx₁ x₂ hx₂
            obtain ⟨v₀, hv₀⟩ := K.nonempty_of_mem hκ
            have hκEq : κ = {v₀} := by
              ext v
              exact ⟨fun hv ↦ Finset.mem_singleton.2 (Finset.card_le_one_iff.1 hCard1 hv hv₀),
                fun hv ↦ (Finset.mem_singleton.1 hv) ▸ hv₀⟩
            subst hκEq
            apply Subtype.ext; funext v
            by_cases hv : v = v₀
            · subst hv
              have h1 : x₁.1 v = 1 := by simpa using K.sum_eq_one_of_mem_closedSimplex hx₁
              have h2 : x₂.1 v = 1 := by simpa using K.sum_eq_one_of_mem_closedSimplex hx₂
              linarith
            · have h1 : x₁.1 v = 0 := by by_contra hne; exact hv (Finset.mem_singleton.1 (hx₁ v hne))
              have h2 : x₂.1 v = 0 := by by_contra hne; exact hv (Finset.mem_singleton.1 (hx₂ v hne))
              linarith
          rw [continuousOn_iff_continuous_domRestrict]
          have : Subsingleton (K.closedSimplex κ) := hSub.coe_sort
          exact continuous_of_discreteTopology
        · rw [continuousOn_iff_continuous_domRestrict]
          have hSubL : K.closedSimplex κ ⊆ subcomplexRealization L := fun x hx ↦
            Set.mem_iUnion₂.2 ⟨κ, hL, hx⟩
          have hEq : (K.closedSimplex κ).domRestrict g0Fun =
              fun x : K.closedSimplex κ ↦ g₀ ⟨x.1, hSubL x.2⟩ := by
            funext x; exact dite_eq_left (hSubL x.2)
          rw [hEq]
          exact g₀.continuous.comp (continuous_subtype_val.subtype_mk _)
      · intro κ hκ
        obtain ⟨U, hU, hfU⟩ := hFine κ hκ
        refine ⟨U, by simpa using hU, hfU, fun x hx _ ↦ ?_⟩
        rw [hg0_p x]
        exact hfU ⟨x, hx, rfl⟩
    -- Inductive step `r → r + 1`:
    have hStep : ∀ (r : ℕ) (st : Stage r),
        { next : Stage (r + 1) // ∀ x ∈ skelUnion L r, next.1 x = st.1 x } := by
      intro r st
      set gᵣ := st.1
      have hContᵣ := st.2.1
      have hExtᵣ := st.2.2.1
      have hCovᵣ := st.2.2.2
      -- For every `(r + 1)`-simplex `τ ∈ K.simplices \ L` (`τ.card = r + 2`), build its cone extension!
      have hExtendSimplex : ∀ (τ : Finset V), τ ∈ K.simplices → τ.card = r + 2 → τ ∉ L.simplices →
          ∃ (A : Set Y), A ∈ 𝒰 (2 * (K.maxDim τ - (r + 1)) + 1) ∧
            f '' K.closedSimplex τ ⊆ A ∧
            ∃ G : C(K.closedSimplex τ, X),
              (∀ x : K.closedSimplex τ, p (G x) ∈ A) ∧
              (∀ (x : K.closedSimplex τ), x.1 ∈ simplexBoundary K τ → G x = gᵣ x.1) := by
        intro τ hτ hτcard hτNotL
        obtain ⟨B, hB, hfB, hgB⟩ := hCovᵣ τ hτ
        have hDge : r + 1 ≤ K.maxDim τ := by
          have := K.card_sub_one_le_maxDim hτ Finset.Subset.rfl (K.nonempty_of_mem hτ)
          omega
        have hIdxEq : 2 * (K.maxDim τ - r) = (2 * (K.maxDim τ - (r + 1)) + 1) + 1 := by omega
        have hB' : B ∈ 𝒰 ((2 * (K.maxDim τ - (r + 1)) + 1) + 1) := hIdxEq ▸ hB
        obtain ⟨A, hA, hStA, hNullA⟩ := hChain (2 * (K.maxDim τ - (r + 1)) + 1) B hB'
        have hBA : B ⊆ A := (subset_coverStar_of_mem hB').trans hStA
        -- `gᵣ` is continuous on `simplexBoundary K τ` (finite union of closed proper faces `τ.erase v`)!
        have hgᵣ_bdry_cont : ContinuousOn gᵣ (simplexBoundary K τ) := by
          rw [simplexBoundary_eq_biUnion]
          have hInd : ∀ F : Finset V, F ⊆ τ → ContinuousOn gᵣ (⋃ v ∈ F, K.closedSimplex (τ.erase v)) := by
            intro F
            induction F using Finset.induction_on with
            | empty => intro _; simp
            | insert a S ha ih =>
              intro hSub
              have hEq : (⋃ v ∈ insert a S, K.closedSimplex (τ.erase v)) =
                  K.closedSimplex (τ.erase a) ∪ ⋃ v ∈ S, K.closedSimplex (τ.erase v) := by
                ext x; simp
              rw [hEq]
              have haτ : a ∈ τ := hSub (Finset.mem_insert_self a S)
              have herCard : (τ.erase a).card = r + 1 := by
                have := Finset.card_erase_of_mem haτ; omega
              have herNe : (τ.erase a).Nonempty := Finset.card_pos.1 (by omega)
              have herK : τ.erase a ∈ K.simplices := K.down_closed hτ (Finset.erase_subset _ _) herNe
              refine (hContᵣ (τ.erase a) herK (Or.inl herCard.le)).union_of_isClosed
                (ih fun v hv ↦ hSub (Finset.mem_insert_of_mem hv))
                (K.isClosed_closedSimplex _)
                (S.finite_toSet.isClosed_biUnion fun v _ ↦ K.isClosed_closedSimplex _)
          exact hInd τ Finset.Subset.rfl
        have hBdryInSkel : simplexBoundary K τ ⊆ skelUnion L r := by
          rw [simplexBoundary_eq_biUnion]
          intro x hx
          obtain ⟨v, hvτ, hxer⟩ := Set.mem_iUnion₂.1 hx
          have herCard : (τ.erase v).card ≤ r + 1 := by
            have := Finset.card_erase_of_mem hvτ; omega
          exact closedSimplex_subset_skelUnion L (Or.inl herCard) hxer
        have hgᵣ_bdry_inSt : ∀ x : simplexBoundary K τ, p (gᵣ x.1) ∈ CoverStar B (𝒰 ((2 * (K.maxDim τ - (r + 1)) + 1) + 1)) :=
          fun x ↦ subset_coverStar_of_mem hB' (hgB x.1 x.2.1 (hBdryInSkel x.2))
        let gBdry : C(simplexBoundary K τ, (p ⁻¹' A : Set X)) :=
          ⟨fun x ↦ ⟨gᵣ x.1, hStA (hgᵣ_bdry_inSt x)⟩,
            (continuousOn_iff_continuous_domRestrict.1 hgᵣ_bdry_cont).subtype_mk _⟩
        obtain ⟨u₀, hHomA⟩ := hNullA
        let liftBdry : C(simplexBoundary K τ, (p ⁻¹' CoverStar B (𝒰 ((2 * (K.maxDim τ - (r + 1)) + 1) + 1)) : Set X)) :=
          ⟨fun x ↦ ⟨gᵣ x.1, hgᵣ_bdry_inSt x⟩,
            (continuousOn_iff_continuous_domRestrict.1 hgᵣ_bdry_cont).subtype_mk _⟩
        have hgBdryNull : gBdry.Homotopic (ContinuousMap.const _ u₀) := by
          have hComp : gBdry = (⟨fun v : p ⁻¹' CoverStar B _ ↦ ⟨v.1, Set.preimage_mono hStA v.2⟩,
              continuous_subtype_val.subtype_mk _⟩ : C(_, (p ⁻¹' A : Set X))).comp liftBdry := rfl
          have hConst : ContinuousMap.const (simplexBoundary K τ) u₀ =
              (ContinuousMap.const _ u₀).comp liftBdry := rfl
          rw [hComp, hConst]
          exact hHomA.comp (ContinuousMap.Homotopic.refl liftBdry)
        obtain ⟨Gsub, hGsub⟩ := extend_from_boundary_of_nullHomotopic K hτ (by omega) hgBdryNull
        refine ⟨A, hA, hfB.trans hBA,
          (⟨Subtype.val, continuous_subtype_val⟩ : C((p ⁻¹' A : Set X), X)).comp Gsub,
          fun x ↦ (Gsub x).2,
          fun x hxB ↦ congrArg Subtype.val (hGsub x hxB)⟩
      -- Choose `A_τ` and `G_τ` for every `(r + 1)`-simplex `τ ∉ L`:
      let isNew : Finset V → Prop := fun τ ↦ τ ∈ K.simplices ∧ τ.card = r + 2 ∧ τ ∉ L.simplices
      let Aof : (τ : Finset V) → isNew τ → Set Y := fun τ h ↦ (hExtendSimplex τ h.1 h.2.1 h.2.2).choose
      let Gof : (τ : Finset V) → (h : isNew τ) → C(K.closedSimplex τ, X) :=
        fun τ h ↦ (hExtendSimplex τ h.1 h.2.1 h.2.2).choose_spec.2.2.choose
      have hAof_mem : ∀ τ (h : isNew τ), Aof τ h ∈ 𝒰 (2 * (K.maxDim τ - (r + 1)) + 1) :=
        fun τ h ↦ (hExtendSimplex τ h.1 h.2.1 h.2.2).choose_spec.1
      have hAof_f : ∀ τ (h : isNew τ), f '' K.closedSimplex τ ⊆ Aof τ h :=
        fun τ h ↦ (hExtendSimplex τ h.1 h.2.1 h.2.2).choose_spec.2.1
      have hGof_p : ∀ τ (h : isNew τ) (x : K.closedSimplex τ), p (Gof τ h x) ∈ Aof τ h :=
        fun τ h ↦ (hExtendSimplex τ h.1 h.2.1 h.2.2).choose_spec.2.2.choose_spec.1
      have hGof_bdry : ∀ τ (h : isNew τ) (x : K.closedSimplex τ),
          x.1 ∈ simplexBoundary K τ → Gof τ h x = gᵣ x.1 :=
        fun τ h ↦ (hExtendSimplex τ h.1 h.2.1 h.2.2).choose_spec.2.2.choose_spec.2
      -- Define `gNext : K.Realization → X`!
      let gNext : K.Realization → X := fun x ↦
        if hx : x ∈ skelUnion L r then gᵣ x
        else if hNew : isNew (pointSupp x) then Gof (pointSupp x) hNew ⟨x, mem_closedSimplex_pointSupp x⟩
        else gᵣ x
      have hgNext_eq_on_skel : ∀ x ∈ skelUnion L r, gNext x = gᵣ x := fun x hx ↦ dite_eq_left hx
      have hgNext_eq_on_new : ∀ τ (h : isNew τ) (x : K.closedSimplex τ),
          gNext x.1 = Gof τ h x := fun τ h x ↦ by
        dsimp only [gNext]
        by_cases hxSk : x.1 ∈ skelUnion L r
        · rw [dite_eq_left hxSk]
          have hxBdry : x.1 ∈ simplexBoundary K τ := by
            rcases hxSk with hxCard | hxL
            · have hSub : pointSupp x.1 ⊆ τ := pointSupp_subset_of_mem_closedSimplex x.2
              have hNe : pointSupp x.1 ≠ τ := fun hEq ↦ by
                have h1 : (pointSupp x.1).card ≤ r + 1 := hxCard
                have h2 : τ.card = r + 2 := h.2.1
                rw [hEq] at h1; omega
              obtain ⟨v, hvτ, hvNot⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hSub, hNe⟩)
              refine ⟨x.2, v, hvτ, ?_⟩
              by_contra hne; exact hvNot ((mem_pointSupp_iff x.1 v).2 hne)
            · have hSub : pointSupp x.1 ⊆ τ := pointSupp_subset_of_mem_closedSimplex x.2
              have hNe : pointSupp x.1 ≠ τ := fun hEq ↦
                h.2.2 (hEq ▸ mem_subcomplexRealization_iff.1 hxL)
              obtain ⟨v, hvτ, hvNot⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hSub, hNe⟩)
              refine ⟨x.2, v, hvτ, ?_⟩
              by_contra hne; exact hvNot ((mem_pointSupp_iff x.1 v).2 hne)
          exact (hGof_bdry τ h x hxBdry).symm
        · rw [dite_eq_right hxSk]
          -- `x.1 ∉ skelUnion L r` and `pointSupp x.1 ⊆ τ` (`τ.card = r + 2`), so `pointSupp x.1 = τ`!
          have hSub : pointSupp x.1 ⊆ τ := pointSupp_subset_of_mem_closedSimplex x.2
          have hGt : r + 2 ≤ (pointSupp x.1).card := by
            have : ¬(pointSupp x.1).card ≤ r + 1 := fun hc ↦ hxSk (Or.inl hc)
            omega
          have hEqSupp : pointSupp x.1 = τ := Finset.eq_of_subset_of_card_le hSub (by omega)
          have hNewSupp : isNew (pointSupp x.1) := hEqSupp.symm ▸ h
          rw [dite_eq_left hNewSupp]
          have hGeq : ∀ {τ₁ τ₂ : Finset V} (hEq : τ₁ = τ₂) (h1 : isNew τ₁) (h2 : isNew τ₂)
              (z : K.Realization) (hz1 : z ∈ K.closedSimplex τ₁) (hz2 : z ∈ K.closedSimplex τ₂),
              Gof τ₁ h1 ⟨z, hz1⟩ = Gof τ₂ h2 ⟨z, hz2⟩ := by
            rintro τ₁ _ rfl h1 h2 z hz1 hz2; rfl
          exact hGeq hEqSupp hNewSupp h x.1 (mem_closedSimplex_pointSupp x.1) x.2
      refine ⟨⟨gNext, ?_, fun z ↦ (hgNext_eq_on_skel z.1 (Or.inr z.2)).trans (hExtᵣ z), ?_⟩, hgNext_eq_on_skel⟩
      · -- Continuity on every closed simplex `|κ|` with `κ.card ≤ r + 2 ∨ κ ∈ L`:
        intro κ hκ hCase
        by_cases hOld : κ.card ≤ r + 1 ∨ κ ∈ L.simplices
        · exact (hContᵣ κ hκ hOld).congr fun x hx ↦
            hgNext_eq_on_skel x (closedSimplex_subset_skelUnion L hOld hx)
        · push Not at hOld
          have hCardEq : κ.card = r + 2 := by
            rcases hCase with hc | hL
            · omega
            · exact (hOld.2 hL).elim
          have hNewκ : isNew κ := ⟨hκ, hCardEq, hOld.2⟩
          rw [continuousOn_iff_continuous_domRestrict]
          have hEq : (K.closedSimplex κ).domRestrict gNext = Gof κ hNewκ := by
            funext x; exact hgNext_eq_on_new κ hNewκ x
          rw [hEq]
          exact (Gof κ hNewκ).continuous
      · -- Cover bound at stage `r + 1` for every `κ ∈ K.simplices`:
        intro κ hκ
        by_cases hDle : K.maxDim κ ≤ r
        · -- `|κ| ⊆ skelUnion L r` already!
          obtain ⟨U, hU, hfU, hgU⟩ := hCovᵣ κ hκ
          have hEq0 : K.maxDim κ - (r + 1) = K.maxDim κ - r := by omega
          refine ⟨U, hEq0.symm ▸ hU, hfU, fun x hx _ ↦ ?_⟩
          have hCardLe : κ.card ≤ r + 1 := by
            have := K.card_sub_one_le_maxDim hκ Finset.Subset.rfl (K.nonempty_of_mem hκ)
            have := Finset.card_pos.2 (K.nonempty_of_mem hκ)
            omega
          have hxSk : x ∈ skelUnion L r := closedSimplex_subset_skelUnion L (Or.inl hCardLe) hx
          rw [hgNext_eq_on_skel x hxSk]
          exact hgU x hx hxSk
        · -- `r + 1 ≤ K.maxDim κ`: 2-step star-refinement closes the bound!
          have hDge : r + 1 ≤ K.maxDim κ := by omega
          let k : ℕ := 2 * (K.maxDim κ - (r + 1))
          obtain ⟨B, hB, hfB, hgB⟩ := hCovᵣ κ hκ
          have hIdx2 : 2 * (K.maxDim κ - r) = k + 2 := by omega
          obtain ⟨C, hC, hBC⟩ := (hChain (k + 1)).isStarRefinement.isRefinement B (hIdx2 ▸ hB)
          obtain ⟨U, hU, hStCU⟩ := (hChain k).isStarRefinement C hC
          have hCU : C ⊆ U := (subset_coverStar_of_mem hC).trans hStCU
          refine ⟨U, hU, hfB.trans (hBC.trans hCU), fun x hx hxSk1 ↦ ?_⟩
          by_cases hxSk0 : x ∈ skelUnion L r
          · rw [hgNext_eq_on_skel x hxSk0]
            exact hCU (hBC (hgB x hx hxSk0))
          · -- `x ∈ skelUnion L (r + 1) \ skelUnion L r`, so `τ := pointSupp x ⊆ κ` is a new `(r + 1)`-simplex!
            let τ := pointSupp x
            have hτSub : τ ⊆ κ := pointSupp_subset_of_mem_closedSimplex hx
            have hτK : τ ∈ K.simplices := pointSupp_mem_simplices x
            have hτCard : τ.card = r + 2 := by
              rcases hxSk1 with hc | hL
              · have hLe : τ.card ≤ r + 2 := hc
                have hNot : ¬τ.card ≤ r + 1 := fun h ↦ hxSk0 (Or.inl h)
                omega
              · exact (hxSk0 (Or.inr hL)).elim
            have hτNotL : τ ∉ L.simplices := fun hL ↦ hxSk0 (Or.inr (mem_subcomplexRealization_iff.2 hL))
            have hNewτ : isNew τ := ⟨hτK, hτCard, hτNotL⟩
            have hgEq : gNext x = Gof τ hNewτ ⟨x, mem_closedSimplex_pointSupp x⟩ :=
              hgNext_eq_on_new τ hNewτ ⟨x, mem_closedSimplex_pointSupp x⟩
            rw [hgEq]
            have hpA : p (Gof τ hNewτ ⟨x, mem_closedSimplex_pointSupp x⟩) ∈ Aof τ hNewτ :=
              hGof_p τ hNewτ ⟨x, mem_closedSimplex_pointSupp x⟩
            have hDτ : K.maxDim κ ≤ K.maxDim τ := K.maxDim_anti hτSub (K.nonempty_of_mem hτK)
            have hLeIdx : k + 1 ≤ 2 * (K.maxDim τ - (r + 1)) + 1 := by omega
            obtain ⟨C', hC', hAC'⟩ := refinement_of_uvChain hChain hLeIdx (Aof τ hNewτ) (hAof_mem τ hNewτ)
            have hfxA : f x ∈ Aof τ hNewτ := hAof_f τ hNewτ ⟨x, mem_closedSimplex_pointSupp x, rfl⟩
            have hfxC : f x ∈ C := hBC (hfB ⟨x, hx, rfl⟩)
            exact hStCU (mem_coverStar_iff.2 ⟨C', hC', ⟨f x, hfxC, hAC' hfxA⟩, hAC' hpA⟩)
    -- Build the sequence `seq : ∀ r, Stage r`!
    let seq : ∀ r : ℕ, Stage r := fun r ↦ Nat.rec hStage0 (fun k prev ↦ (hStep k prev).1) r
    have hStabStep : ∀ (r : ℕ) (x : K.Realization), x ∈ skelUnion L r →
        (seq (r + 1)).1 x = (seq r).1 x := fun r x hx ↦ (hStep r (seq r)).2 x hx
    have hStab : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → ∀ x ∈ skelUnion L r₁,
        (seq r₂).1 x = (seq r₁).1 x := fun hle x hx ↦ by
      induction hle with
      | refl => rfl
      | step h ih => exact (hStabStep _ x (skelUnion_mono L h hx)).trans ih
    -- Limit map `gFun x := (seq ((pointSupp x).card - 1)).1 x`:
    let gFun : K.Realization → X := fun x ↦ (seq ((pointSupp x).card - 1)).1 x
    have hgFun_eq_on_simplex : ∀ (κ : Finset V) (r : ℕ), κ.card ≤ r + 1 →
        ∀ x ∈ K.closedSimplex κ, gFun x = (seq r).1 x := fun κ r hcard x hx ↦ by
      have hSub : (pointSupp x).card ≤ κ.card := Finset.card_le_card (pointSupp_subset_of_mem_closedSimplex hx)
      have hPos : 1 ≤ (pointSupp x).card := Finset.card_pos.2 (K.nonempty_of_mem (pointSupp_mem_simplices x))
      have hInSk : x ∈ skelUnion L ((pointSupp x).card - 1) := by
        refine Or.inl ?_
        change (pointSupp x).card ≤ (pointSupp x).card - 1 + 1
        omega
      exact (hStab (by omega : (pointSupp x).card - 1 ≤ r) x hInSk).symm
    have hgCont : Continuous gFun := by
      refine K.continuous_of_continuousOn_closedSimplex fun κ hκ ↦ ?_
      have hPos : 1 ≤ κ.card := Finset.card_pos.2 (K.nonempty_of_mem hκ)
      exact ((seq (κ.card - 1)).2.1 κ hκ (Or.inl (by omega))).congr
        fun x hx ↦ hgFun_eq_on_simplex κ (κ.card - 1) (by omega) x hx
    refine ⟨⟨gFun, hgCont⟩, fun z ↦ (seq ((pointSupp z.1).card - 1)).2.2.1 z, fun x ↦ ?_⟩
    let κ := pointSupp x
    have hκK : κ ∈ K.simplices := pointSupp_mem_simplices x
    let r := K.maxDim κ
    have hκCard : κ.card ≤ r + 1 := by
      have := K.card_sub_one_le_maxDim hκK Finset.Subset.rfl (K.nonempty_of_mem hκK)
      have := Finset.card_pos.2 (K.nonempty_of_mem hκK)
      omega
    obtain ⟨U, hU, hfU, hgU⟩ := (seq r).2.2.2 κ hκK
    have hSub0 : 2 * (K.maxDim κ - r) = 0 := by omega
    refine ⟨U, hSub0 ▸ hU, ?_, hfU ⟨x, mem_closedSimplex_pointSupp x, rfl⟩⟩
    change p (gFun x) ∈ U
    rw [hgFun_eq_on_simplex κ r hκCard x (mem_closedSimplex_pointSupp x)]
    exact hgU x (mem_closedSimplex_pointSupp x) (closedSimplex_subset_skelUnion L (Or.inl hκCard)
      (mem_closedSimplex_pointSupp x))
  · -- Empty `X`: since `p` is surjective, `Y` is empty, hence `K.Realization` is empty!
    rw [not_nonempty_iff] at hXne
    have hEmptyY : IsEmpty Y := ⟨fun y ↦ by obtain ⟨x, -⟩ := hUV.1 y; exact IsEmpty.false x⟩
    have hEmptyK : IsEmpty K.Realization := ⟨fun x ↦ IsEmpty.false (f x)⟩
    refine ⟨⟨fun x ↦ (IsEmpty.false x).elim, continuous_of_discreteTopology⟩,
      fun z ↦ (IsEmpty.false z.1).elim, fun x ↦ (IsEmpty.false x).elim⟩

end HaverLemma3

/-! ### 3. Haver (1975) theorem for locally compact, `σ`-compact ANRs -/

section HaverTheoremLocallyCompact

open scoped Classical

/-- **Haver (1975) theorem for locally compact, `σ`-compact ANRs.**
Every proper `UV^∞`-mapping `p : C(X, Y)` between locally compact, `σ`-compact absolute
neighborhood retracts is a fine homotopy equivalence. -/
theorem isFineHomotopyEquivalence_of_isProperMap_isUVInfinityMap
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]
    [SigmaCompactSpace X] [SigmaCompactSpace Y]
    {p : C(X, Y)} (hX : IsAbsoluteNeighborhoodRetract X) (hY : IsAbsoluteNeighborhoodRetract Y)
    (hp : IsProperMap p) (hUV : IsUVInfinityMap p) :
    IsFineHomotopyEquivalence p := by
  have : MetrizableSpace X := hX.metrizableSpace
  have : MetrizableSpace Y := hY.metrizableSpace
  intro α hα_open hα_cov
  have hα : IsOpenCover α := ⟨hα_open, hα_cov⟩
  -- Build star-refinement ladder `α₃ →* α₂ →* α₁ →* α`!
  obtain ⟨α₁, hα₁, hSt10⟩ := exists_isStarRefinement_of_metrizable hα
  obtain ⟨α₂, hα₂, hSt21⟩ := exists_isStarRefinement_of_metrizable hα₁
  obtain ⟨α₃, hα₃, hSt32⟩ := exists_isStarRefinement_of_metrizable hα₂
  -- Choose `β_Y` so `β_Y`-close maps into `Y` are `α₃`-homotopic, and `γ_Y` star-refining `β_Y`.
  obtain ⟨β_Y, hβ_Y, hCloseY⟩ := exists_cover_homotopic_of_close_anr hY hα₃
  obtain ⟨γ_Y, hγ_Y, hStγβ⟩ := exists_isStarRefinement_of_metrizable hβ_Y
  -- Step 1: Build `g : C(Y, X)` with `H_Y : (p.comp g).Homotopy id_Y` limited by `α₃`!
  obtain ⟨K, ψ_Y, h_Y, -, H_domY, hH_domY⟩ := exists_locallyFinite_nerve_domination_anr hY hγ_Y
  obtain ⟨𝒰_Y, h𝒰_Y0, h𝒰_Ycov, h𝒰_Ychain⟩ :=
    exists_isUVInfinityStarRefinement_chain hp.isClosedMap hUV hγ_Y
  have h𝒰_Y2cov : ∀ n, IsOpenCover (𝒰_Y (2 * n)) := fun n ↦ h𝒰_Ycov (2 * n)
  have h𝒰_Y2ref : ∀ n, IsRefinement (𝒰_Y (2 * (n + 1))) (𝒰_Y (2 * n)) := fun n ↦
    refinement_of_uvChain h𝒰_Ychain (by omega)
  obtain ⟨S_Y, hS_Yfine⟩ := haver_lemma1_subdivision K h_Y h𝒰_Y2cov h𝒰_Y2ref
  let emptyL : Subcomplex S_Y.complex := ⟨∅, Set.empty_subset _, fun h ↦ h.elim⟩
  have hEmptySub : IsEmpty (subcomplexRealization emptyL) :=
    ⟨fun z ↦ by obtain ⟨_, hκ, -⟩ := Set.mem_iUnion₂.1 z.2; exact hκ⟩
  let g₀_empty : C(subcomplexRealization emptyL, X) :=
    ⟨fun z ↦ (hEmptySub.false z).elim, continuous_of_discreteTopology⟩
  let evalSY : C(S_Y.complex.Realization, K.Realization) := ⟨S_Y.evalHomeo, S_Y.evalHomeo.continuous⟩
  let evalSY_inv : C(K.Realization, S_Y.complex.Realization) := ⟨S_Y.evalHomeo.symm, S_Y.evalHomeo.symm.continuous⟩
  have hg₀_empty : ∀ z : subcomplexRealization emptyL,
      p (g₀_empty z) = (h_Y.comp evalSY) z.1 := fun z ↦ (hEmptySub.false z).elim
  obtain ⟨hLiftY, -, hClose_hY⟩ := haver_lemma3_approx_lift S_Y.complex emptyL
    hUV (h_Y.comp evalSY) g₀_empty hg₀_empty h𝒰_Ychain hS_Yfine
  let g : C(Y, X) := hLiftY.comp (evalSY_inv.comp ψ_Y)
  have hClose_pg_id : MapsClose (p.comp g) (ContinuousMap.id Y) β_Y := by
    have h1 : MapsClose (p.comp g) (h_Y.comp ψ_Y) γ_Y := fun y ↦ by
      obtain ⟨U, hU, h1, h2⟩ := hClose_hY (S_Y.evalHomeo.symm (ψ_Y y))
      rw [h𝒰_Y0] at hU
      refine ⟨U, hU, h1, ?_⟩
      simpa [evalSY] using h2
    have h2 : MapsClose (h_Y.comp ψ_Y) (ContinuousMap.id Y) γ_Y := fun y ↦ by
      obtain ⟨U, hU, htrack⟩ := hH_domY y
      exact ⟨U, hU, by simpa [H_domY.apply_zero y] using htrack 0,
        by simpa [H_domY.apply_one y] using htrack 1⟩
    exact h1.trans_of_isStarRefinement h2 hStγβ
  obtain ⟨H_Y, hH_Y⟩ := hCloseY (p.comp g) (ContinuousMap.id Y) hClose_pg_id
  -- Step 2: Build `H_X : (g.comp p).Homotopy id_X` limited by `p ⁻¹' α` via `prismComplex M`!
  obtain ⟨M, ψ_X, h_X, -, H_domX, hH_domX⟩ :=
    exists_locallyFinite_nerve_domination_anr hX (hα₃.preimage p)
  let P := prismComplex M
  let eP : P.Realization ≃ₜ M.Realization × I := prismHomeo M
  let F : C(P.Realization, Y) :=
    ⟨fun w ↦ H_Y ((eP w).2, p (h_X (eP w).1)),
      H_Y.continuous.comp ((continuous_snd.comp eP.continuous).prodMk
        (p.continuous.comp (h_X.continuous.comp (continuous_fst.comp eP.continuous))))⟩
  obtain ⟨𝒰_P, h𝒰_P0, h𝒰_Pcov, h𝒰_Pchain⟩ :=
    exists_isUVInfinityStarRefinement_chain hp.isClosedMap hUV hα₃
  obtain ⟨S_P, hS_Pfine⟩ := haver_lemma1_subdivision P F (fun n ↦ h𝒰_Pcov (2 * n))
    (fun n ↦ refinement_of_uvChain h𝒰_Pchain (by omega))
  -- Boundary subcomplex `L_P ⊆ S_P.complex` corresponding to `|M| × {0, 1}`!
  let L_P : Subcomplex S_P.complex :=
    { simplices := {s ∈ S_P.complex.simplices |
        (∀ q ∈ s, ∀ hq : q ∈ P.Realization, (eP ⟨q, hq⟩).2 = 0) ∨
        (∀ q ∈ s, ∀ hq : q ∈ P.Realization, (eP ⟨q, hq⟩).2 = 1)}
      subset := fun _ h ↦ h.1
      down_closed := fun h hts htne ↦
        ⟨S_P.complex.down_closed h.1 hts htne,
          h.2.imp (fun h0 q hq ↦ h0 q (hts hq)) (fun h1 q hq ↦ h1 q (hts hq))⟩ }
  -- Characterize `subcomplexRealization L_P` as `t = 0 ∨ t = 1`!
  have hLP_iff : ∀ x : S_P.complex.Realization,
      x ∈ subcomplexRealization L_P ↔ (eP (S_P.evalHomeo x)).2 = 0 ∨ (eP (S_P.evalHomeo x)).2 = 1 := by
    intro x
    rw [mem_subcomplexRealization_iff]
    let s := pointSupp x
    have hsS : s ∈ S_P.complex.simplices := pointSupp_mem_simplices x
    have hxClosed : x ∈ S_P.complex.closedSimplex s := mem_closedSimplex_pointSupp x
    have hEvalEq : ∀ r : ℕ × Bool, (S_P.evalHomeo x).1 r = ∑ q ∈ s, x.1 q * q r := fun r ↦ by
      rw [S_P.evalHomeo_apply_val]
      exact geomEvalFun_eq_sum_of_mem_closedSimplex hxClosed r
    have hZeroIff : (eP (S_P.evalHomeo x)).2 = 0 ↔ ∀ q ∈ s, ∀ hq : q ∈ P.Realization, (eP ⟨q, hq⟩).2 = 0 := by
      rw [prismHomeo_snd_eq_zero_iff]
      constructor
      · intro hAll q hqs hqP
        rw [prismHomeo_snd_eq_zero_iff]
        intro v
        have hxq : 0 < x.1 q := lt_of_le_of_ne (x.2.1 q) (Ne.symm ((mem_pointSupp_iff x q).1 hqs))
        have hsum0 : ∑ q' ∈ s, x.1 q' * q' (v, true) = 0 := (hEvalEq (v, true)).symm.trans (hAll v)
        have hterm0 : x.1 q * q (v, true) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun q' hq' ↦
            mul_nonneg (x.2.1 q') ((S_P.vertex_mem hsS q' hq').1 (v, true))).1 hsum0 q hqs
        exact (mul_eq_zero.1 hterm0).resolve_left hxq.ne'
      · intro hAll v
        rw [hEvalEq (v, true)]
        refine Finset.sum_eq_zero fun q hqs ↦ ?_
        have hqP := S_P.vertex_mem hsS q hqs
        have hqv : q (v, true) = 0 := (prismHomeo_snd_eq_zero_iff M ⟨q, hqP⟩).1 (hAll q hqs hqP) v
        simp [hqv]
    have hOneIff : (eP (S_P.evalHomeo x)).2 = 1 ↔ ∀ q ∈ s, ∀ hq : q ∈ P.Realization, (eP ⟨q, hq⟩).2 = 1 := by
      rw [prismHomeo_snd_eq_one_iff]
      constructor
      · intro hAll q hqs hqP
        rw [prismHomeo_snd_eq_one_iff]
        intro v
        have hxq : 0 < x.1 q := lt_of_le_of_ne (x.2.1 q) (Ne.symm ((mem_pointSupp_iff x q).1 hqs))
        have hsum0 : ∑ q' ∈ s, x.1 q' * q' (v, false) = 0 := (hEvalEq (v, false)).symm.trans (hAll v)
        have hterm0 : x.1 q * q (v, false) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun q' hq' ↦
            mul_nonneg (x.2.1 q') ((S_P.vertex_mem hsS q' hq').1 (v, false))).1 hsum0 q hqs
        exact (mul_eq_zero.1 hterm0).resolve_left hxq.ne'
      · intro hAll v
        rw [hEvalEq (v, false)]
        refine Finset.sum_eq_zero fun q hqs ↦ ?_
        have hqP := S_P.vertex_mem hsS q hqs
        have hqv : q (v, false) = 0 := (prismHomeo_snd_eq_one_iff M ⟨q, hqP⟩).1 (hAll q hqs hqP) v
        simp [hqv]
    constructor
    · intro hsL
      exact hsL.2.imp hZeroIff.2 hOneIff.2
    · intro hOr
      exact ⟨hsS, hOr.imp hZeroIff.1 hOneIff.1⟩
  -- Prescribed boundary lift `g₀_P : C(subcomplexRealization L_P, X)`!
  let g₀Fun : subcomplexRealization L_P → X := fun z ↦
    if (eP (S_P.evalHomeo z.1)).2 = 0 then g (p (h_X (eP (S_P.evalHomeo z.1)).1))
    else h_X (eP (S_P.evalHomeo z.1)).1
  have hg₀Cont : Continuous g₀Fun := by
    let B₀ : Set (subcomplexRealization L_P) := {z | (eP (S_P.evalHomeo z.1)).2 = 0}
    let B₁ : Set (subcomplexRealization L_P) := {z | (eP (S_P.evalHomeo z.1)).2 = 1}
    have hB₀_closed : IsClosed B₀ :=
      isClosed_eq (continuous_snd.comp (eP.continuous.comp (S_P.evalHomeo.continuous.comp continuous_subtype_val)))
        continuous_const
    have hB₁_closed : IsClosed B₁ :=
      isClosed_eq (continuous_snd.comp (eP.continuous.comp (S_P.evalHomeo.continuous.comp continuous_subtype_val)))
        continuous_const
    have hCover : B₀ ∪ B₁ = Set.univ := by
      ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ (hLP_iff z.1).1 z.2⟩
    have hCont0 : ContinuousOn g₀Fun B₀ :=
      (g.continuous.comp (p.continuous.comp (h_X.continuous.comp
        (continuous_fst.comp (eP.continuous.comp (S_P.evalHomeo.continuous.comp continuous_subtype_val)))))).continuousOn.congr
        fun z hz ↦ ite_eq_left hz
    have hCont1 : ContinuousOn g₀Fun B₁ :=
      (h_X.continuous.comp
        (continuous_fst.comp (eP.continuous.comp (S_P.evalHomeo.continuous.comp continuous_subtype_val)))).continuousOn.congr
        fun z hz ↦ by
          have hne0 : (eP (S_P.evalHomeo z.1)).2 ≠ 0 := by
            have h1 : (eP (S_P.evalHomeo z.1)).2 = 1 := hz
            rw [h1]; exact one_ne_zero
          exact ite_eq_right hne0
    have hContUniv : ContinuousOn g₀Fun Set.univ :=
      hCover ▸ hCont0.union_of_isClosed hCont1 hB₀_closed hB₁_closed
    exact continuousOn_univ.1 hContUniv
  let g₀_P : C(subcomplexRealization L_P, X) := ⟨g₀Fun, hg₀Cont⟩
  let evalSP : C(S_P.complex.Realization, P.Realization) := ⟨S_P.evalHomeo, S_P.evalHomeo.continuous⟩
  have hg₀_P_lift : ∀ z : subcomplexRealization L_P,
      p (g₀_P z) = (F.comp evalSP) z.1 := fun z ↦ by
    change p (g₀Fun z) = H_Y ((eP (S_P.evalHomeo z.1)).2, p (h_X (eP (S_P.evalHomeo z.1)).1))
    dsimp only [g₀Fun]
    rcases (hLP_iff z.1).1 z.2 with h0 | h1
    · rw [ite_eq_left h0, h0, H_Y.apply_zero]; rfl
    · have hne0 : (eP (S_P.evalHomeo z.1)).2 ≠ 0 := by rw [h1]; exact one_ne_zero
      rw [ite_eq_right hne0, h1, H_Y.apply_one]; rfl
  -- Apply Haver Lemma 3 to get the approximate lift `FLift : C(S_P.complex.Realization, X)`!
  obtain ⟨FLift, hFLift_ext, hFLift_close⟩ := haver_lemma3_approx_lift S_P.complex L_P hUV
    (F.comp evalSP) g₀_P hg₀_P_lift h𝒰_Pchain hS_Pfine
  -- Assemble the 3 homotopies on `X`:
  -- (1) `H₁ : (g.comp p) ≃ (g.comp p).comp (h_X.comp ψ_X)` via `g ∘ p ∘ H_domX.symm`
  let H₁ : (g.comp p).Homotopy ((g.comp p).comp (h_X.comp ψ_X)) :=
    { toFun := fun q ↦ g (p (H_domX.symm q))
      continuous_toFun := g.continuous.comp (p.continuous.comp H_domX.symm.continuous)
      map_zero_left := fun x ↦ by simp
      map_one_left := fun x ↦ by simp }
  have hH₁_lim : HomotopyLimitedBy H₁ ((fun W ↦ p ⁻¹' W) '' α₂) := fun x ↦ by
    obtain ⟨_, ⟨A₃, hA₃, rfl⟩, htrack⟩ := homotopyLimitedBy_symm hH_domX x
    obtain ⟨A₂, hA₂, hSt⟩ := hSt32 A₃ hA₃
    refine ⟨p ⁻¹' A₂, ⟨A₂, hA₂, rfl⟩, fun t ↦ ?_⟩
    change p (g (p (H_domX.symm (t, x)))) ∈ A₂
    have hPtInA₃ : p (H_domX.symm (t, x)) ∈ A₃ := htrack t
    obtain ⟨B₃, hB₃, htrackY⟩ := hH_Y (p (H_domX.symm (t, x)))
    have h0 : p (g (p (H_domX.symm (t, x)))) ∈ B₃ := by
      simpa [H_Y.apply_zero] using htrackY 0
    have h1 : p (H_domX.symm (t, x)) ∈ B₃ := by
      simpa [H_Y.apply_one] using htrackY 1
    exact hSt (mem_coverStar_iff.2 ⟨B₃, hB₃, ⟨p (H_domX.symm (t, x)), hPtInA₃, h1⟩, h0⟩)
  -- (2) `H₂ : (g.comp p).comp (h_X.comp ψ_X) ≃ h_X.comp ψ_X` via `FLift (S_P.evalHomeo.symm (eP.symm (ψ_X x, t)))`
  let H₂ : ((g.comp p).comp (h_X.comp ψ_X)).Homotopy (h_X.comp ψ_X) :=
    { toFun := fun q ↦ FLift (S_P.evalHomeo.symm (eP.symm (ψ_X q.2, q.1)))
      continuous_toFun := FLift.continuous.comp (S_P.evalHomeo.symm.continuous.comp
        (eP.symm.continuous.comp ((ψ_X.continuous.comp continuous_snd).prodMk continuous_fst)))
      map_zero_left := fun x ↦ by
        let w := S_P.evalHomeo.symm (eP.symm (ψ_X x, 0))
        have hw0 : (eP (S_P.evalHomeo w)).2 = 0 := by simp [w]
        have hwL : w ∈ subcomplexRealization L_P := (hLP_iff w).2 (Or.inl hw0)
        change FLift w = g (p (h_X (ψ_X x)))
        rw [hFLift_ext ⟨w, hwL⟩]
        change g₀Fun ⟨w, hwL⟩ = _
        dsimp only [g₀Fun]
        rw [ite_eq_left hw0]
        simp [w]
      map_one_left := fun x ↦ by
        let w := S_P.evalHomeo.symm (eP.symm (ψ_X x, 1))
        have hw1 : (eP (S_P.evalHomeo w)).2 = 1 := by simp [w]
        have hwL : w ∈ subcomplexRealization L_P := (hLP_iff w).2 (Or.inr hw1)
        change FLift w = h_X (ψ_X x)
        rw [hFLift_ext ⟨w, hwL⟩]
        change g₀Fun ⟨w, hwL⟩ = _
        dsimp only [g₀Fun]
        have hne0 : (eP (S_P.evalHomeo w)).2 ≠ 0 := by rw [hw1]; exact one_ne_zero
        rw [ite_eq_right hne0]
        simp [w] }
  have hH₂_lim : HomotopyLimitedBy H₂ ((fun W ↦ p ⁻¹' W) '' α₂) := fun x ↦ by
    obtain ⟨A₃, hA₃, htrackY⟩ := hH_Y (p (h_X (ψ_X x)))
    obtain ⟨A₂, hA₂, hSt⟩ := hSt32 A₃ hA₃
    refine ⟨p ⁻¹' A₂, ⟨A₂, hA₂, rfl⟩, fun t ↦ ?_⟩
    let w := S_P.evalHomeo.symm (eP.symm (ψ_X x, t))
    obtain ⟨B₃, hB₃, hpFLift, hFw⟩ := hFLift_close w
    rw [h𝒰_P0] at hB₃
    have hFwEq : (F.comp evalSP) w = H_Y (t, p (h_X (ψ_X x))) := by
      change H_Y ((eP (S_P.evalHomeo w)).2, p (h_X (eP (S_P.evalHomeo w)).1)) = _
      simp [w]
    rw [hFwEq] at hFw
    exact hSt (mem_coverStar_iff.2 ⟨B₃, hB₃, ⟨H_Y (t, p (h_X (ψ_X x))), htrackY t, hFw⟩, hpFLift⟩)
  -- (3) `H₃ := H_domX : h_X.comp ψ_X ≃ id_X`, limited by `p ⁻¹' α₃`, hence `p ⁻¹' α₂`!
  have hPreRef : ∀ {β₁ β₂ : Set (Set Y)}, IsRefinement β₁ β₂ →
      IsRefinement ((fun W ↦ p ⁻¹' W) '' β₁) ((fun W ↦ p ⁻¹' W) '' β₂) := by
    rintro β₁ β₂ hRef _ ⟨V, hV, rfl⟩
    obtain ⟨U, hU, hVU⟩ := hRef V hV
    exact ⟨p ⁻¹' U, ⟨U, hU, rfl⟩, Set.preimage_mono hVU⟩
  have hPreStar : ∀ {β₁ β₂ : Set (Set Y)}, IsStarRefinement β₁ β₂ →
      IsStarRefinement ((fun W ↦ p ⁻¹' W) '' β₁) ((fun W ↦ p ⁻¹' W) '' β₂) := by
    rintro β₁ β₂ hStar _ ⟨V, hV, rfl⟩
    obtain ⟨U, hU, hSt⟩ := hStar V hV
    refine ⟨p ⁻¹' U, ⟨U, hU, rfl⟩, fun x hx ↦ hSt ?_⟩
    obtain ⟨_, ⟨V', hV', rfl⟩, ⟨z, hzV, hzV'⟩, hxV'⟩ := mem_coverStar_iff.1 hx
    exact mem_coverStar_iff.2 ⟨V', hV', ⟨p z, hzV, hzV'⟩, hxV'⟩
  have hH₃_lim : HomotopyLimitedBy H_domX ((fun W ↦ p ⁻¹' W) '' α₁) :=
    homotopyLimitedBy_mono hH_domX (hPreRef (hSt32.isRefinement.trans hSt21.isRefinement))
  have hH12_lim : HomotopyLimitedBy (H₁.trans H₂) ((fun W ↦ p ⁻¹' W) '' α₁) :=
    homotopyLimitedBy_trans_of_isStarRefinement hH₁_lim hH₂_lim (hPreStar hSt21)
  have hH123_lim : HomotopyLimitedBy ((H₁.trans H₂).trans H_domX) ((fun W ↦ p ⁻¹' W) '' α) :=
    homotopyLimitedBy_trans_of_isStarRefinement hH12_lim hH₃_lim (hPreStar hSt10)
  have hH_Y_α : HomotopyLimitedBy H_Y α :=
    homotopyLimitedBy_mono hH_Y
      (hSt32.isRefinement.trans (hSt21.isRefinement.trans hSt10.isRefinement))
  exact ⟨g, ⟨H_Y, hH_Y_α⟩, ⟨(H₁.trans H₂).trans H_domX, hH123_lim⟩⟩

end HaverTheoremLocallyCompact

/-! ### 4. Unconditional discharge of HTT Proposition 7.3.6.6 input `(c)` -/

section UnconditionalInputC

/-- **Unconditional proof of input `(c)` of HTT Proposition 7.3.6.6
(`CellLikeRestrictionHomotopyEquivalence`).**
For every proper continuous map `p : C(X, Y)` between (not necessarily separable) locally compact
ANRs whose point-inverses all have trivial sheaf shape, the restriction `p.restrictPreimage U` over
every open subset `U ⊆ Y` is a homotopy equivalence. -/
theorem cellLikeRestrictionHomotopyEquivalence :
    CellLikeRestrictionHomotopyEquivalence.{u} := by
  intro X Y _ _ _ _ p hX hY hp hFib U
  have : MetrizableSpace X := hX.metrizableSpace
  have : MetrizableSpace Y := hY.metrizableSpace
  have : MetrizableSpace U := IsEmbedding.subtypeVal.metrizableSpace
  have : LocallyConnectedSpace Y := locallyConnectedSpace_of_anr hY
  have : LocallyConnectedSpace U := U.isOpen.locallyConnectedSpace
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have : LocallyCompactSpace (p ⁻¹' (U : Set Y)) := (U.isOpen.preimage p.continuous).locallyCompactSpace
  have hXU_ANR : IsAbsoluteNeighborhoodRetract (p ⁻¹' (U : Set Y)) :=
    isAbsoluteNeighborhoodRetract_of_isOpen hX (U.isOpen.preimage p.continuous)
  have hYU_ANR : IsAbsoluteNeighborhoodRetract U :=
    isAbsoluteNeighborhoodRetract_of_isOpen hY U.isOpen
  have hpU : IsProperMap (p.restrictPreimage U) := isProperMap_restrictPreimage hp U
  let compSet : ConnectedComponents U → Set U := fun c ↦ ConnectedComponents.mk ⁻¹' {c}
  have hCompEq : ∀ y : U, compSet (ConnectedComponents.mk y) = connectedComponent y := fun y ↦ by
    ext z
    change ConnectedComponents.mk z = ConnectedComponents.mk y ↔ z ∈ connectedComponent y
    rw [ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]
  have hCompClopen : ∀ c : ConnectedComponents U, IsClopen (compSet c) := fun c ↦ by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [hCompEq y]
    exact isClopen_connectedComponent
  have hCompConn : ∀ c : ConnectedComponents U, ConnectedSpace (compSet c) := fun c ↦ by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [hCompEq y]
    exact Subtype.connectedSpace isConnected_connectedComponent
  refine isHomotopyEquivalence_of_clopen_partition compSet
    (fun c ↦ (hCompClopen c).isOpen)
    (fun c₁ c₂ hne ↦ Set.disjoint_left.2 fun y h1 h2 ↦
      hne (Eq.trans (Set.mem_singleton_iff.1 h1).symm (Set.mem_singleton_iff.1 h2)))
    (by ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.2 ⟨ConnectedComponents.mk y, rfl⟩⟩)
    (p.restrictPreimage U)
    (fun c ↦ ?_)
  let C_open : Opens U := ⟨compSet c, (hCompClopen c).isOpen⟩
  let pC := (p.restrictPreimage U).restrictPreimage C_open
  have hpC_proper : IsProperMap pC := isProperMap_restrictPreimage hpU C_open
  have : ConnectedSpace C_open := hCompConn c
  have : LocallyCompactSpace C_open := (hCompClopen c).isClosed.locallyCompactSpace
  have : MetrizableSpace C_open := IsEmbedding.subtypeVal.metrizableSpace
  have : SigmaCompactSpace C_open := sigmaCompactSpace_of_connected_locallyCompact_metrizable C_open
  have : LocallyCompactSpace ((p.restrictPreimage U) ⁻¹' (C_open : Set U)) :=
    (C_open.isOpen.preimage (p.restrictPreimage U).continuous).locallyCompactSpace
  have : MetrizableSpace ((p.restrictPreimage U) ⁻¹' (C_open : Set U)) :=
    IsEmbedding.subtypeVal.metrizableSpace
  have : SigmaCompactSpace ((p.restrictPreimage U) ⁻¹' (C_open : Set U)) :=
    sigmaCompactSpace_of_isProperMap hpC_proper
  have hXC_ANR : IsAbsoluteNeighborhoodRetract ((p.restrictPreimage U) ⁻¹' (C_open : Set U)) :=
    isAbsoluteNeighborhoodRetract_of_isOpen hXU_ANR
      (C_open.isOpen.preimage (p.restrictPreimage U).continuous)
  have hYC_ANR : IsAbsoluteNeighborhoodRetract C_open :=
    isAbsoluteNeighborhoodRetract_of_isOpen hYU_ANR C_open.isOpen
  have hFibC : ∀ y : C_open, HasTrivialSheafShape (ULift.{u + 1} (pC ⁻¹' {y})) := fun y ↦
    hasTrivialSheafShape_fibre_restrictPreimage (p.restrictPreimage U) C_open y
      (hasTrivialSheafShape_fibre_restrictPreimage p U y.1 (hFib y.1.1))
  have hUVC : IsUVInfinityMap pC :=
    isUVInfinityMap_of_hasTrivialSheafShape_fibre hXC_ANR hpC_proper hFibC
  exact isHomotopyEquivalence_of_isFineHomotopyEquivalence
    (isFineHomotopyEquivalence_of_isProperMap_isUVInfinityMap hXC_ANR hYC_ANR hpC_proper hUVC)

/-- **HTT Proposition 7.3.6.6** with input `(c)` unconditionally discharged (no Haver assumption
needed!), depending only on input `(a)` (`OpenSubsetsHaveCWHomotopyType`) and input `(b)`
(`HomotopyEquivalenceSectionsEquivalence`). -/
theorem cellLike_tfae_of_openSubsetsHaveCWHomotopyType_unconditional_c
    (hCW : OpenSubsetsHaveCWHomotopyType.{u})
    (h₂₁ : HomotopyEquivalenceSectionsEquivalence.{u})
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]
    {p : C(X, Y)} (hX : IsAbsoluteNeighborhoodRetract X) (hY : IsAbsoluteNeighborhoodRetract Y)
    (hp : IsProperMap p) :
    [SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p)),
      RestrictsToHomotopyEquivalences p,
      ∀ y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y}))].TFAE :=
  cellLike_tfae_of_openSubsetsHaveCWHomotopyType hCW h₂₁
    cellLikeRestrictionHomotopyEquivalence hX hY hp

end UnconditionalInputC

end

end HigherToposTheory.CellLikeANRHaverProof
