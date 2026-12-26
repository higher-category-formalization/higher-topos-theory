module

public import HigherToposTheory.Chapter7.CellLikeANRGeometry
public import HigherToposTheory.Chapter7.CellLikeANRHaver

import HigherToposTheory.Chapter1.RealizedBooleanCube
import HigherToposTheory.Chapter1.RealizedStandardProducts
import HigherToposTheory.Chapter7.CellLikeFiberVsToposComparison
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Basic

/-!
# Source reduction of `CellLikeRestrictionHomotopyEquivalence` to Haver (1975)

This module proves the unconditional, Book-native source reduction from the actual sheaf-theoretic
hypotheses of input `(c)` of [HTT Proposition
7.3.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=800) (`CellLikeRestrictionHomotopyEquivalence`)
to the exact classical theorem of W. E. Haver, *Mappings between ANRs that are fine homotopy
equivalences*, Pacific J. Math. 58 (1975), pp. 457–461 (`HaverClosedUVInfinityHomotopyEquivalence`):

1. **Finite-coordinate Hilbert-cube reduction** (`exists_fin_open_nhds_hilbertCube`): any compact
   subset of an open set in the lifted Hilbert cube `ULift.{u} (ℕ → I)` admits an open neighborhood
   determined by finitely many coordinates.
2. **Finite nerve factorization in `[0, 1]^N`** (`exists_simplicial_factorization_of_compact_in_open_cube`):
   for any nonempty compact subset `K₀` of an open subset `W₀ ⊆ (Fin N → I)`, the inclusion
   `K₀ ↪ W₀` factors up to continuous homotopy in `W₀` through the geometric realization `|S|` of
   a finite subcomplex `S ⊆ Δ[m]` (the nerve of a finite convex-ball cover).
3. **Trivial sheaf shape implies property `UV^∞`** (`isUVInfinity_of_hasTrivialSheafShape`):
   for every locally compact ANR `X` and every compact subset `K ⊆ X` with
   `HasTrivialSheafShape (ULift.{u + 1} K)`, `K` has property `UV^∞` in `X`. This uses no
   external CW-type assumption: combining Hilbert-cube embedding, compact-domain ANE retraction,
   finite-coordinate straight-line homotopy, finite nerve factorization, mounted HTT Proposition
   7.1.6.8 (`nullHomotopic_of_hasTrivialSheafShape_realization`), and the neighborhood upgrade
   (`exists_open_nhds_nullHomotopic`).
4. **Fiberwise trivial sheaf shape implies `UV^∞`-mapping** (`isUVInfinityMap_of_hasTrivialSheafShape_fibre`,
   `isUVInfinityMap_restrictPreimage`): for a proper map `p : C(X, Y)` of locally compact ANRs whose
   fibres have trivial sheaf shape, `p` and every open restriction `p.restrictPreimage U` are
   proper, closed, surjective `UV^∞`-mappings.
5. **Exact source reduction to Haver (1975)** (`cellLikeRestrictionHomotopyEquivalence_of_haver`):
   given `HaverClosedUVInfinityHomotopyEquivalence.{u}`, `CellLikeRestrictionHomotopyEquivalence.{u}`
   holds unconditionally for all (possibly non-separable!) locally compact ANRs, by decomposing each
   open `U ⊆ Y` into its clopen connected components `C`, using that `C` and `p ⁻¹' C` are
   separable locally compact ANRs (`CellLikeANRGeometry`), applying Haver's theorem on each
   component, and pasting via `isHomotopyEquivalence_of_clopen_partition`.
-/

public section

open CategoryTheory Convexity Opposite SSet TopologicalSpace Topology Set
open HigherToposTheory.CellLikeANRGeometry
open HigherToposTheory.CellLikeANRHaver
open scoped Simplicial unitInterval BigOperators

universe u

namespace HigherToposTheory.CellLikeANRSourceReduction

noncomputable section

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Finite-coordinate neighborhoods in the lifted Hilbert cube -/

section HilbertCube

/-- Every compact subset `K` of an open subset `W` of the lifted Hilbert cube `ULift.{u} (ℕ → I)`
admits an `N : ℕ` and an open subset `W₀ ⊆ (Fin N → I)` such that `K` lies in the cylinder over
`W₀` and the entire cylinder over `W₀` is contained in `W`. -/
private theorem exists_fin_open_nhds_hilbertCube
    {K W : Set (ULift.{u} (ℕ → I))} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ (N : ℕ) (W₀ : Set (Fin N → I)), IsOpen W₀ ∧
      (∀ q ∈ K, (fun i : Fin N ↦ q.down i.1) ∈ W₀) ∧
      (∀ q : ULift.{u} (ℕ → I), (fun i : Fin N ↦ q.down i.1) ∈ W₀ → q ∈ W) := by
  let W' : Set (ℕ → I) := ULift.up ⁻¹' W
  have hW' : IsOpen W' := hW.preimage continuous_uliftUp
  have hLocal : ∀ q : K, ∃ (s : Finset ℕ) (O : ℕ → Set I),
      (∀ n ∈ s, IsOpen (O n)) ∧ q.1.down ∈ Set.pi (s : Set ℕ) O ∧
        Set.pi (s : Set ℕ) O ⊆ W' := by
    intro q
    have hmem : q.1.down ∈ W' := hKW q.2
    have hnhds : W' ∈ Filter.pi (fun n ↦ 𝓝 (q.1.down n)) := by
      rw [← nhds_pi]
      exact hW'.mem_nhds hmem
    obtain ⟨s, hs_fin, O, hO_nhds, hsub⟩ := Filter.mem_pi.1 hnhds
    have hOpenSub : ∀ n : ℕ, ∃ U : Set I, IsOpen U ∧ q.1.down n ∈ U ∧ (n ∈ s → U ⊆ O n) := by
      intro n
      by_cases hn : n ∈ s
      · obtain ⟨U, hUO, hUopen, hqU⟩ := mem_nhds_iff.1 (hO_nhds n)
        exact ⟨U, hUopen, hqU, fun _ ↦ hUO⟩
      · exact ⟨Set.univ, isOpen_univ, trivial, fun h ↦ (hn h).elim⟩
    choose U hU_open hqU hUO using hOpenSub
    refine ⟨hs_fin.toFinset, U, fun n _ ↦ hU_open n, fun n _ ↦ hqU n, ?_⟩
    rw [hs_fin.coe_toFinset]
    exact (Set.pi_mono fun n hn ↦ hUO n hn).trans hsub
  choose s O hO_open hqO hO_sub using hLocal
  let cyl : K → Set (ULift.{u} (ℕ → I)) := fun q ↦ ULift.down ⁻¹' Set.pi (s q : Set ℕ) (O q)
  have hcyl_open : ∀ q : K, IsOpen (cyl q) := fun q ↦
    (isOpen_set_pi (s q).finite_toSet (hO_open q)).preimage continuous_uliftDown
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover cyl hcyl_open fun q hq ↦
    Set.mem_iUnion.2 ⟨⟨q, hq⟩, hqO ⟨q, hq⟩⟩
  let N : ℕ := (F.biUnion s).sup id + 1
  have hltN : ∀ q ∈ F, ∀ n ∈ s q, n < N := fun q hq n hn ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨q, hq, hn⟩))
  let piece : K → Set (Fin N → I) := fun q ↦
    ⋂ (n : ℕ) (_ : n ∈ s q), Set.ofPred fun v : Fin N → I ↦ ∀ h : n < N, v ⟨n, h⟩ ∈ O q n
  let W₀ : Set (Fin N → I) := ⋃ q ∈ F, piece q
  have hW₀_open : IsOpen W₀ := by
    refine isOpen_biUnion fun q hq ↦ ?_
    refine isOpen_biInter_finset fun n hn ↦ ?_
    have hlt : n < N := hltN q hq n hn
    have hEq : (Set.ofPred fun v : Fin N → I ↦ ∀ h : n < N, v ⟨n, h⟩ ∈ O q n) =
        (fun v : Fin N → I ↦ v ⟨n, hlt⟩) ⁻¹' O q n := by
      ext v
      exact ⟨fun h ↦ h hlt, fun h _ ↦ h⟩
    rw [hEq]
    exact (hO_open q n hn).preimage (continuous_apply (⟨n, hlt⟩ : Fin N))
  refine ⟨N, W₀, hW₀_open, ?_, ?_⟩
  · intro q hqK
    obtain ⟨q₀, hq₀F, hq_in⟩ := Set.mem_iUnion₂.1 (hF hqK)
    refine Set.mem_iUnion₂.2 ⟨q₀, hq₀F, ?_⟩
    refine Set.mem_iInter₂.2 fun n hn hlt ↦ ?_
    exact hq_in n hn
  · intro q hqW₀
    obtain ⟨q₀, hq₀F, hq_piece⟩ := Set.mem_iUnion₂.1 hqW₀
    have hmem : q.down ∈ Set.pi (s q₀ : Set ℕ) (O q₀) := by
      intro n hn
      have hlt : n < N := hltN q₀ hq₀F n hn
      exact Set.mem_iInter₂.1 hq_piece n hn hlt
    exact hO_sub q₀ hmem

end HilbertCube

/-! ### 2. Finite nerve factorization for compact subsets of open sets in `[0, 1]^N` -/

section FiniteNerve

private def nerveSubcomplex {N m : ℕ} (c : Fin (m + 1) → (Fin N → ℝ))
    (ε : Fin (m + 1) → ℝ) : (Δ[m] : SSet.{u}).Subcomplex where
  obj n := Set.ofPred fun α ↦
    ∃ k : Fin (m + 1), ∀ j : Fin (n.unop.len + 1),
      dist (c ((SSet.stdSimplex.objEquiv α).toOrderHom j)) (c k) < 2 * ε k
  map {n₁ n₂} f α hα := by
    obtain ⟨k, hk⟩ := hα
    refine ⟨k, fun j ↦ ?_⟩
    have hEq : (SSet.stdSimplex.objEquiv ((Δ[m] : SSet.{u}).map f α)).toOrderHom j =
        (SSet.stdSimplex.objEquiv α).toOrderHom (f.unop.toOrderHom j) := rfl
    rw [hEq]
    exact hk (f.unop.toOrderHom j)

private def nervePoints {N m : ℕ} (c : Fin (m + 1) → (Fin N → ℝ))
    (ε : Fin (m + 1) → ℝ) : Set (StdSimplex ℝ (Fin (m + 1))) :=
  {w | ∃ k : Fin (m + 1), ∀ i : Fin (m + 1), 0 < w.weights i → dist (c i) (c k) < 2 * ε k}

private theorem range_nerveSubcomplex {N m : ℕ} (c : Fin (m + 1) → (Fin N → ℝ))
    (ε : Fin (m + 1) → ℝ) :
    Set.range (toTop.map (nerveSubcomplex.{u} c ε).ι) =
      ⦋m⦌.toTopHomeo ⁻¹' nervePoints c ε := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨d, x, w, rfl⟩ := exists_realizationPoint y
    obtain ⟨k, hk⟩ := x.property
    refine ⟨k, fun i hi ↦ ?_⟩
    change 0 < (⦋m⦌.toTopHomeo (toTop.map _ (realizationPoint x w))).weights i at hi
    rw [realizationPoint_naturality] at hi
    change 0 < (⦋m⦌.toTopHomeo (realizationPoint x.val w)).weights i at hi
    rw [realizationPoint_stdSimplex] at hi
    have hmem : i ∈ Set.range (SSet.stdSimplex.objEquiv x.val).toOrderHom := by
      by_contra hnot
      have h0 := Finsupp.mapDomain_of_notMem_range
        (f := (SSet.stdSimplex.objEquiv x.val).toOrderHom) w.weights i hnot
      change (Finsupp.mapDomain (SSet.stdSimplex.objEquiv x.val).toOrderHom w.weights) i > 0 at hi
      linarith
    obtain ⟨j, rfl⟩ := hmem
    exact hk j
  · intro hz
    let w : StdSimplex ℝ (Fin (m + 1)) := ⦋m⦌.toTopHomeo z
    obtain ⟨k, hk⟩ := hz
    let F : Finset (Fin (m + 1)) := w.weights.support
    have hFne : F.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hsum : ∑ i ∈ F, w.weights i = 0 := by rw [hne, Finset.sum_empty]
      have htot : ∑ i ∈ F, w.weights i = 1 := w.total
      linarith
    have hcard_pos : 0 < F.card := Finset.card_pos.2 hFne
    obtain ⟨d, hd⟩ : ∃ d, F.card = d + 1 := Nat.exists_eq_succ_of_ne_zero hcard_pos.ne'
    let e : Fin (d + 1) ≃o F := F.orderIsoOfFin hd
    let φ : Fin (d + 1) →o Fin (m + 1) :=
      ⟨fun j ↦ (e j).1, fun _ _ h ↦ e.monotone h⟩
    have hφ_inj : Function.Injective φ := fun a b h ↦ e.injective (Subtype.ext h)
    have hφ_range : Set.range φ = (F : Set (Fin (m + 1))) := by
      ext i
      constructor
      · rintro ⟨j, rfl⟩; exact (e j).2
      · intro hi; exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩
    let α : (Δ[m] : SSet.{u}) _⦋d⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk φ)
    have hα_mem : α ∈ (nerveSubcomplex.{u} c ε).obj (op ⦋d⦌) := by
      refine ⟨k, fun j ↦ ?_⟩
      have hEq : (SSet.stdSimplex.objEquiv α).toOrderHom j = φ j := by
        simp [α]
      rw [hEq]
      have hjF : φ j ∈ F := (e j).2
      have hne0 : w.weights (φ j) ≠ 0 := Finsupp.mem_support_iff.1 hjF
      exact hk (φ j) (lt_of_le_of_ne (w.nonneg _) hne0.symm)
    let v_supp : Fin (d + 1) →₀ ℝ := Finsupp.onFinset Finset.univ (fun j ↦ w.weights (φ j))
      (fun _ _ ↦ Finset.mem_univ _)
    let v : StdSimplex ℝ (Fin (d + 1)) :=
      { weights := v_supp
        nonneg := fun j ↦ w.nonneg (φ j)
        total := by
          have h1 : v_supp.sum (fun _ r ↦ r) = ∑ j : Fin (d + 1), w.weights (φ j) :=
            Finsupp.sum_fintype v_supp (fun _ r ↦ r) (fun _ ↦ rfl)
          have h2 : ∑ j : Fin (d + 1), w.weights (φ j) = ∑ i ∈ F, w.weights i := by
            refine Finset.sum_bij (fun j _ ↦ φ j) (fun j _ ↦ (e j).2)
              (fun a _ b _ h ↦ hφ_inj h)
              (fun i hi ↦ ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩)
              (fun _ _ ↦ rfl)
          rw [h1, h2]
          exact w.total }
    have hv_map : v.map φ = w := by
      apply StdSimplex.ext
      ext i
      rw [StdSimplex.weights_map]
      by_cases hi : i ∈ F
      · obtain ⟨j, hj⟩ : ∃ j, φ j = i := ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩
        rw [← hj, Finsupp.mapDomain_apply_of_injective hφ_inj]
        rfl
      · have hnot : i ∉ Set.range φ := by rwa [hφ_range]
        rw [Finsupp.mapDomain_of_notMem_range _ _ hnot]
        exact (Finsupp.notMem_support_iff.1 hi).symm
    refine ⟨realizationPoint (⟨α, hα_mem⟩ : (nerveSubcomplex.{u} c ε : SSet.{u}) _⦋d⦌) v,
      ⦋m⦌.toTopHomeo.injective ?_⟩
    rw [realizationPoint_naturality]
    change ⦋m⦌.toTopHomeo (realizationPoint α v) = w
    rw [realizationPoint_stdSimplex]
    have hEq : (SSet.stdSimplex.objEquiv α).toOrderHom = φ := by simp [α]
    rw [hEq]
    exact hv_map

private def nerveHomeo {N m : ℕ} (c : Fin (m + 1) → (Fin N → ℝ))
    (ε : Fin (m + 1) → ℝ) :
    |(nerveSubcomplex.{u} c ε : SSet.{u})| ≃ₜ nervePoints c ε := by
  let S := nerveSubcomplex.{u} c ε
  let h := ⦋m⦌.toTopHomeo.{u}
  let f : |(S : SSet.{u})| → nervePoints c ε :=
    fun z ↦ ⟨h (toTop.map S.ι z), by
      change toTop.map S.ι z ∈ h ⁻¹' nervePoints c ε
      rw [← range_nerveSubcomplex]
      exact ⟨z, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b he ↦ RealizedBooleanCube.injective_realization S.ι
      (h.injective (congrArg Subtype.val he)), ?_⟩
    intro y
    have hy : h.symm y.1 ∈ Set.range (toTop.map S.ι) := by
      rw [range_nerveSubcomplex]
      change h (h.symm y.1) ∈ nervePoints c ε
      rw [h.apply_symm_apply]
      exact y.2
    obtain ⟨z, hz⟩ := hy
    exact ⟨z, Subtype.ext ((congrArg h hz).trans (h.apply_symm_apply y.1))⟩
  have : CompactSpace |(S : SSet.{u})| := compactSpace_realization (S : SSet.{u})
  have : T2Space (StdSimplex ℝ (Fin (m + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 1))).t2Space
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((h.continuous.comp (toTop.map S.ι).hom.continuous).subtype_mk _)

/-- **Finite nerve factorization in `[0, 1]^N`.** For every nonempty compact subset `K₀` of an open
subset `W₀ ⊆ (Fin N → I)`, there exist a finite simplicial set `S : SSet.{u}` and continuous maps
`a : C(K₀, |S|)` and `b : C(|S|, W₀)` such that `b.comp a` is homotopic in `W₀` to the inclusion
`K₀ ↪ W₀`. -/
private theorem exists_simplicial_factorization_of_compact_in_open_cube
    {N : ℕ} {K₀ W₀ : Set (Fin N → I)} (hK₀_comp : IsCompact K₀) (hK₀_ne : K₀.Nonempty)
    (hW₀_open : IsOpen W₀) (hKW : K₀ ⊆ W₀) :
    ∃ (S : SSet.{u}) (a : C(K₀, |S|)) (b : C(|S|, W₀)),
      (b.comp a).Homotopic
        ⟨fun x : K₀ ↦ ⟨x.1, hKW x.2⟩, continuous_subtype_val.subtype_mk _⟩ := by
  let coeR : (Fin N → I) → (Fin N → ℝ) := fun x j ↦ (x j : ℝ)
  have hcoeR_emb : IsEmbedding coeR := by
    have h1 : IsEmbedding (fun x : Fin N → I ↦ fun j ↦ (x j : ℝ)) :=
      IsEmbedding.piMap fun _ ↦ IsEmbedding.subtypeVal
    exact h1
  obtain ⟨O_R, hOR_open, hOR_pre⟩ := isOpen_induced_iff.1 (hcoeR_emb.eq_induced ▸ hW₀_open)
  have hBall : ∀ x : K₀, ∃ ε : ℝ, 0 < ε ∧ Metric.ball (coeR x.1) (2 * ε) ⊆ O_R := by
    intro x
    have hxO : coeR x.1 ∈ O_R := by
      have hxW : x.1 ∈ coeR ⁻¹' O_R := hOR_pre.symm ▸ hKW x.2
      exact hxW
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hOR_open (coeR x.1) hxO
    exact ⟨r / 2, half_pos hr, by simpa [mul_div_cancel₀ r two_ne_zero] using hball⟩
  choose ε₀ hε₀_pos hε₀_ball using hBall
  let B₀ : K₀ → Set (Fin N → I) := fun x ↦ coeR ⁻¹' Metric.ball (coeR x.1) (ε₀ x)
  have hB₀_open : ∀ x : K₀, IsOpen (B₀ x) := fun x ↦
    Metric.isOpen_ball.preimage hcoeR_emb.continuous
  obtain ⟨F, hF⟩ := hK₀_comp.elim_finite_subcover B₀ hB₀_open fun x hx ↦
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hε₀_pos ⟨x, hx⟩)⟩
  have hFne : F.Nonempty := by
    obtain ⟨x, hx⟩ := hK₀_ne
    obtain ⟨x₀, hx₀F, -⟩ := Set.mem_iUnion₂.1 (hF hx)
    exact ⟨x₀, hx₀F⟩
  obtain ⟨m, hm⟩ : ∃ m, F.card = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 hFne).ne'
  let eF : Fin (m + 1) ≃ F := (F.equivFinOfCardEq hm).symm
  let c : Fin (m + 1) → (Fin N → ℝ) := fun i ↦ coeR (eF i).1.1
  let ε : Fin (m + 1) → ℝ := fun i ↦ ε₀ (eF i).1
  have hε_pos : ∀ i, 0 < ε i := fun i ↦ hε₀_pos (eF i).1
  have hc_I : ∀ i j, c i j ∈ I := fun i j ↦ ((eF i).1.1 j).2
  have hc_ball : ∀ i, Metric.ball (c i) (2 * ε i) ⊆ O_R := fun i ↦ hε₀_ball (eF i).1
  have hCover : ∀ x : K₀, ∃ i : Fin (m + 1), dist (coeR x.1) (c i) < ε i := fun x ↦ by
    obtain ⟨x₀, hx₀F, hxB⟩ := Set.mem_iUnion₂.1 (hF x.2)
    refine ⟨eF.symm ⟨x₀, hx₀F⟩, ?_⟩
    have heq : eF (eF.symm ⟨x₀, hx₀F⟩) = ⟨x₀, hx₀F⟩ := eF.apply_symm_apply _
    have hxB' : dist (coeR x.1) (coeR x₀.1) < ε₀ x₀ := hxB
    simpa [c, ε, heq] using hxB'
  -- Define the affine map `g : nervePoints c ε → W₀`.
  let gR : StdSimplex ℝ (Fin (m + 1)) → (Fin N → ℝ) :=
    fun w j ↦ ∑ i : Fin (m + 1), w.weights i * c i j
  have hgR_cont : Continuous gR :=
    continuous_pi fun j ↦ continuous_finset_sum_real _ _ fun i _ ↦
      (StdSimplex.continuous_weights_apply ℝ i).mul continuous_const
  have hgR_I : ∀ w j, gR w j ∈ I := by
    intro w j
    have htot : ∑ i : Fin (m + 1), w.weights i = 1 :=
      (Finsupp.sum_fintype w.weights (fun _ r ↦ r) (fun _ ↦ rfl)).symm.trans w.total
    constructor
    · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (w.nonneg i) (hc_I i j).1
    · calc ∑ i : Fin (m + 1), w.weights i * c i j
        _ ≤ ∑ i : Fin (m + 1), w.weights i * 1 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hc_I i j).2 (w.nonneg i)
        _ = ∑ i : Fin (m + 1), w.weights i := by simp
        _ = 1 := htot
  have hgR_dist : ∀ (w : StdSimplex ℝ (Fin (m + 1))) (k : Fin (m + 1)),
      (∀ i, 0 < w.weights i → dist (c i) (c k) < 2 * ε k) →
      dist (gR w) (c k) < 2 * ε k := by
    intro w k hk
    have htot : ∑ i : Fin (m + 1), w.weights i = 1 :=
      (Finsupp.sum_fintype w.weights (fun _ r ↦ r) (fun _ ↦ rfl)).symm.trans w.total
    rw [dist_pi_lt_iff (by linarith [hε_pos k])]
    intro j
    have hsub : gR w j - c k j = ∑ i : Fin (m + 1), w.weights i * (c i j - c k j) := by
      calc gR w j - c k j
        _ = (∑ i : Fin (m + 1), w.weights i * c i j) - (∑ i : Fin (m + 1), w.weights i) * c k j := by
            dsimp only [gR]; rw [htot, one_mul]
        _ = ∑ i : Fin (m + 1), w.weights i * (c i j - c k j) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
    rw [Real.dist_eq, hsub]
    calc |∑ i : Fin (m + 1), w.weights i * (c i j - c k j)|
      _ ≤ ∑ i : Fin (m + 1), |w.weights i * (c i j - c k j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin (m + 1), w.weights i * |c i j - c k j| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (w.nonneg i)]
      _ < ∑ i : Fin (m + 1), w.weights i * (2 * ε k) := by
          have hex : ∃ i : Fin (m + 1), 0 < w.weights i := by
            by_contra hall
            push Not at hall
            have h0 : ∑ i : Fin (m + 1), w.weights i = 0 :=
              Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (w.nonneg i)
            linarith
          refine Finset.sum_lt_sum (fun i _ ↦ ?_) ?_
          · by_cases hi : 0 < w.weights i
            · have hdi : |c i j - c k j| < 2 * ε k := by
                have := (dist_pi_lt_iff (by linarith [hε_pos k])).1 (hk i hi) j
                rwa [Real.dist_eq] at this
              exact mul_le_mul_of_nonneg_left hdi.le (w.nonneg i)
            · have h0 : w.weights i = 0 := le_antisymm (not_lt.1 hi) (w.nonneg i)
              rw [h0, zero_mul, zero_mul]
          · obtain ⟨i₀, hi₀⟩ := hex
            refine ⟨i₀, Finset.mem_univ _, ?_⟩
            have hdi : |c i₀ j - c k j| < 2 * ε k := by
              have := (dist_pi_lt_iff (by linarith [hε_pos k])).1 (hk i₀ hi₀) j
              rwa [Real.dist_eq] at this
            exact mul_lt_mul_of_pos_left hdi hi₀
      _ = 2 * ε k := by rw [← Finset.sum_mul, htot, one_mul]
  let gI : nervePoints c ε → W₀ := fun w ↦
    ⟨fun j ↦ ⟨gR w.1 j, hgR_I w.1 j⟩, by
      rw [← hOR_pre]
      obtain ⟨k, hk⟩ := w.2
      exact hc_ball k (hgR_dist w.1 k hk)⟩
  have hgI_cont : Continuous gI := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun j ↦
      ((continuous_apply j).comp (hgR_cont.comp continuous_subtype_val)).subtype_mk _
  -- Partition of unity `ψ : K₀ → nervePoints c ε`.
  let bump : Fin (m + 1) → K₀ → ℝ := fun i x ↦ max 0 (ε i - dist (coeR x.1) (c i))
  have hbump_cont : ∀ i, Continuous (bump i) := fun i ↦
    continuous_const.max (continuous_const.sub
      ((hcoeR_emb.continuous.comp continuous_subtype_val).dist continuous_const))
  have hbump_nonneg : ∀ i x, 0 ≤ bump i x := fun i x ↦ le_max_left _ _
  have hbump_pos_iff : ∀ i x, 0 < bump i x ↔ dist (coeR x.1) (c i) < ε i := fun i x ↦ by
    simp [bump, sub_pos]
  let denom : K₀ → ℝ := fun x ↦ ∑ i : Fin (m + 1), bump i x
  have hdenom_cont : Continuous denom := continuous_finset_sum_real _ _ fun i _ ↦ hbump_cont i
  have hdenom_pos : ∀ x : K₀, 0 < denom x := fun x ↦ by
    obtain ⟨i₀, hi₀⟩ := hCover x
    exact Finset.sum_pos' (fun i _ ↦ hbump_nonneg i x)
      ⟨i₀, Finset.mem_univ _, (hbump_pos_iff i₀ x).2 hi₀⟩
  let wMap : K₀ → StdSimplex ℝ (Fin (m + 1)) := fun x ↦
    { weights := Finsupp.onFinset Finset.univ (fun i ↦ bump i x / denom x)
        (fun _ _ ↦ Finset.mem_univ _)
      nonneg := fun i ↦ div_nonneg (hbump_nonneg i x) (hdenom_pos x).le
      total := by
        rw [Finsupp.sum_fintype _ (fun _ r ↦ r) (fun _ ↦ rfl)]
        change ∑ i : Fin (m + 1), bump i x / denom x = 1
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul]
        exact mul_inv_cancel₀ (hdenom_pos x).ne' }
  have hwMap_cont : Continuous wMap := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 1))).continuous_iff]
    exact continuous_pi fun i ↦ (hbump_cont i).div hdenom_cont (fun x ↦ (hdenom_pos x).ne')
  have hwMap_ball : ∀ x : K₀, ∃ k : Fin (m + 1),
      dist (coeR x.1) (c k) < 2 * ε k ∧
      ∀ i : Fin (m + 1), 0 < (wMap x).weights i → dist (c i) (c k) < 2 * ε k := by
    intro x
    let Sx : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ dist (coeR x.1) (c i) < ε i
    have hSx_ne : Sx.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := hCover x
      exact ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩
    obtain ⟨k, hkSx, hkmax⟩ := Sx.exists_max_image ε hSx_ne
    have hkx : dist (coeR x.1) (c k) < ε k := (Finset.mem_filter.1 hkSx).2
    refine ⟨k, by linarith [hε_pos k], fun i hi ↦ ?_⟩
    have hbi : 0 < bump i x := by
      change 0 < bump i x / denom x at hi
      exact (div_pos_iff_of_pos_right (hdenom_pos x)).1 hi
    have hix : dist (coeR x.1) (c i) < ε i := (hbump_pos_iff i x).1 hbi
    have hiSx : i ∈ Sx := Finset.mem_filter.2 ⟨Finset.mem_univ _, hix⟩
    have hεik : ε i ≤ ε k := hkmax i hiSx
    have htri := dist_triangle (c i) (coeR x.1) (c k)
    rw [dist_comm (c i) (coeR x.1)] at htri
    linarith
  let ψ : C(K₀, nervePoints c ε) :=
    ⟨fun x ↦ ⟨wMap x, let ⟨k, _, hk⟩ := hwMap_ball x; ⟨k, hk⟩⟩, hwMap_cont.subtype_mk _⟩
  let S := nerveSubcomplex.{u} c ε
  let hNerve := nerveHomeo.{u} c ε
  let a : C(K₀, |(S : SSet.{u})|) := (hNerve.symm : C(nervePoints c ε, _)).comp ψ
  let b : C(|(S : SSet.{u})|, W₀) :=
    (⟨gI, hgI_cont⟩ : C(nervePoints c ε, W₀)).comp (hNerve : C(_, nervePoints c ε))
  refine ⟨(S : SSet.{u}), a, b, ⟨{
    toFun := fun p ↦
      ⟨fun j ↦ ⟨(1 - (p.1 : ℝ)) * gR (wMap p.2) j + (p.1 : ℝ) * coeR p.2.1 j, by
        have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
        have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
        have hg0 : 0 ≤ gR (wMap p.2) j := (hgR_I (wMap p.2) j).1
        have hg1 : gR (wMap p.2) j ≤ 1 := (hgR_I (wMap p.2) j).2
        have hx0 : 0 ≤ coeR p.2.1 j := (p.2.1 j).2.1
        have hx1 : coeR p.2.1 j ≤ 1 := (p.2.1 j).2.2
        constructor <;> nlinarith⟩, by
        rw [← hOR_pre]
        obtain ⟨k, hxk, hwk⟩ := hwMap_ball p.2
        have hgk : dist (gR (wMap p.2)) (c k) < 2 * ε k := hgR_dist (wMap p.2) k hwk
        refine hc_ball k ?_
        rw [Metric.mem_ball, dist_pi_lt_iff (by linarith [hε_pos k])]
        intro j
        have hdg : abs (gR (wMap p.2) j - c k j) < 2 * ε k := by
          have := (dist_pi_lt_iff (by linarith [hε_pos k])).1 hgk j
          rwa [Real.dist_eq] at this
        have hdx : abs (coeR p.2.1 j - c k j) < 2 * ε k := by
          have := (dist_pi_lt_iff (by linarith [hε_pos k])).1 hxk j
          rwa [Real.dist_eq] at this
        change abs ((1 - (p.1 : ℝ)) * gR (wMap p.2) j + (p.1 : ℝ) * coeR p.2.1 j - c k j) < 2 * ε k
        have hEq : (1 - (p.1 : ℝ)) * gR (wMap p.2) j + (p.1 : ℝ) * coeR p.2.1 j - c k j =
            (1 - (p.1 : ℝ)) * (gR (wMap p.2) j - c k j) + (p.1 : ℝ) * (coeR p.2.1 j - c k j) := by
          ring
        rw [hEq]
        have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
        have ht1 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.2 p.1.2.2
        calc abs ((1 - (p.1 : ℝ)) * (gR (wMap p.2) j - c k j) + (p.1 : ℝ) * (coeR p.2.1 j - c k j))
          _ ≤ abs ((1 - (p.1 : ℝ)) * (gR (wMap p.2) j - c k j)) +
              abs ((p.1 : ℝ) * (coeR p.2.1 j - c k j)) := abs_add_le _ _
          _ = (1 - (p.1 : ℝ)) * abs (gR (wMap p.2) j - c k j) +
              (p.1 : ℝ) * abs (coeR p.2.1 j - c k j) := by
              rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0]
          _ < (1 - (p.1 : ℝ)) * (2 * ε k) + (p.1 : ℝ) * (2 * ε k) := by
              by_cases ht : (p.1 : ℝ) = 0
              · rw [ht]; linarith
              · have ht_pos : 0 < (p.1 : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
                have h1 : (1 - (p.1 : ℝ)) * abs (gR (wMap p.2) j - c k j) ≤
                    (1 - (p.1 : ℝ)) * (2 * ε k) := mul_le_mul_of_nonneg_left hdg.le ht1
                have h2 : (p.1 : ℝ) * abs (coeR p.2.1 j - c k j) < (p.1 : ℝ) * (2 * ε k) :=
                  mul_lt_mul_of_pos_left hdx ht_pos
                linarith
          _ = 2 * ε k := by ring⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_pi fun j ↦ Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_apply j).comp (hgR_cont.comp (hwMap_cont.comp continuous_snd)))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            ((continuous_apply j).comp (hcoeR_emb.continuous.comp
              (continuous_subtype_val.comp continuous_snd))))) _
    map_zero_left := fun x ↦ by
      apply Subtype.ext
      funext j
      apply Subtype.ext
      change (1 - (0 : ℝ)) * gR (wMap x) j + (0 : ℝ) * coeR x.1 j =
        gR (hNerve (hNerve.symm (ψ x))).1 j
      rw [hNerve.apply_symm_apply]
      change (1 - (0 : ℝ)) * gR (wMap x) j + (0 : ℝ) * coeR x.1 j = gR (wMap x) j
      ring
    map_one_left := fun x ↦ by
      apply Subtype.ext
      funext j
      apply Subtype.ext
      change (1 - (1 : ℝ)) * gR (wMap x) j + (1 : ℝ) * coeR x.1 j = (x.1 j : ℝ)
      simp [coeR] }⟩⟩

end FiniteNerve

/-! ### 3. Trivial sheaf shape implies property `UV^∞` in locally compact ANRs -/

section TrivialShapeToUVInfinity

/-- **Trivial sheaf shape implies property `UV^∞` in locally compact ANRs.**
Let `X` be a locally compact absolute neighborhood retract and let `K ⊆ X` be a compact subset
whose sheaf topos has trivial shape (`HasTrivialSheafShape (ULift.{u + 1} K)`). Then `K` has
property `UV^∞` in `X`: `K` is nonempty and every open neighborhood `U` of `K` contains an open
neighborhood `V` of `K` whose inclusion `V ↪ U` is null-homotopic in `U`. -/
theorem isUVInfinity_of_hasTrivialSheafShape {X : Type u} [TopologicalSpace X]
    [LocallyCompactSpace X] (hX : IsAbsoluteNeighborhoodRetract X)
    {K : Set X} (hK : IsCompact K) (hShape : HasTrivialSheafShape (ULift.{u + 1} K)) :
    IsUVInfinity K := by
  have : MetrizableSpace X := hX.metrizableSpace
  have : T2Space X := hX.t2Space
  have hKne : K.Nonempty := by
    obtain ⟨⟨⟨k, hk⟩⟩⟩ := hShape.nonempty
    exact ⟨k, hk⟩
  refine ⟨hKne, fun U hU hKU ↦ ?_⟩
  -- Step 1: Compact neighborhood `L` of `K` inside `U`, embedded closedly into `Q = ULift (ℕ → I)`.
  obtain ⟨L, hL_comp, hKL_int, hLU⟩ := exists_compact_between hK hU hKU
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL_comp
  have : MetrizableSpace L := IsEmbedding.subtypeVal.metrizableSpace
  obtain ⟨j, hj⟩ := exists_isClosedEmbedding_hilbertCube L
  let Q := ULift.{u} (ℕ → I)
  have : CompactSpace Q := Homeomorph.ulift.symm.compactSpace
  have : MetrizableSpace Q := Homeomorph.ulift.isEmbedding.metrizableSpace
  -- Step 2: Retract an open neighborhood `W ⊆ Q` of `j(L)` onto `X`, then shrink to `W' = r⁻¹(U)`.
  let eL := hj.isEmbedding.toHomeomorph
  let F : C(Set.range j, X) := (⟨Subtype.val, continuous_subtype_val⟩ : C(L, X)).comp eL.symm
  obtain ⟨W, hW_open, hW_range, r, hr⟩ :=
    exists_extension_of_isClosed_compact hX hj.isClosed_range F
  have hr_j : ∀ (l : L) (hl : j l ∈ W), r ⟨j l, hl⟩ = l.1 := fun l hl ↦ by
    have h1 := hr (j l) ⟨l, rfl⟩ hl
    change r ⟨j l, hl⟩ = (eL.symm (eL l)).1 at h1
    rwa [eL.symm_apply_apply] at h1
  let W' : Set Q := {q | ∃ hq : q ∈ W, r ⟨q, hq⟩ ∈ U}
  have hW'_open : IsOpen W' := by
    have hEq : W' = Subtype.val '' (r ⁻¹' U) := by
      ext q
      constructor
      · rintro ⟨hq, hrq⟩; exact ⟨⟨q, hq⟩, hrq, rfl⟩
      · rintro ⟨⟨q, hq⟩, hrq, rfl⟩; exact ⟨hq, hrq⟩
    rw [hEq]
    exact hW_open.isOpenMap_subtype_val _ (hU.preimage r.continuous)
  let K_L : Set L := Subtype.val ⁻¹' K
  have hKL_comp : IsCompact K_L := (hK.isClosed.preimage continuous_subtype_val).isCompact
  let K_Q : Set Q := j '' K_L
  have hKQ_comp : IsCompact K_Q := hKL_comp.image hj.continuous
  have hKQ_sub : K_Q ⊆ W' := by
    rintro _ ⟨l, hl, rfl⟩
    have hmemW : j l ∈ W := hW_range ⟨l, rfl⟩
    refine ⟨hmemW, ?_⟩
    rw [hr_j l hmemW]
    exact hKU hl
  -- Step 3: Finite-coordinate open neighborhood `W₀ ⊆ (Fin N → I)` and straight-line homotopy.
  obtain ⟨N, W₀, hW₀_open, hKQ_W₀, hW₀_W'⟩ :=
    exists_fin_open_nhds_hilbertCube hKQ_comp hW'_open hKQ_sub
  let π : Q → (Fin N → I) := fun q i ↦ q.down i.1
  have hπ_cont : Continuous π :=
    continuous_pi fun i ↦ (continuous_apply i.1).comp continuous_uliftDown
  let padN : (Fin N → I) → Q := fun v ↦
    ULift.up fun n ↦ if h : n < N then v ⟨n, h⟩ else 0
  have hpadN_cont : Continuous padN :=
    continuous_uliftUp.comp (continuous_pi fun n ↦ by
      by_cases h : n < N
      · simpa [dite_eq_left h] using continuous_apply (⟨n, h⟩ : Fin N)
      · simpa [dite_eq_right h] using continuous_const)
  have hπpadN : ∀ v : Fin N → I, π (padN v) = v := fun v ↦ by
    funext i; simp [π, padN, i.2]
  have hpadN_W' : ∀ v ∈ W₀, padN v ∈ W' := fun v hv ↦
    hW₀_W' (padN v) (by change π (padN v) ∈ W₀; rwa [hπpadN v])
  let K₀ : Set (Fin N → I) := π '' K_Q
  have hK₀_comp : IsCompact K₀ := hKQ_comp.image hπ_cont
  have hK₀_ne : K₀.Nonempty := by
    obtain ⟨k, hk⟩ := hKne
    exact ⟨π (j ⟨k, interior_subset (hKL_int hk)⟩),
      ⟨j ⟨k, interior_subset (hKL_int hk)⟩, ⟨⟨k, interior_subset (hKL_int hk)⟩, hk, rfl⟩, rfl⟩⟩
  have hK₀_sub : K₀ ⊆ W₀ := by
    rintro _ ⟨q, hq, rfl⟩
    exact hKQ_W₀ q hq
  -- Step 4: Factor `K₀ ↪ W₀` up to homotopy through a finite simplicial realization `|S|`.
  obtain ⟨S, a, b, hba⟩ :=
    exists_simplicial_factorization_of_compact_in_open_cube.{u} hK₀_comp hK₀_ne hW₀_open hK₀_sub
  -- Compose `K → K₀ → |S|` and `|S| → W₀ → U`.
  let toK₀ : C(K, K₀) :=
    ⟨fun k ↦ ⟨π (j ⟨k.1, interior_subset (hKL_int k.2)⟩),
      ⟨j ⟨k.1, interior_subset (hKL_int k.2)⟩,
        ⟨⟨k.1, interior_subset (hKL_int k.2)⟩, k.2, rfl⟩, rfl⟩⟩,
      (hπ_cont.comp (hj.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _⟩
  let fromW₀ : C(W₀, U) :=
    ⟨fun v ↦ ⟨r ⟨padN v.1, (hpadN_W' v.1 v.2).1⟩, (hpadN_W' v.1 v.2).2⟩,
      (r.continuous.comp ((hpadN_cont.comp continuous_subtype_val).subtype_mk _)).subtype_mk _⟩
  let inclKU : C(K, U) := ⟨fun k ↦ ⟨k.1, hKU k.2⟩, continuous_subtype_val.subtype_mk _⟩
  -- Straight-line homotopy in `W'` from `inclKU` to `fromW₀ ∘ incl(K₀ ↪ W₀) ∘ toK₀`.
  let inclK₀W₀ : C(K₀, W₀) := ⟨fun x ↦ ⟨x.1, hK₀_sub x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hLine : inclKU.Homotopic (fromW₀.comp (inclK₀W₀.comp toK₀)) := by
    let γ : I × K → Q := fun p ↦
      ULift.up fun n ↦
        if h : n < N then (j ⟨p.2.1, interior_subset (hKL_int p.2.2)⟩).down n
        else ⟨(1 - (p.1 : ℝ)) * ((j ⟨p.2.1, interior_subset (hKL_int p.2.2)⟩).down n : ℝ),
          unitInterval.mul_mem ⟨sub_nonneg.2 p.1.2.2, sub_le_self 1 p.1.2.1⟩
            ((j ⟨p.2.1, interior_subset (hKL_int p.2.2)⟩).down n).2⟩
    have hγ_cont : Continuous γ :=
      continuous_uliftUp.comp (continuous_pi fun n ↦ by
        by_cases h : n < N
        · have hEq : (fun p : I × K ↦ if h' : n < N then
              (j ⟨p.2.1, interior_subset (hKL_int p.2.2)⟩).down n
              else ⟨(1 - (p.1 : ℝ)) * ((j ⟨p.2.1, interior_subset (hKL_int p.2.2)⟩).down n : ℝ),
                unitInterval.mul_mem ⟨sub_nonneg.2 p.1.2.2, sub_le_self 1 p.1.2.1⟩
                  ((j ⟨p.2.1, interior_subset (hKL_int p.2.2)⟩).down n).2⟩) =
              fun p : I × K ↦ (j ⟨p.2.1, interior_subset (hKL_int p.2.2)⟩).down n := by
            funext p; exact dite_eq_left h
          rw [hEq]
          exact ((continuous_apply n).comp continuous_uliftDown).comp
            (hj.continuous.comp ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
        · have hEq : (fun p : I × K ↦ if h' : n < N then
              (j ⟨p.2.1, interior_subset (hKL_int p.2.2)⟩).down n
              else ⟨(1 - (p.1 : ℝ)) * ((j ⟨p.2.1, interior_subset (hKL_int p.2.2)⟩).down n : ℝ),
                unitInterval.mul_mem ⟨sub_nonneg.2 p.1.2.2, sub_le_self 1 p.1.2.1⟩
                  ((j ⟨p.2.1, interior_subset (hKL_int p.2.2)⟩).down n).2⟩) =
              fun p : I × K ↦
                ⟨(1 - (p.1 : ℝ)) * ((j ⟨p.2.1, interior_subset (hKL_int p.2.2)⟩).down n : ℝ),
                  unitInterval.mul_mem ⟨sub_nonneg.2 p.1.2.2, sub_le_self 1 p.1.2.1⟩
                    ((j ⟨p.2.1, interior_subset (hKL_int p.2.2)⟩).down n).2⟩ := by
            funext p; exact dite_eq_right h
          rw [hEq]
          exact Continuous.subtype_mk
            ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              (continuous_subtype_val.comp (((continuous_apply n).comp continuous_uliftDown).comp
                (hj.continuous.comp ((continuous_subtype_val.comp continuous_snd).subtype_mk _))))) _)
    have hγ_W' : ∀ p : I × K, γ p ∈ W' := fun p ↦ by
      refine hW₀_W' (γ p) ?_
      have hEq : π (γ p) = (toK₀ p.2).1 := by
        funext i; simp [π, γ, toK₀, i.2]
      change π (γ p) ∈ W₀
      rw [hEq]
      exact hK₀_sub (toK₀ p.2).2
    refine ⟨{
      toFun := fun p ↦ ⟨r ⟨γ p, (hγ_W' p).1⟩, (hγ_W' p).2⟩
      continuous_toFun := (r.continuous.comp (hγ_cont.subtype_mk _)).subtype_mk _
      map_zero_left := fun k ↦ by
        apply Subtype.ext
        have hγ0 : γ (0, k) = j ⟨k.1, interior_subset (hKL_int k.2)⟩ := by
          apply ULift.ext; funext n
          dsimp only [γ]
          split_ifs with h
          · rfl
          · apply Subtype.ext; simp
        change r ⟨γ (0, k), (hγ_W' (0, k)).1⟩ = k.1
        have hsub : (⟨γ (0, k), (hγ_W' (0, k)).1⟩ : W) =
            ⟨j ⟨k.1, interior_subset (hKL_int k.2)⟩, hγ0 ▸ (hγ_W' (0, k)).1⟩ := Subtype.ext hγ0
        rw [hsub, hr_j]
      map_one_left := fun k ↦ by
        apply Subtype.ext
        have hγ1 : γ (1, k) = padN (toK₀ k).1 := by
          apply ULift.ext; funext n
          dsimp only [γ, padN, toK₀, π]
          split_ifs with h
          · rfl
          · apply Subtype.ext; simp
        change r ⟨γ (1, k), (hγ_W' (1, k)).1⟩ = r ⟨padN (toK₀ k).1, _⟩
        exact congrArg r (Subtype.ext hγ1) }⟩
  -- Step 5: `a.comp toK₀ : C(K, |S|)` is null-homotopic by mounted HTT Proposition 7.1.6.8!
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : MetrizableSpace K := IsEmbedding.subtypeVal.metrizableSpace
  have : ParacompactSpace K := by let := metrizableSpaceMetric K; infer_instance
  obtain ⟨s₀, hs₀⟩ := nullHomotopic_of_hasTrivialSheafShape_realization hShape S (a.comp toK₀)
  have hNullKU : inclKU.Homotopic (ContinuousMap.const K (fromW₀ (b s₀))) := by
    have h1 : (fromW₀.comp (inclK₀W₀.comp toK₀)).Homotopic
        (fromW₀.comp ((b.comp a).comp toK₀)) :=
      (ContinuousMap.Homotopic.refl fromW₀).comp
        (hba.symm.comp (ContinuousMap.Homotopic.refl toK₀))
    have h2 : (fromW₀.comp ((b.comp a).comp toK₀)).Homotopic
        (ContinuousMap.const K (fromW₀ (b s₀))) := by
      have hassoc : fromW₀.comp ((b.comp a).comp toK₀) = (fromW₀.comp b).comp (a.comp toK₀) := rfl
      have hconst : (fromW₀.comp b).comp (ContinuousMap.const K s₀) =
          ContinuousMap.const K (fromW₀ (b s₀)) := by ext k; rfl
      rw [hassoc, ← hconst]
      exact (ContinuousMap.Homotopic.refl (fromW₀.comp b)).comp hs₀
    exact hLine.trans (h1.trans h2)
  -- Step 6: Upgrade null-homotopic `K ↪ U` to `V ↪ U` via compact-domain ANE + tube lemma.
  obtain ⟨V, hV_open, hKV, hVU, hNullVU⟩ :=
    exists_open_nhds_nullHomotopic hX hK hU hKU hNullKU
  exact ⟨V, hV_open, hKV, hVU, ⟨fromW₀ (b s₀), hNullVU⟩⟩

/-- Every proper map of locally compact ANRs whose fibres have trivial sheaf shape is a `UV^∞`-map. -/
theorem isUVInfinityMap_of_hasTrivialSheafShape_fibre {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [LocallyCompactSpace X] (hX : IsAbsoluteNeighborhoodRetract X)
    {p : C(X, Y)} (hp : IsProperMap p)
    (hFib : ∀ y : Y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y}))) :
    IsUVInfinityMap p := by
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨⟨⟨x, hx⟩⟩⟩ := (hFib y).nonempty
    exact ⟨x, hx⟩
  · exact isUVInfinity_of_hasTrivialSheafShape hX (hp.isCompact_preimage isCompact_singleton) (hFib y)

/-- Properness passes to open restrictions `p.restrictPreimage U : p ⁻¹' U ⟶ U`. -/
theorem isProperMap_restrictPreimage {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {p : C(X, Y)} (hp : IsProperMap p) (U : Opens Y) :
    IsProperMap (p.restrictPreimage U) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨(p.restrictPreimage U).continuous, ?_, ?_⟩
  · intro F hF
    obtain ⟨F', hF'_closed, rfl⟩ := isClosed_induced_iff.1 hF
    have hEq : (p.restrictPreimage U) '' (Subtype.val ⁻¹' F') =
        Subtype.val ⁻¹' (p '' F') := by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨⟨x, hxU⟩, hxF', hxy⟩
        exact ⟨x, hxF', congrArg Subtype.val hxy⟩
      · rintro ⟨x, hxF', rfl⟩
        exact ⟨⟨x, hy⟩, hxF', rfl⟩
    rw [hEq]
    exact (hp.isClosedMap F' hF'_closed).preimage continuous_subtype_val
  · intro ⟨y, hy⟩
    have hComp : IsCompact (p ⁻¹' {y}) := hp.isCompact_preimage isCompact_singleton
    let e : (p ⁻¹' {y}) → (p.restrictPreimage U ⁻¹' {⟨y, hy⟩} : Set (p ⁻¹' (U : Set Y))) :=
      fun x ↦ ⟨⟨x.1, show p x.1 ∈ U from x.2.symm ▸ hy⟩, Subtype.ext x.2⟩
    have he_cont : Continuous e := by
      refine Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
    have hRange : (Subtype.val ∘ e) '' (Set.univ : Set (p ⁻¹' {y})) =
        p.restrictPreimage U ⁻¹' {⟨y, hy⟩} := by
      ext ⟨x, hxU⟩
      constructor
      · rintro ⟨⟨z, hz⟩, -, hzx⟩
        have hz' : z = x := congrArg Subtype.val hzx
        subst hz'
        exact Subtype.ext hz
      · intro hpx
        exact ⟨⟨x, congrArg Subtype.val hpx⟩, trivial, Subtype.ext rfl⟩
    have : CompactSpace (p ⁻¹' {y}) := isCompact_iff_compactSpace.1 hComp
    rw [← hRange]
    exact isCompact_univ.image (continuous_subtype_val.comp he_cont)

/-- The fibre of `p.restrictPreimage U` over `y : U` is homeomorphic to `p ⁻¹' {y.1}`, hence
preserves `HasTrivialSheafShape`. -/
theorem hasTrivialSheafShape_fibre_restrictPreimage {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (p : C(X, Y)) (U : Opens Y) (y : U)
    (hFib : HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y.1}))) :
    HasTrivialSheafShape (ULift.{u + 1} (p.restrictPreimage U ⁻¹' {y})) := by
  let e : (p.restrictPreimage U ⁻¹' {y}) ≃ₜ (p ⁻¹' {y.1}) :=
    { toFun := fun x ↦ ⟨x.1.1, congrArg Subtype.val x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, show p x.1 ∈ U from x.2.symm ▸ y.2⟩, Subtype.ext x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact (CellLikeFiberVsToposComparison.isToposCellLikeMap_of_homeomorph e).hasTrivialSheafShape_iff.2
    hFib

end TrivialShapeToUVInfinity

/-! ### 4. Complete source reduction of `CellLikeRestrictionHomotopyEquivalence` to Haver (1975) -/

section HaverReduction

/-- **Complete source reduction of HTT Proposition 7.3.6.6 input `(c)` to Haver (1975).**
Given Haver's classical theorem (`HaverClosedUVInfinityHomotopyEquivalence`: every closed
`UV^∞`-mapping between separable ANRs is a fine homotopy equivalence),
`CellLikeRestrictionHomotopyEquivalence` holds for all (not necessarily separable) locally compact
ANRs and all open subsets `U ⊆ Y`. -/
theorem cellLikeRestrictionHomotopyEquivalence_of_haver
    (hHaver : HaverClosedUVInfinityHomotopyEquivalence.{u}) :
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
  -- Partition `U` into its clopen connected components.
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
  have : SeparableSpace C_open := separableSpace_of_connected_locallyCompact_metrizable C_open
  have : LocallyCompactSpace ((p.restrictPreimage U) ⁻¹' (C_open : Set U)) :=
    (C_open.isOpen.preimage (p.restrictPreimage U).continuous).locallyCompactSpace
  have : MetrizableSpace ((p.restrictPreimage U) ⁻¹' (C_open : Set U)) :=
    IsEmbedding.subtypeVal.metrizableSpace
  have : SeparableSpace ((p.restrictPreimage U) ⁻¹' (C_open : Set U)) :=
    separableSpace_of_isProperMap_sigmaCompact hpC_proper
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
    (hHaver pC hXC_ANR hYC_ANR hpC_proper.isClosedMap hUVC)

/-- **HTT Proposition 7.3.6.6** with both input `(a)` discharged via `OpenSubsetsHaveCWHomotopyType`
and input `(c)` reduced to Haver's exact 1975 theorem (`HaverClosedUVInfinityHomotopyEquivalence`). -/
theorem cellLike_tfae_of_openSubsetsHaveCWHomotopyType_and_haver
    (hCW : OpenSubsetsHaveCWHomotopyType.{u})
    (h₂₁ : HomotopyEquivalenceSectionsEquivalence.{u})
    (hHaver : HaverClosedUVInfinityHomotopyEquivalence.{u})
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]
    {p : C(X, Y)} (hX : IsAbsoluteNeighborhoodRetract X) (hY : IsAbsoluteNeighborhoodRetract Y)
    (hp : IsProperMap p) :
    [SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p)),
      RestrictsToHomotopyEquivalences p,
      ∀ y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y}))].TFAE :=
  cellLike_tfae_of_openSubsetsHaveCWHomotopyType hCW h₂₁
    (cellLikeRestrictionHomotopyEquivalence_of_haver hHaver) hX hY hp

end HaverReduction

end

end HigherToposTheory.CellLikeANRSourceReduction
