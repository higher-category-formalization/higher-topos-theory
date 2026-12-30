module

public import HigherToposTheory.Chapter7.CellLikeANRMaps
public import HigherToposTheory.Chapter7.ParacompactPullbackSections

import Mathlib.Topology.CompactOpen
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.PartitionOfUnity
import all HigherToposTheory.Chapter7.BaseChangeRealization
import all HigherToposTheory.Chapter7.SpacesOverBaseModel

/-!
# Fine homotopy equivalences and sections of sheaves of spaces

This module proves the topological-to-sheaf bridge for input `(2) ⇒ (1)` of
[HTT Proposition 7.3.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=800):
for a proper map `p : C(X, Y)` of metrizable spaces and an open subset `U ⊆ Y`, if the restriction
`p.restrictPreimage U : p⁻¹ U ⟶ U` is a **fine homotopy equivalence** (meaning that for every open
cover `𝒰` of `U` there is a homotopy inverse whose homotopy tracks on `U` and projected tracks on
`p⁻¹ U` stay inside members of `𝒰`), then the unit map `Γ(U, F) ⟶ Γ(p⁻¹ U, p^* F)` is an
equivalence for every sheaf of spaces `F ∈ Shv(ULift Y)`.

## Proof outline

By `ParacompactPullbackSections.isSectionsEquivalence_of_forall_orderedSupportData` (using HTT
Corollary 7.1.4.4 and Proposition 7.1.5.1), it suffices to show that for every cellular
ordered-simplex datum `D : OrderedSupportData (paracompactOpens (TopCat.of Y)) V`, the
precomposition map of Kan complexes `pullbackSlicePrecomp p U D.obj` is a weak homotopy
equivalence. We verify the Kan cylinder lifting criterion
`BaseChangeRealization.simplicialGeometricWeakEquivalences_of_cylinder_lifting`:

1. Deform any lifting problem `(f : ∂Δ[n] ⟶ Map_Y(U, |D|_Y), g : Δ[n] ⟶ Map_Y(p⁻¹ U, |D|_Y))`
   into locally finite support (`Map^0`) simultaneously on `∂Δ[n]` and `Δ[n]` using
   `exists_locallyFinite_straightHomotopy`, a radial retraction of `|Δⁿ| × I` onto
   `(|Δⁿ| × {0}) ∪ (|∂Δⁿ| × I)`, and a 3-zone radial collar on `|Δⁿ|`.
2. Using properness of `p|_U` and compactness of `|Δⁿ|` and `|∂Δⁿ|`, build an open cover `{Q_y}`
   of `U` controlling supports of both `g₁` and `f₁` (and convex hulls of pairs of `f₁`-values over
   each `Q_y`), and take a metric star-refinement `𝒰` of `{Q_y}`.
3. Apply `IsFineHomotopyEquivalence (p.restrictPreimage U)` to `𝒰` to obtain `(g_inv, h_U, H_X)`.
   Pulling back barycentric coordinates along `g_inv`, `h_U`, and `H_X` builds `H_top`, `H_side`,
   and a fiberwise homotopy `G_raw` whose boundary agrees up to a fiberwise straight-line homotopy
   `L` with `H_side ∘ (p × id)`. Gluing `G_raw` and `L` along a radial collar gives the exact
   cylinder homotopy required by `simplicialGeometricWeakEquivalences_of_cylinder_lifting`.

## Main results

- `IsFineHomotopyEquivalence`: Haver/Lacher fine homotopy equivalence predicate.
- `simplicialGeometricWeakEquivalences_pullbackSlicePrecomp_of_isFineHomotopyEquivalence`:
  fine homotopy equivalence implies weak homotopy equivalence on `pullbackSlicePrecomp`.
- `isSectionsEquivalence_of_isFineHomotopyEquivalence`: proper map of metrizable spaces whose
  restriction over `U` is a fine homotopy equivalence induces `IsSectionsEquivalence p U F` for
  every sheaf `F`.
- `homotopyEquivalenceSectionsEquivalence_of_fineHomotopyEquivalence`: reduces
  `HomotopyEquivalenceSectionsEquivalence` in `CellLikeANRMaps.lean` to showing that proper maps of
  locally compact ANRs satisfying `RestrictsToHomotopyEquivalences` are fine homotopy equivalences
  on every open restriction.
-/

public section

open CategoryTheory Convexity Filter Limits MonoidalCategory Opposite SSet TopologicalSpace Topology
open HigherToposTheory.BaseChangeRealization
open HigherToposTheory.ParacompactPullbackSections
open HigherToposTheory.SpacesOverBaseModel
open LeanFormalizations.Quasicategories
open scoped Simplicial unitInterval

universe u

namespace HigherToposTheory.FineHomotopySections

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Fine homotopy equivalences and basic topology helpers -/

/-- A continuous map `q : C(A, B)` is a **fine homotopy equivalence** (Haver 1975 / Lacher 1977) if
for every open cover `𝒰` of `B`, there exist a continuous map `g : C(B, A)` and homotopies
`hB : C(B × I, B)` from `id_B` to `q ∘ g` and `hA : C(A × I, A)` from `id_A` to `g ∘ q` such that
every track `t ↦ hB (b, t)` and every projected track `t ↦ q (hA (a, t))` lies inside some member
of `𝒰`. -/
@[expose] def IsFineHomotopyEquivalence {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (q : C(A, B)) : Prop :=
  ∀ (𝒰 : B → Set B), (∀ b, IsOpen (𝒰 b) ∧ b ∈ 𝒰 b) →
    ∃ (g : C(B, A)) (hB : C(B × I, B)) (hA : C(A × I, A)),
      (∀ b, hB (b, 0) = b) ∧ (∀ b, hB (b, 1) = q (g b)) ∧
      (∀ a, hA (a, 0) = a) ∧ (∀ a, hA (a, 1) = g (q a)) ∧
      (∀ b, ∃ y₀, ∀ t : I, hB (b, t) ∈ 𝒰 y₀) ∧
      (∀ a, ∃ y₀, ∀ t : I, q (hA (a, t)) ∈ 𝒰 y₀)

/-- Restricting a proper map `p : C(X, Y)` to the preimage of an open subset `U ⊆ Y` yields a
proper map `p.restrictPreimage U : C(p⁻¹ U, U)`. -/
theorem isProperMap_restrictPreimage {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {p : C(X, Y)} (hp : IsProperMap p) (U : Opens Y) :
    IsProperMap (p.restrictPreimage U) := by
  rw [isProperMap_iff_ultrafilter] at hp ⊢
  refine ⟨(p.restrictPreimage U).continuous, fun F y hy ↦ ?_⟩
  have hMap : Tendsto p (Ultrafilter.map (Subtype.val : p ⁻¹' (U : Set Y) → X) F) (𝓝 y.1) := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    have hcomp : (p : X → Y) ∘ (Subtype.val : p ⁻¹' (U : Set Y) → X) =
        Subtype.val ∘ (p.restrictPreimage U) := rfl
    rw [hcomp]
    exact (continuous_subtype_val.tendsto y).comp hy
  obtain ⟨x, hx, hFx⟩ := hp.2 hMap
  have hxU : x ∈ p ⁻¹' (U : Set Y) := by
    change p x ∈ (U : Set Y)
    rw [hx]
    exact y.2
  refine ⟨⟨x, hxU⟩, Subtype.ext hx, ?_⟩
  rw [nhds_induced]
  exact Filter.tendsto_iff_comap.1 hFx

/-- Every open cover of a metric space admits a star-refining open cover: for every `b`, there is
`c` such that every cover element containing `b` is contained in `Q c`. -/
private theorem exists_starRefinement_metric {B : Type u} [MetricSpace B]
    (Q : B → Set B) (hQ : ∀ b, IsOpen (Q b) ∧ b ∈ Q b) :
    ∃ 𝒰 : B → Set B, (∀ b, IsOpen (𝒰 b) ∧ b ∈ 𝒰 b) ∧
      ∀ b, ∃ c, ∀ y₀, b ∈ 𝒰 y₀ → 𝒰 y₀ ⊆ Q c := by
  let S (b : B) : Set ℝ := Set.ofPred fun r ↦ 0 < r ∧ r ≤ 1 ∧ ∃ c, Metric.ball b r ⊆ Q c
  have hSne (b : B) : (S b).Nonempty := by
    obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.1 (hQ b).1 b (hQ b).2
    refine ⟨min ε 1, lt_min hεpos zero_lt_one, min_le_right _ _, b,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hεsub⟩
  have hSbdd (b : B) : BddAbove (S b) := ⟨1, fun _ hr ↦ hr.2.1⟩
  let r (b : B) : ℝ := sSup (S b)
  have hr_pos (b : B) : 0 < r b := by
    obtain ⟨s, hs⟩ := hSne b
    exact lt_of_lt_of_le hs.1 (le_csSup (hSbdd b) hs)
  have hr_lip (x y : B) : r x ≤ r y + dist x y := by
    refine csSup_le (hSne x) fun s hs ↦ ?_
    by_cases hlt : dist x y < s
    · obtain ⟨c, hc⟩ := hs.2.2
      have hmem : s - dist x y ∈ S y := by
        refine ⟨sub_pos.2 hlt, by linarith [hs.2.1, dist_nonneg (x := x) (y := y)], c, ?_⟩
        intro z hz
        apply hc
        rw [Metric.mem_ball] at hz ⊢
        calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
          _ = dist z y + dist x y := by rw [dist_comm y x]
          _ < (s - dist x y) + dist x y := by linarith
          _ = s := sub_add_cancel s (dist x y)
      linarith [le_csSup (hSbdd y) hmem]
    · push Not at hlt
      linarith [hr_pos y]
  refine ⟨fun b ↦ Metric.ball b (r b / 4),
    fun b ↦ ⟨Metric.isOpen_ball, Metric.mem_ball_self (by linarith [hr_pos b])⟩, fun b ↦ ?_⟩
  have hlt : (2 / 3 : ℝ) * r b < r b := by linarith [hr_pos b]
  obtain ⟨s, hsS, hsb⟩ := exists_lt_of_lt_csSup (hSne b) hlt
  obtain ⟨c, hc⟩ := hsS.2.2
  refine ⟨c, fun y₀ hby₀ z hz ↦ hc ?_⟩
  rw [Metric.mem_ball] at hby₀ hz ⊢
  have hlip : r y₀ ≤ r b + dist y₀ b := hr_lip y₀ b
  rw [dist_comm y₀ b] at hlip
  have hry₀ : r y₀ < (4 / 3 : ℝ) * r b := by linarith
  calc dist z b ≤ dist z y₀ + dist y₀ b := dist_triangle z y₀ b
    _ = dist z y₀ + dist b y₀ := by rw [dist_comm y₀ b]
    _ < r y₀ / 4 + r y₀ / 4 := by linarith
    _ = r y₀ / 2 := by ring
    _ < (2 / 3 : ℝ) * r b := by linarith
    _ < s := hsb

/-- Star refinement for any metrizable space (keeps the ambient `TopologicalSpace` clean). -/
private theorem exists_starRefinement_metrizable {B : Type u} [TopologicalSpace B] [MetrizableSpace B]
    (Q : B → Set B) (hQ : ∀ b, IsOpen (Q b) ∧ b ∈ Q b) :
    ∃ 𝒰 : B → Set B, (∀ b, IsOpen (𝒰 b) ∧ b ∈ 𝒰 b) ∧
      ∀ b, ∃ c, ∀ y₀, b ∈ 𝒰 y₀ → 𝒰 y₀ ⊆ Q c := by
  let _ : MetricSpace B := metrizableSpaceMetric B
  exact exists_starRefinement_metric Q hQ

/-! ### Section 2: Continuous homotopy concatenation and locally-finite reconstruction -/

/-- Concatenate two continuous homotopies `H₁, H₂ : C(Z × I, W)` matching at `H₁ (z, 1) = H₂ (z, 0)`. -/
private def concatHomotopy {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    (H₁ H₂ : C(Z × I, W)) (hmatch : ∀ z, H₁ (z, 1) = H₂ (z, 0)) : C(Z × I, W) :=
  let t₁ : C(I, I) := ⟨fun t ↦ ⟨min (2 * (t : ℝ)) 1,
    le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩,
    Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).min continuous_const) _⟩
  let t₂ : C(I, I) := ⟨fun t ↦ ⟨max (2 * (t : ℝ) - 1) 0,
    le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩,
    Continuous.subtype_mk
      (((continuous_const.mul continuous_subtype_val).sub continuous_const).max continuous_const) _⟩
  let f : Z × I → W := fun q ↦ if (q.2 : ℝ) ≤ 1 / 2 then H₁ (q.1, t₁ q.2) else H₂ (q.1, t₂ q.2)
  have hf_cont : Continuous f := by
    let C₁ : Set (Z × I) := { q | (q.2 : ℝ) ≤ 1 / 2 }
    let C₂ : Set (Z × I) := { q | (1 / 2 : ℝ) ≤ (q.2 : ℝ) }
    have hC₁ : IsClosed C₁ := isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
    have hC₂ : IsClosed C₂ := isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
    have hcov : C₁ ∪ C₂ = Set.univ := by
      ext q; simp only [C₁, C₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact le_total _ _
    have hf₁ : ContinuousOn f C₁ := by
      have heq : Set.EqOn f (fun q ↦ H₁ (q.1, t₁ q.2)) C₁ := fun q hq ↦ by
        dsimp only [f]
        split_ifs with h
        · rfl
        · exact absurd hq h
      exact (H₁.continuous.comp (continuous_fst.prodMk (t₁.continuous.comp continuous_snd))).continuousOn.congr heq
    have hf₂ : ContinuousOn f C₂ := by
      have heq : Set.EqOn f (fun q ↦ H₂ (q.1, t₂ q.2)) C₂ := fun q hq ↦ by
        dsimp only [f]
        split_ifs with hle
        · have hhalf : (q.2 : ℝ) = 1 / 2 := le_antisymm hle hq
          have ht1 : t₁ q.2 = 1 := Subtype.ext (by change min (2 * (q.2 : ℝ)) 1 = 1; rw [hhalf]; norm_num)
          have ht2 : t₂ q.2 = 0 := Subtype.ext (by change max (2 * (q.2 : ℝ) - 1) 0 = 0; rw [hhalf]; norm_num)
          rw [ht1, ht2, hmatch q.1]
        · rfl
      exact (H₂.continuous.comp (continuous_fst.prodMk (t₂.continuous.comp continuous_snd))).continuousOn.congr heq
    rw [← continuousOn_univ, ← hcov]
    exact hf₁.union_of_isClosed hf₂ hC₁ hC₂
  ⟨f, hf_cont⟩

private theorem concatHomotopy_zero {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    (H₁ H₂ : C(Z × I, W)) (hmatch : ∀ z, H₁ (z, 1) = H₂ (z, 0)) (z : Z) :
    concatHomotopy H₁ H₂ hmatch (z, 0) = H₁ (z, 0) := by
  dsimp only [concatHomotopy, ContinuousMap.coe_mk]
  have h0 : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
  split_ifs with h
  · exact congrArg H₁ (Prod.ext rfl (Subtype.ext (by change min (2 * (0 : ℝ)) 1 = 0; norm_num)))
  · exact absurd h0 h

private theorem concatHomotopy_one {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    (H₁ H₂ : C(Z × I, W)) (hmatch : ∀ z, H₁ (z, 1) = H₂ (z, 0)) (z : Z) :
    concatHomotopy H₁ H₂ hmatch (z, 1) = H₂ (z, 1) := by
  dsimp only [concatHomotopy, ContinuousMap.coe_mk]
  have h1 : ¬ (((1 : I) : ℝ) ≤ 1 / 2) := by norm_num
  split_ifs with h
  · exact absurd h h1
  · exact congrArg H₂ (Prod.ext rfl (Subtype.ext (by change max (2 * (1 : ℝ) - 1) 0 = 1; norm_num)))

private theorem concatHomotopy_comp_left {Z₁ Z₂ W : Type*}
    [TopologicalSpace Z₁] [TopologicalSpace Z₂] [TopologicalSpace W]
    (ψ : C(Z₁, Z₂)) (H₁ H₂ : C(Z₂ × I, W)) (hmatch : ∀ z, H₁ (z, 1) = H₂ (z, 0))
    (z : Z₁) (t : I) :
    concatHomotopy (H₁.comp (ψ.prodMap (ContinuousMap.id I)))
      (H₂.comp (ψ.prodMap (ContinuousMap.id I))) (fun z ↦ hmatch (ψ z)) (z, t) =
      concatHomotopy H₁ H₂ hmatch (ψ z, t) := by
  dsimp only [concatHomotopy, ContinuousMap.coe_mk]
  split_ifs <;> rfl

private theorem concatHomotopy_apply_eq {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    {H₁ H₂ : C(Z × I, W)} (hmatch : ∀ z, H₁ (z, 1) = H₂ (z, 0))
    {P : W → Prop} {z : Z} (h₁ : ∀ t, P (H₁ (z, t))) (h₂ : ∀ t, P (H₂ (z, t))) (t : I) :
    P (concatHomotopy H₁ H₂ hmatch (z, t)) := by
  dsimp only [concatHomotopy, ContinuousMap.coe_mk]
  split_ifs
  · exact h₁ _
  · exact h₂ _

/-- **Locally-finite-tsupport reconstruction into `D.Space`.**
Given ANY topological space `Z`, a continuous base map `π : C(Z, Y)`, continuous nonneg weight
functions `φ : V → C(Z, ℝ)` summing to `1` whose topological supports `tsupport (φ v)` are locally
finite, and such that at every `z₀ : Z` the base point `π z₀` lies in `D.supportOpen S(z₀)` for the
finite set `S(z₀) = {v | z₀ ∈ tsupport (φ v)}`, there exists a continuous map `f : C(Z, D.Space)`
realizing `(π, φ)`. -/
private theorem exists_continuous_of_locallyFinite_tsupport
    {Y : TopCat.{u}} {V : Type u} [LinearOrder V]
    (D : OrderedSupportData (paracompactOpens Y) V)
    {Z : Type u} [TopologicalSpace Z]
    (π : C(Z, Y)) (φ : V → C(Z, ℝ)) (hφnonneg : ∀ v z, 0 ≤ φ v z)
    (hφsum : ∀ z, (∑' v : V, φ v z) = 1)
    (hlf : LocallyFinite fun v ↦ tsupport (φ v))
    (hsupp : ∀ (z₀ : Z) (S : Finset V), (∀ v ∈ S, z₀ ∈ tsupport (φ v)) →
      π z₀ ∈ (D.supportOpen S).1) :
    ∃ f : C(Z, D.Space),
      (∀ z, RelativeRealization.base D.presheaf (f z) = π z) ∧
      (∀ z v, (D.weights (f z)).weights v = φ v z) := by
  classical
  let ι := cellularPresheafOfSupport_ι D.supportOpen (fun h ↦ D.supportOpen_antitone h)
  have : Mono ι := mono_cellularPresheafOfSupport_ι D.supportOpen (fun h ↦ D.supportOpen_antitone h)
  have hLocal : ∀ z₀ : Z,
      ∃ (N : Set Z) (_ : IsOpen N) (_ : z₀ ∈ N) (f_N : C(N, D.Space)),
        (∀ z, RelativeRealization.base D.presheaf (f_N z) = π z.1) ∧
        (∀ z v, (D.weights (f_N z)).weights v = φ v z.1) := by
    intro z₀
    obtain ⟨U₀, hU₀nhds, hU₀fin⟩ := hlf z₀
    obtain ⟨N₀, hN₀sub, hN₀open, hz₀N₀⟩ := mem_nhds_iff.1 hU₀nhds
    let Vz : Finset V := hU₀fin.toFinset
    let S : Finset V := Vz.filter (fun v ↦ z₀ ∈ tsupport (φ v))
    have hSne : S.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      have hZero : ∀ v : V, φ v z₀ = 0 := fun v ↦ by
        by_contra hne
        have hts : z₀ ∈ tsupport (φ v) := subset_tsupport _ hne
        have hvVz : v ∈ Vz := hU₀fin.mem_toFinset.2 ⟨z₀, hts, hN₀sub hz₀N₀⟩
        have hvS : v ∈ S := Finset.mem_filter.2 ⟨hvVz, hts⟩
        rw [hE] at hvS
        exact Finset.notMem_empty _ hvS
      have h1 := hφsum z₀
      simp [hZero] at h1
    have hπz₀ : π z₀ ∈ (D.supportOpen S).1 :=
      hsupp z₀ S (fun v hv ↦ (Finset.mem_filter.1 hv).2)
    let N : Set Z :=
      N₀ ∩ (π ⁻¹' (D.supportOpen S).1) ∩ (⋂ v ∈ Vz \ S, (tsupport (φ v))ᶜ)
    have hNopen : IsOpen N :=
      (hN₀open.inter ((D.supportOpen S).1.isOpen.preimage π.continuous)).inter
        (isOpen_biInter_finset fun v _ ↦ (isClosed_tsupport _).isOpen_compl)
    have hz₀N : z₀ ∈ N := by
      refine ⟨⟨hz₀N₀, hπz₀⟩, Set.mem_iInter₂.2 fun v hv hts ↦ ?_⟩
      have hv1 : v ∈ Vz := (Finset.mem_sdiff.1 hv).1
      have hv2 : v ∉ S := (Finset.mem_sdiff.1 hv).2
      exact hv2 (Finset.mem_filter.2 ⟨hv1, hts⟩)
    have hZeroOff : ∀ z ∈ N, ∀ v ∉ S, φ v z = 0 := by
      intro z hz v hv
      by_cases hvVz : v ∈ Vz
      · have hNotTs : z ∉ tsupport (φ v) := Set.mem_iInter₂.1 hz.2 v (Finset.mem_sdiff.2 ⟨hvVz, hv⟩)
        exact image_eq_zero_of_notMem_tsupport hNotTs
      · by_contra hne
        exact hvVz (hU₀fin.mem_toFinset.2 ⟨z, subset_tsupport _ hne, hN₀sub hz.1.1⟩)
    let wCell (z : N) : StdSimplex ℝ S :=
      ⟨Finsupp.equivFunOnFinite.symm (fun v : S ↦ φ v.1 z.1),
        fun v ↦ hφnonneg v.1 z.1,
        by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          change ∑ v : S, φ v.1 z.1 = 1
          rw [Finset.sum_coe_sort S (fun v ↦ φ v z.1)]
          exact (tsum_eq_sum (s := S) (fun v hv ↦ hZeroOff z.1 z.2 v hv)).symm.trans (hφsum z.1)⟩
    have hwCellCont : Continuous wCell := by
      rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ S).continuous_iff]
      exact continuous_pi fun v ↦ (φ v.1).continuous.comp continuous_subtype_val
    let f_N : C(N, D.Space) :=
      (D.chart S hSne).comp
        ⟨fun z ↦ (⟨π z.1, z.2.1.2⟩, wCell z),
          ((π.continuous.comp continuous_subtype_val).subtype_mk fun z ↦ z.2.1.2).prodMk hwCellCont⟩
    refine ⟨N, hNopen, hz₀N, f_N, fun z ↦ D.base_chart S hSne _ _, fun z v ↦ ?_⟩
    change (D.weights (D.chart S hSne (⟨π z.1, z.2.1.2⟩, wCell z))).weights v = φ v z.1
    rw [D.weights_chart, StdSimplex.weights_map, mapDomain_apply_eq_sum,
      Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self])]
    by_cases hv : v ∈ S
    · change ∑ w : S, (if w.1 = v then φ w.1 z.1 else 0) = φ v z.1
      rw [Finset.sum_eq_single (⟨v, hv⟩ : S)]
      · simp
      · intro w _ hw; simp [show w.1 ≠ v from fun h ↦ hw (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hZeroOff z.1 z.2 v hv]
      apply Finset.sum_eq_zero; intro w _
      simp [show w.1 ≠ v from fun h ↦ hv (h ▸ w.2)]
  choose N hNopen hzN f_N hfNbase hfNweights using hLocal
  let fFun (z : Z) : D.Space := f_N z ⟨z, hzN z⟩
  have hfBase : ∀ z, RelativeRealization.base D.presheaf (fFun z) = π z := fun z ↦ hfNbase z ⟨z, hzN z⟩
  have hfWeights : ∀ z v, (D.weights (fFun z)).weights v = φ v z := fun z v ↦ hfNweights z ⟨z, hzN z⟩ v
  have hfCont : Continuous fFun := by
    rw [continuous_iff_continuousAt]
    intro z₀
    have hOn : ContinuousOn fFun (N z₀) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : (N z₀).domRestrict fFun = f_N z₀ := by
        funext z
        apply relSpace_ext ι paracompactOpens_inf_mem
        · exact (hfBase z.1).trans (hfNbase z₀ z).symm
        · rw [relWeights_orderedSupportData, relWeights_orderedSupportData]
          apply StdSimplex.weights_inj.1; ext v
          exact (hfWeights z.1 v).trans (hfNweights z₀ z v).symm
      rw [hEq]
      exact (f_N z₀).continuous
    exact hOn.continuousAt ((hNopen z₀).mem_nhds (hzN z₀))
  exact ⟨⟨fFun, hfCont⟩, hfBase, hfWeights⟩

/-! ### Section 3: Radial geometry on `|Δ^{m+1}|` -/

section SimplexRadialGeometry

variable (m : ℕ)

/-- The minimum barycentric weight of `w ∈ |Δ^{m+1}|`. -/
private def minWeight (w : StdSimplex ℝ (Fin (m + 2))) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ w.weights i)

private theorem continuous_minWeight : Continuous (minWeight m) := by
  unfold minWeight
  have hgen : ∀ (s : Finset (Fin (m + 2))) (hs : s.Nonempty),
      Continuous (fun w : StdSimplex ℝ (Fin (m + 2)) ↦ s.inf' hs (fun i ↦ w.weights i)) := by
    intro s
    refine Finset.induction_on s (fun h ↦ False.elim (Finset.not_nonempty_empty h)) ?_
    intro a t ha ih _
    by_cases ht : t.Nonempty
    · have heq : (fun w : StdSimplex ℝ (Fin (m + 2)) ↦
          (insert a t).inf' (Finset.insert_nonempty a t) (fun i ↦ w.weights i)) =
          fun w ↦ min (w.weights a) (t.inf' ht (fun i ↦ w.weights i)) :=
        funext fun w ↦ Finset.inf'_insert ht _
      rw [heq]
      exact (StdSimplex.continuous_weights_apply ℝ a).min (ih ht)
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      have heq : (fun w : StdSimplex ℝ (Fin (m + 2)) ↦
          (insert a (∅ : Finset (Fin (m + 2)))).inf' (Finset.insert_nonempty a ∅)
            (fun i ↦ w.weights i)) =
          fun w ↦ w.weights a := funext fun w ↦ Finset.inf'_singleton (f := fun i ↦ w.weights i)
      rw [heq]
      exact StdSimplex.continuous_weights_apply ℝ a
  exact hgen Finset.univ Finset.univ_nonempty

private theorem minWeight_nonneg (w : StdSimplex ℝ (Fin (m + 2))) : 0 ≤ minWeight m w :=
  (Finset.le_inf'_iff _ _).2 fun i _ ↦ w.nonneg i

private theorem minWeight_le (w : StdSimplex ℝ (Fin (m + 2))) (i : Fin (m + 2)) :
    minWeight m w ≤ w.weights i :=
  Finset.inf'_le _ (Finset.mem_univ i)

private theorem exists_weights_eq_minWeight (w : StdSimplex ℝ (Fin (m + 2))) :
    ∃ i : Fin (m + 2), w.weights i = minWeight m w := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ w.weights i)
  exact ⟨i, hi.symm⟩

private theorem mul_minWeight_le_one (w : StdSimplex ℝ (Fin (m + 2))) :
    ((m + 2 : ℕ) : ℝ) * minWeight m w ≤ 1 := by
  have htot := w.total
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at htot
  have hsum : ∑ _i : Fin (m + 2), minWeight m w ≤ ∑ i : Fin (m + 2), w.weights i :=
    Finset.sum_le_sum fun i _ ↦ minWeight_le m w i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

private theorem minWeight_eq_zero_iff (w : StdSimplex ℝ (Fin (m + 2))) :
    minWeight m w = 0 ↔ w ∈ boundarySubset (m + 1) := by
  constructor
  · intro h0
    obtain ⟨i, hi⟩ := exists_weights_eq_minWeight m w
    exact ⟨i, hi.trans h0⟩
  · rintro ⟨i, hi⟩
    exact le_antisymm ((minWeight_le m w i).trans hi.le) (minWeight_nonneg m w)

/-- Radial coordinate `r(w) = 1 - (m + 2) * min_i w_i ∈ [0, 1]` around the barycenter of `|Δ^{m+1}|`. -/
private def simplexRadius (w : StdSimplex ℝ (Fin (m + 2))) : ℝ :=
  1 - ((m + 2 : ℕ) : ℝ) * minWeight m w

private theorem continuous_simplexRadius : Continuous (simplexRadius m) :=
  continuous_const.sub (continuous_const.mul (continuous_minWeight m))

private theorem simplexRadius_nonneg (w : StdSimplex ℝ (Fin (m + 2))) : 0 ≤ simplexRadius m w :=
  sub_nonneg.2 (mul_minWeight_le_one m w)

private theorem simplexRadius_le_one (w : StdSimplex ℝ (Fin (m + 2))) : simplexRadius m w ≤ 1 := by
  unfold simplexRadius
  have hpos : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * minWeight m w :=
    mul_nonneg (Nat.cast_nonneg _) (minWeight_nonneg m w)
  linarith

private theorem simplexRadius_eq_one_iff (w : StdSimplex ℝ (Fin (m + 2))) :
    simplexRadius m w = 1 ↔ w ∈ boundarySubset (m + 1) := by
  rw [← minWeight_eq_zero_iff m w]
  unfold simplexRadius
  have hm : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    have hmul : ((m + 2 : ℕ) : ℝ) * minWeight m w = 0 := by linarith
    exact (mul_eq_zero.1 hmul).resolve_left hm
  · intro h; rw [h, mul_zero, sub_zero]

/-- Scale a point `w ∈ |Δ^{m+1}|` radially away from the barycenter by factor `λ ≥ 0` satisfying
`λ * simplexRadius m w ≤ 1`. -/
private def radialAffine (w : StdSimplex ℝ (Fin (m + 2))) (lam : ℝ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam * simplexRadius m w ≤ 1) :
    StdSimplex ℝ (Fin (m + 2)) :=
  let b : ℝ := (1 : ℝ) / ((m + 2 : ℕ) : ℝ)
  have hmpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ b + lam * (w.weights i - b)),
    fun i ↦ by
      change 0 ≤ b + lam * (w.weights i - b)
      have hmin : minWeight m w ≤ w.weights i := minWeight_le m w i
      have h1 : lam * (minWeight m w - b) ≤ lam * (w.weights i - b) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hmin b) hlam0
      have h2 : b + lam * (minWeight m w - b) = b * (1 - lam * simplexRadius m w) := by
        unfold simplexRadius b
        field_simp [hmpos.ne']
        ring
      have h3 : 0 ≤ b * (1 - lam * simplexRadius m w) :=
        mul_nonneg (by positivity) (sub_nonneg.2 hlam1)
      linarith,
    by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      change ∑ i : Fin (m + 2), (b + lam * (w.weights i - b)) = 1
      have htot := w.total
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at htot
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, htot,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [b]
      field_simp [hmpos.ne']
      ring⟩

private theorem radialAffine_one (w : StdSimplex ℝ (Fin (m + 2)))
    (h1 : (1 : ℝ) * simplexRadius m w ≤ 1) :
    radialAffine m w 1 zero_le_one h1 = w := by
  apply StdSimplex.weights_inj.1; ext i
  change (1 : ℝ) / ((m + 2 : ℕ) : ℝ) + 1 * (w.weights i - 1 / ((m + 2 : ℕ) : ℝ)) = w.weights i
  ring

private theorem radialAffine_mem_boundary (w : StdSimplex ℝ (Fin (m + 2))) (lam : ℝ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam * simplexRadius m w = 1) :
    radialAffine m w lam hlam0 hlam1.le ∈ boundarySubset (m + 1) := by
  obtain ⟨i, hi⟩ := exists_weights_eq_minWeight m w
  refine ⟨i, ?_⟩
  change (1 : ℝ) / ((m + 2 : ℕ) : ℝ) + lam * (w.weights i - 1 / ((m + 2 : ℕ) : ℝ)) = 0
  rw [hi]
  have hmpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have h2 : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) + lam * (minWeight m w - 1 / ((m + 2 : ℕ) : ℝ)) =
      (1 / ((m + 2 : ℕ) : ℝ)) * (1 - lam * simplexRadius m w) := by
    unfold simplexRadius; field_simp [hmpos.ne']; ring
  rw [h2, hlam1, sub_self, mul_zero]

/-- Continuous radial stretch `radialScale m : C(|Δ^{m+1}| × I, |Δ^{m+1}|)` keeping `|∂Δ^{m+1}|`
fixed and pushing `{r ≥ 1/2}` onto `|∂Δ^{m+1}|` at `s = 1`. -/
private def radialScale : C(StdSimplex ℝ (Fin (m + 2)) × I, StdSimplex ℝ (Fin (m + 2))) :=
  let lam (q : StdSimplex ℝ (Fin (m + 2)) × I) : ℝ :=
    min (1 + (q.2 : ℝ)) (1 / max (simplexRadius m q.1) (1 / 3))
  have hlam0 (q : StdSimplex ℝ (Fin (m + 2)) × I) : 0 ≤ lam q :=
    le_min (by linarith [q.2.2.1]) (div_nonneg zero_le_one (le_trans (by norm_num) (le_max_right _ _)))
  have hlam1 (q : StdSimplex ℝ (Fin (m + 2)) × I) : lam q * simplexRadius m q.1 ≤ 1 := by
    have hmax : 0 < max (simplexRadius m q.1) (1 / 3) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hle1 : lam q ≤ 1 / max (simplexRadius m q.1) (1 / 3) := min_le_right _ _
    have hle2 : simplexRadius m q.1 ≤ max (simplexRadius m q.1) (1 / 3) := le_max_left _ _
    calc lam q * simplexRadius m q.1
        ≤ (1 / max (simplexRadius m q.1) (1 / 3)) * max (simplexRadius m q.1) (1 / 3) :=
          mul_le_mul hle1 hle2 (simplexRadius_nonneg m q.1) (div_nonneg zero_le_one hmax.le)
      _ = 1 := one_div_mul_cancel hmax.ne'
  have hlam_cont : Continuous lam :=
    (continuous_const.add (continuous_subtype_val.comp continuous_snd)).min
      (continuous_const.div ((continuous_simplexRadius m).comp continuous_fst |>.max continuous_const)
        fun q ↦ (lt_of_lt_of_le (by norm_num) (le_max_right (simplexRadius m q.1) (1 / 3))).ne')
  ⟨fun q ↦ radialAffine m q.1 (lam q) (hlam0 q) (hlam1 q), by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 2))).continuous_iff]
    refine continuous_pi fun i ↦ ?_
    exact continuous_const.add (hlam_cont.mul
      (((StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst).sub continuous_const))⟩

private theorem radialScale_zero (w : StdSimplex ℝ (Fin (m + 2))) :
    radialScale m (w, 0) = w := by
  have hlam : min (1 + ((0 : I) : ℝ)) (1 / max (simplexRadius m w) (1 / 3)) = 1 := by
    rw [Set.Icc.coe_zero, add_zero]
    apply min_eq_left
    have hmax : max (simplexRadius m w) (1 / 3) ≤ 1 := max_le (simplexRadius_le_one m w) (by norm_num)
    have hpos : 0 < max (simplexRadius m w) (1 / 3) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    rw [le_div_iff₀ hpos]; linarith
  dsimp only [radialScale, ContinuousMap.coe_mk]
  have : ∀ (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l * simplexRadius m w ≤ 1), l = 1 →
      radialAffine m w l hl0 hl1 = w := by
    intro l hl0 hl1 hl; subst hl; exact radialAffine_one m w hl1
  exact this _ _ _ hlam

private theorem radialScale_of_mem_boundary {w : StdSimplex ℝ (Fin (m + 2))}
    (hw : w ∈ boundarySubset (m + 1)) (s : I) :
    radialScale m (w, s) = w := by
  have hr : simplexRadius m w = 1 := (simplexRadius_eq_one_iff m w).2 hw
  have hlam : min (1 + (s : ℝ)) (1 / max (simplexRadius m w) (1 / 3)) = 1 := by
    rw [hr, max_eq_left (by norm_num : (1 / 3 : ℝ) ≤ 1), div_one]
    exact min_eq_right (by linarith [s.2.1])
  dsimp only [radialScale, ContinuousMap.coe_mk]
  have : ∀ (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l * simplexRadius m w ≤ 1), l = 1 →
      radialAffine m w l hl0 hl1 = w := by
    intro l hl0 hl1 hl; subst hl; exact radialAffine_one m w hl1
  exact this _ _ _ hlam

private theorem radialScale_one_mem_boundary {w : StdSimplex ℝ (Fin (m + 2))}
    (hr : (1 / 2 : ℝ) ≤ simplexRadius m w) :
    radialScale m (w, 1) ∈ boundarySubset (m + 1) := by
  have hrpos : 0 < simplexRadius m w := lt_of_lt_of_le (by norm_num) hr
  have hmax : max (simplexRadius m w) (1 / 3) = simplexRadius m w := max_eq_left (by linarith)
  have hlam : min (1 + ((1 : I) : ℝ)) (1 / max (simplexRadius m w) (1 / 3)) * simplexRadius m w = 1 := by
    rw [hmax, show (1 + ((1 : I) : ℝ)) = 2 by norm_num,
      min_eq_right (by rw [div_le_iff₀ hrpos]; linarith)]
    exact one_div_mul_cancel hrpos.ne'
  exact radialAffine_mem_boundary m w _
    (le_min (by norm_num) (div_nonneg zero_le_one (le_trans (by norm_num) (le_max_right _ _)))) hlam

/-- Continuous retraction of `|Δ^{m+1}| × I` onto `(|Δ^{m+1}| × {0}) ∪ (|∂Δ^{m+1}| × I)`. -/
private def retractSimplexCylinder :
    C(StdSimplex ℝ (Fin (m + 2)) × I, StdSimplex ℝ (Fin (m + 2)) × I) :=
  let tau (q : StdSimplex ℝ (Fin (m + 2)) × I) : ℝ :=
    min (2 / (2 - (q.2 : ℝ))) (1 / max (simplexRadius m q.1) (1 / 4))
  have htau_ge_one (q : StdSimplex ℝ (Fin (m + 2)) × I) : 1 ≤ tau q := by
    refine le_min ?_ ?_
    · rw [le_div_iff₀ (by linarith [q.2.2.2])]; linarith [q.2.2.1]
    · have hmax : max (simplexRadius m q.1) (1 / 4) ≤ 1 :=
        max_le (simplexRadius_le_one m q.1) (by norm_num)
      have hpos : 0 < max (simplexRadius m q.1) (1 / 4) :=
        lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      rw [le_div_iff₀ hpos]; linarith
  have htau0 (q : StdSimplex ℝ (Fin (m + 2)) × I) : 0 ≤ tau q := le_trans zero_le_one (htau_ge_one q)
  have htau1 (q : StdSimplex ℝ (Fin (m + 2)) × I) : tau q * simplexRadius m q.1 ≤ 1 := by
    have hmax : 0 < max (simplexRadius m q.1) (1 / 4) :=
      lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    calc tau q * simplexRadius m q.1
        ≤ (1 / max (simplexRadius m q.1) (1 / 4)) * max (simplexRadius m q.1) (1 / 4) :=
          mul_le_mul (min_le_right _ _) (le_max_left _ _) (simplexRadius_nonneg m q.1)
            (div_nonneg zero_le_one hmax.le)
      _ = 1 := one_div_mul_cancel hmax.ne'
  have htime (q : StdSimplex ℝ (Fin (m + 2)) × I) : 2 - tau q * (2 - (q.2 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
    have hpos : 0 < 2 - (q.2 : ℝ) := by linarith [q.2.2.2]
    have hle : tau q * (2 - (q.2 : ℝ)) ≤ 2 :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hpos.le).trans (div_mul_cancel₀ 2 hpos.ne').le
    have hge : 2 - (q.2 : ℝ) ≤ tau q * (2 - (q.2 : ℝ)) := by
      simpa using mul_le_mul_of_nonneg_right (htau_ge_one q) hpos.le
    exact ⟨by linarith, by linarith [q.2.2.2]⟩
  have htau_cont : Continuous tau :=
    (continuous_const.div (continuous_const.sub (continuous_subtype_val.comp continuous_snd))
      fun q ↦ (by linarith [q.2.2.2] : 2 - (q.2 : ℝ) ≠ 0)).min
      (continuous_const.div ((continuous_simplexRadius m).comp continuous_fst |>.max continuous_const)
        fun q ↦ (lt_of_lt_of_le (by norm_num) (le_max_right (simplexRadius m q.1) (1 / 4))).ne')
  ⟨fun q ↦ (radialAffine m q.1 (tau q) (htau0 q) (htau1 q),
      ⟨2 - tau q * (2 - (q.2 : ℝ)), htime q⟩), by
    refine Continuous.prodMk ?_ (Continuous.subtype_mk
      (continuous_const.sub (htau_cont.mul (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))) _)
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 2))).continuous_iff]
    refine continuous_pi fun i ↦ ?_
    exact continuous_const.add (htau_cont.mul
      (((StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst).sub continuous_const))⟩

private theorem retractSimplexCylinder_mem (q : StdSimplex ℝ (Fin (m + 2)) × I) :
    (retractSimplexCylinder m q).2 = 0 ∨ (retractSimplexCylinder m q).1 ∈ boundarySubset (m + 1) := by
  by_cases hle : 2 / (2 - (q.2 : ℝ)) ≤ 1 / max (simplexRadius m q.1) (1 / 4)
  · left
    apply Subtype.ext
    dsimp only [retractSimplexCylinder, ContinuousMap.coe_mk]
    rw [min_eq_left hle]
    have hpos : (2 - (q.2 : ℝ)) ≠ 0 := by linarith [q.2.2.2]
    rw [div_mul_cancel₀ 2 hpos, sub_self]; rfl
  · right
    push Not at hle
    have hpos2 : 0 < 2 - (q.2 : ℝ) := by linarith [q.2.2.2]
    have hr_gt : (1 / 4 : ℝ) < simplexRadius m q.1 := by
      by_contra hnot; push Not at hnot
      have hmax : max (simplexRadius m q.1) (1 / 4) = 1 / 4 := max_eq_right hnot
      rw [hmax] at hle
      have h2le : 2 / (2 - (q.2 : ℝ)) ≤ 2 := by rw [div_le_iff₀ hpos2]; linarith [q.2.2.2]
      linarith
    have hmax : max (simplexRadius m q.1) (1 / 4) = simplexRadius m q.1 := max_eq_left hr_gt.le
    have hmul : min (2 / (2 - (q.2 : ℝ))) (1 / max (simplexRadius m q.1) (1 / 4)) * simplexRadius m q.1 = 1 := by
      rw [min_eq_right hle.le, hmax]
      exact one_div_mul_cancel (by linarith)
    exact radialAffine_mem_boundary m q.1 _
      (le_min (div_nonneg (by norm_num) hpos2.le)
        (div_nonneg zero_le_one (le_trans (by norm_num) (le_max_right _ _)))) hmul

private theorem retractSimplexCylinder_zero (w : StdSimplex ℝ (Fin (m + 2))) :
    retractSimplexCylinder m (w, 0) = (w, 0) := by
  have htau : min (2 / (2 - ((0 : I) : ℝ))) (1 / max (simplexRadius m w) (1 / 4)) = 1 := by
    have h1 : (2 : ℝ) / (2 - ((0 : I) : ℝ)) = 1 := by norm_num
    rw [h1]; apply min_eq_left
    have hmax : max (simplexRadius m w) (1 / 4) ≤ 1 := max_le (simplexRadius_le_one m w) (by norm_num)
    have hpos : 0 < max (simplexRadius m w) (1 / 4) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    rw [le_div_iff₀ hpos]; linarith
  apply Prod.ext
  · dsimp only [retractSimplexCylinder, ContinuousMap.coe_mk]
    have : ∀ (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l * simplexRadius m w ≤ 1), l = 1 →
        radialAffine m w l hl0 hl1 = w := by
      intro l hl0 hl1 hl; subst hl; exact radialAffine_one m w hl1
    exact this _ _ _ htau
  · apply Subtype.ext
    dsimp only [retractSimplexCylinder, ContinuousMap.coe_mk]
    rw [htau]; norm_num

private theorem retractSimplexCylinder_of_mem_boundary {w : StdSimplex ℝ (Fin (m + 2))}
    (hw : w ∈ boundarySubset (m + 1)) (s : I) :
    retractSimplexCylinder m (w, s) = (w, s) := by
  have hr : simplexRadius m w = 1 := (simplexRadius_eq_one_iff m w).2 hw
  have htau : min (2 / (2 - (s : ℝ))) (1 / max (simplexRadius m w) (1 / 4)) = 1 := by
    rw [hr, max_eq_left (by norm_num : (1 / 4 : ℝ) ≤ 1), div_one]
    apply min_eq_right
    rw [le_div_iff₀ (by linarith [s.2.2])]; linarith [s.2.1]
  apply Prod.ext
  · dsimp only [retractSimplexCylinder, ContinuousMap.coe_mk]
    have : ∀ (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l * simplexRadius m w ≤ 1), l = 1 →
        radialAffine m w l hl0 hl1 = w := by
      intro l hl0 hl1 hl; subst hl; exact radialAffine_one m w hl1
    exact this _ _ _ htau
  · apply Subtype.ext
    dsimp only [retractSimplexCylinder, ContinuousMap.coe_mk]
    rw [htau]; ring

end SimplexRadialGeometry

/-! ### Section 4: Boundary cylinder helper -/

/-- Simplicial cylinder morphism `∂Δ[m+1] ⊗ Δ[1] ⟶ relativeSingularSet q U` from a continuous
fiberwise homotopy on `U × |∂Δ^{m+1}| × I`. -/
private def boundaryCylOfHomotopy {Y : TopCat.{u}} {q : Over Y} {U : Opens Y} {m : ℕ}
    (H : C((U × boundarySubset (m + 1)) × I, q.left))
    (hH : ∀ z t, q.hom (H (z, t)) = z.1.1) :
    (∂Δ[m + 1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ relativeSingularSet q U where
  app d := ↾fun ab ↦
    let α := stdSimplex.objEquiv ab.1.1
    have hmem : ∀ w : StdSimplex ℝ (Fin (d.unop.len + 1)),
        w.map α.toOrderHom ∈ boundarySubset (m + 1) := fun w ↦ by
      obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range ab.1.1).1 ab.1.2
      exact map_mem_boundarySubset α hj w
    ⟨H.comp (((ContinuousMap.id U).prodMap
        ⟨fun w ↦ ⟨w.map α.toOrderHom, hmem w⟩,
          Continuous.subtype_mk (StdSimplex.continuous_map ℝ α) _⟩).prodMk
      ((simplexTimeMap ab.2).comp ContinuousMap.snd)),
      fun z ↦ hH _ _⟩
  naturality {d e} k := by
    rcases d with ⟨d⟩; rcases e with ⟨e⟩; rcases k with ⟨k⟩
    apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
    apply Subtype.ext; ext ⟨u, w⟩
    change H ((u, ⟨w.map ((stdSimplex.objEquiv α.1).toOrderHom ∘ k.toOrderHom), _⟩),
        simplexTimeMap ((Δ[1] : SSet.{u}).map k.op β) w) =
      H ((u, ⟨(w.map k.toOrderHom).map (stdSimplex.objEquiv α.1).toOrderHom, _⟩),
        simplexTimeMap β (w.map k.toOrderHom))
    rw [simplexTimeMap_map]
    exact congrArg H (Prod.ext (Prod.ext rfl (Subtype.ext
      (StdSimplex.map_map w k.toOrderHom (stdSimplex.objEquiv α.1).toOrderHom).symm)) rfl)

private theorem boundaryCylOfHomotopy_ι₀ {Y : TopCat.{u}} {q : Over Y} {U : Opens Y} {m : ℕ}
    (H : C((U × boundarySubset (m + 1)) × I, q.left))
    (hH : ∀ z t, q.hom (H (z, t)) = z.1.1) :
    SSet.ι₀ ≫ boundaryCylOfHomotopy H hH =
      boundaryOverHomEquiv q U (m + 1)
        (Over.homMk (TopCat.ofHom (H.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0))))
          (by ext z; exact hH z 0)) := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro α
  apply Subtype.ext; ext ⟨u, w⟩
  change H ((u, ⟨w.map (stdSimplex.objEquiv α.1).toOrderHom, _⟩),
      simplexTimeMap.{u} (stdSimplex.const.{u} 1 (0 : Fin 2) d) w) = _
  rw [simplexTimeMap_const_zero.{u}]; rfl

private theorem boundaryCylOfHomotopy_ι₁ {Y : TopCat.{u}} {q : Over Y} {U : Opens Y} {m : ℕ}
    (H : C((U × boundarySubset (m + 1)) × I, q.left))
    (hH : ∀ z t, q.hom (H (z, t)) = z.1.1) :
    SSet.ι₁ ≫ boundaryCylOfHomotopy H hH =
      boundaryOverHomEquiv q U (m + 1)
        (Over.homMk (TopCat.ofHom (H.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))))
          (by ext z; exact hH z 1)) := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro α
  apply Subtype.ext; ext ⟨u, w⟩
  change H ((u, ⟨w.map (stdSimplex.objEquiv α.1).toOrderHom, _⟩),
      simplexTimeMap.{u} (stdSimplex.const.{u} 1 (1 : Fin 2) d) w) = _
  rw [simplexTimeMap_const_one.{u}]; rfl

private theorem boundary_ι_comp_yonedaEquiv_symm {Y : TopCat.{u}} {q : Over Y} {U : Opens Y} {m : ℕ}
    (H_top : C(U × StdSimplex ℝ (Fin (m + 2)), q.left))
    (hTop : ∀ z, q.hom (H_top z) = z.1.1) :
    ∂Δ[m + 1].ι ≫ SSet.yonedaEquiv.symm
        (⟨H_top, hTop⟩ : SliceMappingSimplex (Over.mk (Opens.inclusion' U)) q ⦋m + 1⦌) =
      boundaryOverHomEquiv q U (m + 1)
        (Over.homMk (TopCat.ofHom (H_top.comp
          ((ContinuousMap.id U).prodMap ⟨Subtype.val, continuous_subtype_val⟩)))
          (by ext z; exact hTop (z.1, z.2.1))) := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro α
  apply Subtype.ext; ext ⟨u, w⟩
  rfl

private theorem boundary_whiskerRight_cylOfHomotopy {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (p : C(X, Y)) (U : Opens Y)
    (q : Over (TopCat.of Y)) {m : ℕ}
    (H_side : C((U × boundarySubset (m + 1)) × I, q.left))
    (hSide : ∀ z t, q.hom (H_side (z, t)) = z.1.1)
    (G : C((preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) × I, q.left))
    (hG : ∀ z t, q.hom (G (z, t)) = p z.1.1)
    (hCompat : ∀ x (w : boundarySubset (m + 1)) t,
      G ((x, w.1), t) = H_side ((p.restrictPreimage U x, w), t)) :
    (∂Δ[m + 1].ι ▷ (Δ[1] : SSet.{u})) ≫ cylOfHomotopy G hG =
      boundaryCylOfHomotopy H_side hSide ≫ pullbackSlicePrecomp p U q := by
  ext d ⟨α, β⟩; apply Subtype.ext; ext ⟨x, w⟩
  have hmem : w.map (stdSimplex.objEquiv α.1).toOrderHom ∈ boundarySubset (m + 1) := by
    obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range α.1).1 α.2
    exact map_mem_boundarySubset (stdSimplex.objEquiv α.1) hj w
  exact hCompat x ⟨w.map (stdSimplex.objEquiv α.1).toOrderHom, hmem⟩ (simplexTimeMap β w)

/-! ### Section 5: Fine homotopy equivalence implies weak equivalence on `pullbackSlicePrecomp` -/

section MainFineHomotopyTheorem

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [MetrizableSpace X] [MetrizableSpace Y]

omit [MetrizableSpace X] [MetrizableSpace Y] in
/-- Build an open cover `Q` of `U` controlling supports of a locally-finite map `g₁ : p⁻¹ U × K → D.Space`
(where `K` is compact) along a proper map `p|_U : p⁻¹ U → U`. -/
private theorem exists_supportControlCover_of_proper
    {p : C(X, Y)} (hp : IsProperMap p) (U : Opens Y)
    {V : Type u} [LinearOrder V] (D : OrderedSupportData (paracompactOpens (TopCat.of Y)) V)
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (g₁ : C(preimageOpens p U × K, D.Space))
    (_hg₁_base : ∀ z, RelativeRealization.base D.presheaf (g₁ z) = p z.1.1)
    (W : V → Set (preimageOpens p U × K))
    (_hWopen : ∀ v, IsOpen (W v)) (hWlf : LocallyFinite W)
    (hWsupp : ∀ v, tsupport (fun z ↦ (D.weights (g₁ z)).weights v) ⊆ W v)
    (hWinter : ∀ V₀ : Finset V, (⋂ v ∈ V₀, W v) ⊆
      (fun z : preimageOpens p U × K ↦ p z.1.1) ⁻¹' (D.supportOpen V₀).1) :
    ∃ Q : U → Set U, (∀ y, IsOpen (Q y) ∧ y ∈ Q y) ∧
      ∀ (y₀ : U) (y' : U) (x' : preimageOpens p U) (w : K),
        y' ∈ Q y₀ → p.restrictPreimage U x' = y' →
        ∀ S : Finset V,
          (∀ v ∈ S, (x', w) ∈ tsupport (fun z ↦ (D.weights (g₁ z)).weights v)) →
          ∀ y ∈ Q y₀, y.1 ∈ (D.supportOpen S).1 := by
  classical
  let pU : C(preimageOpens p U, U) := p.restrictPreimage U
  have hpU : IsProperMap pU := isProperMap_restrictPreimage hp U
  have hClosed_proj : IsClosedMap (fun z : preimageOpens p U × K ↦ pU z.1) :=
    hpU.isClosedMap.comp (isProperMap_fst_of_compactSpace (X := preimageOpens p U) (Y := K)).isClosedMap
  let T (v : V) : Set (preimageOpens p U × K) := tsupport (fun z ↦ (D.weights (g₁ z)).weights v)
  have hTclosed : ∀ v, IsClosed (T v) := fun v ↦ isClosed_tsupport _
  have hTlf : LocallyFinite T := hWlf.subset hWsupp
  have hQ_ex (y₀ : U) : ∃ Qy : Set U, IsOpen Qy ∧ y₀ ∈ Qy ∧
      ∀ (y' : U) (x' : preimageOpens p U) (w : K),
        y' ∈ Qy → pU x' = y' →
        ∀ S : Finset V, (∀ v ∈ S, (x', w) ∈ T v) → ∀ y ∈ Qy, y.1 ∈ (D.supportOpen S).1 := by
    have hKfib : IsCompact ((pU ⁻¹' {y₀}) ×ˢ (Set.univ : Set K)) :=
      (hpU.isCompact_preimage isCompact_singleton).prod isCompact_univ
    have hFin : (Set.ofPred fun v : V ↦ (T v ∩ ((pU ⁻¹' {y₀}) ×ˢ (Set.univ : Set K))).Nonempty).Finite := by
      have hopen : ∀ z : preimageOpens p U × K,
          ∃ N : Set (preimageOpens p U × K), IsOpen N ∧ z ∈ N ∧
            (Set.ofPred fun v : V ↦ (T v ∩ N).Nonempty).Finite := fun z ↦ by
        obtain ⟨M, hMnhds, hMfin⟩ := hTlf z
        obtain ⟨N, hNM, hNopen, hzN⟩ := mem_nhds_iff.1 hMnhds
        exact ⟨N, hNopen, hzN, hMfin.subset fun v ⟨x, hxT, hxN⟩ ↦ ⟨x, hxT, hNM hxN⟩⟩
      choose N hNopen hzN hNfin using hopen
      obtain ⟨t, ht⟩ := hKfib.elim_finite_subcover N hNopen (fun z _ ↦ Set.mem_iUnion.2 ⟨z, hzN z⟩)
      refine (t.finite_toSet.biUnion fun z _ ↦ hNfin z).subset fun v ⟨x, hxT, hxfib⟩ ↦ ?_
      obtain ⟨z, hzt, hxN⟩ := Set.mem_iUnion₂.1 (ht hxfib)
      exact Set.mem_iUnion₂.2 ⟨z, hzt, x, hxT, hxN⟩
    let Vy : Finset V := hFin.toFinset
    let C_out : Set (preimageOpens p U × K) := ⋃ v : { v : V // v ∉ Vy }, T v.1
    have hC_out_closed : IsClosed C_out :=
      (hTlf.comp_injective Subtype.val_injective).isClosed_iUnion (fun v ↦ hTclosed v.1)
    let N_y : Set U := ((fun z : preimageOpens p U × K ↦ pU z.1) '' C_out)ᶜ
    have hNy_open : IsOpen N_y := (hClosed_proj C_out hC_out_closed).isOpen_compl
    have hy₀_Ny : y₀ ∈ N_y := by
      rintro ⟨z, hzC, hzp⟩
      obtain ⟨⟨v, hvNot⟩, hzv⟩ := Set.mem_iUnion.1 hzC
      exact hvNot (hFin.mem_toFinset.2 ⟨z, hzv, hzp, trivial⟩)
    let DS (S : Finset V) : Set U := (fun z : preimageOpens p U × K ↦ pU z.1) '' (⋂ v ∈ S, T v)
    have hDS_closed (S : Finset V) : IsClosed (DS S) :=
      hClosed_proj _ (isClosed_biInter fun v _ ↦ hTclosed v)
    have hDS_sub (S : Finset V) (y : U) (hy : y ∈ DS S) : y.1 ∈ (D.supportOpen S).1 := by
      obtain ⟨z, hz, rfl⟩ := hy
      have hzW : z ∈ ⋂ v ∈ S, W v := Set.mem_iInter₂.2 fun v hv ↦ hWsupp v (Set.mem_iInter₂.1 hz v hv)
      exact hWinter S hzW
    let Qy : Set U :=
      N_y ∩
        (⋂ S ∈ Vy.powerset.filter (fun S ↦ y₀ ∈ DS S), Subtype.val ⁻¹' ((D.supportOpen S).1 : Set Y)) ∩
        (⋂ S ∈ Vy.powerset.filter (fun S ↦ y₀ ∉ DS S), (DS S)ᶜ)
    have hQy_open : IsOpen Qy :=
      (hNy_open.inter (isOpen_biInter_finset fun S _ ↦ (D.supportOpen S).1.isOpen.preimage continuous_subtype_val)).inter
        (isOpen_biInter_finset fun S _ ↦ (hDS_closed S).isOpen_compl)
    have hy₀_Qy : y₀ ∈ Qy := by
      refine ⟨⟨hy₀_Ny, Set.mem_iInter₂.2 fun S hS ↦ hDS_sub S y₀ (Finset.mem_filter.1 hS).2⟩,
        Set.mem_iInter₂.2 fun S hS ↦ (Finset.mem_filter.1 hS).2⟩
    refine ⟨Qy, hQy_open, hy₀_Qy, fun y' x' w hy' hpx' S hS y hy ↦ ?_⟩
    have hSVy : S ⊆ Vy := by
      intro v hvS
      by_contra hvNot
      exact hy'.1.1 ⟨(x', w), Set.mem_iUnion.2 ⟨⟨v, hvNot⟩, hS v hvS⟩, hpx'⟩
    have hy'_DS : y' ∈ DS S := ⟨(x', w), Set.mem_iInter₂.2 hS, hpx'⟩
    have hy₀_DS : y₀ ∈ DS S := by
      by_contra hy₀_not
      have hmem : S ∈ Vy.powerset.filter (fun S ↦ y₀ ∉ DS S) :=
        Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSVy, hy₀_not⟩
      exact Set.mem_iInter₂.1 hy'.2 S hmem hy'_DS
    have hmem : S ∈ Vy.powerset.filter (fun S ↦ y₀ ∈ DS S) :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSVy, hy₀_DS⟩
    exact Set.mem_iInter₂.1 hy.1.2 S hmem
  choose Q hQopen hyQ hQprop using hQ_ex
  exact ⟨Q, fun y ↦ ⟨hQopen y, hyQ y⟩, hQprop⟩

omit [MetrizableSpace Y] in
/-- Build an open cover `Q_b` of `U` controlling convex hulls of pairs of `f₁`-values over a compact
parameter space `K_b` (`boundarySubset (m+1)`). -/
private theorem exists_boundaryConvexCover
    (U : Opens Y) {V : Type u} [LinearOrder V]
    (D : OrderedSupportData (paracompactOpens (TopCat.of Y)) V)
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f₁ : C(U × K, D.Space))
    (O_Y : V → Set (U × K)) (_hOYopen : ∀ v, IsOpen (O_Y v)) (hOYlf : LocallyFinite O_Y)
    (hOYsupp : ∀ v, tsupport (fun z ↦ (D.weights (f₁ z)).weights v) ⊆ O_Y v)
    (hOYinter : ∀ V₀ : Finset V, (⋂ v ∈ V₀, O_Y v) ⊆
      (fun z : U × K ↦ z.1.1) ⁻¹' (D.supportOpen V₀).1) :
    ∃ Q : U → Set U, (∀ y, IsOpen (Q y) ∧ y ∈ Q y) ∧
      ∀ (y₀ : U) (y₁ y₂ y : U) (w : K),
        y₁ ∈ Q y₀ → y₂ ∈ Q y₀ → y ∈ Q y₀ →
        ∀ S : Finset V,
          (∀ v ∈ S, (y₁, w) ∈ tsupport (fun z ↦ (D.weights (f₁ z)).weights v) ∨
                    (y₂, w) ∈ tsupport (fun z ↦ (D.weights (f₁ z)).weights v)) →
          y.1 ∈ (D.supportOpen S).1 := by
  classical
  let T (v : V) : Set (U × K) := tsupport (fun z ↦ (D.weights (f₁ z)).weights v)
  have hTclosed : ∀ v, IsClosed (T v) := fun v ↦ isClosed_tsupport _
  have hTlf : LocallyFinite T := hOYlf.subset hOYsupp
  have hQ_ex (y₀ : U) : ∃ Qy : Set U, IsOpen Qy ∧ y₀ ∈ Qy ∧
      ∀ (y₁ y₂ y : U) (w : K), y₁ ∈ Qy → y₂ ∈ Qy → y ∈ Qy →
        ∀ S : Finset V, (∀ v ∈ S, (y₁, w) ∈ T v ∨ (y₂, w) ∈ T v) → y.1 ∈ (D.supportOpen S).1 := by
    have hRect (w₀ : K) :
        ∃ (A : Set U) (B : Set K) (F : Finset V),
          IsOpen A ∧ y₀ ∈ A ∧ IsOpen B ∧ w₀ ∈ B ∧
          (∀ y ∈ A, y.1 ∈ (D.supportOpen F).1) ∧
          (∀ v ∉ F, Disjoint (A ×ˢ B) (T v)) := by
      obtain ⟨M, hMnhds, hMfin⟩ := hOYlf (y₀, w₀)
      obtain ⟨N, hNM, hNopen, hzwN⟩ := mem_nhds_iff.1 hMnhds
      let Vz : Finset V := hMfin.toFinset
      let F : Finset V := Vz.filter (fun v ↦ (y₀, w₀) ∈ O_Y v)
      have hy₀F : y₀.1 ∈ (D.supportOpen F).1 :=
        hOYinter F (Set.mem_iInter₂.2 fun v hv ↦ (Finset.mem_filter.1 hv).2)
      let C_out : Set (U × K) := ⋃ v : { v : V // v ∉ F }, T v.1
      have hC_out_closed : IsClosed C_out :=
        (hTlf.comp_injective Subtype.val_injective).isClosed_iUnion (fun v ↦ hTclosed v.1)
      have hnotC : (y₀, w₀) ∉ C_out := by
        rintro hmem
        obtain ⟨⟨v, hvNot⟩, hvT⟩ := Set.mem_iUnion.1 hmem
        have hvO : (y₀, w₀) ∈ O_Y v := hOYsupp v hvT
        have hvVz : v ∈ Vz := hMfin.mem_toFinset.2 ⟨(y₀, w₀), hvO, hNM hzwN⟩
        exact hvNot (Finset.mem_filter.2 ⟨hvVz, hvO⟩)
      have hopen : IsOpen ((Subtype.val ⁻¹' ((D.supportOpen F).1 : Set Y)) ×ˢ (Set.univ : Set K) ∩ C_outᶜ) :=
        (((D.supportOpen F).1.isOpen.preimage continuous_subtype_val).prod isOpen_univ).inter
          hC_out_closed.isOpen_compl
      obtain ⟨A, B, hAopen, hBopen, hy₀A, hw₀B, hABsub⟩ :=
        isOpen_prod_iff.1 hopen y₀ w₀ ⟨⟨hy₀F, trivial⟩, hnotC⟩
      refine ⟨A, B, F, hAopen, hy₀A, hBopen, hw₀B,
        fun y hy ↦ (hABsub (⟨hy, hw₀B⟩ : (y, w₀) ∈ A ×ˢ B)).1.1,
        fun v hvNot ↦ Set.disjoint_left.2 fun z hzAB hzT ↦
          (hABsub hzAB).2 (Set.mem_iUnion.2 ⟨⟨v, hvNot⟩, hzT⟩)⟩
    choose A B F hAopen hy₀A hBopen hw₀B hAsub hDisj using hRect
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover B hBopen
      (fun w _ ↦ Set.mem_iUnion.2 ⟨w, hw₀B w⟩)
    let Qy : Set U := ⋂ w₀ ∈ t, A w₀
    refine ⟨Qy, isOpen_biInter_finset fun w₀ _ ↦ hAopen w₀,
      Set.mem_iInter₂.2 fun w₀ _ ↦ hy₀A w₀, fun y₁ y₂ y w hy₁ hy₂ hy S hS ↦ ?_⟩
    obtain ⟨w₀, hw₀t, hwB⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ w))
    have hSF : S ⊆ F w₀ := by
      intro v hvS
      by_contra hvNot
      rcases hS v hvS with h1 | h2
      · exact Set.disjoint_left.1 (hDisj w₀ v hvNot) ⟨Set.mem_iInter₂.1 hy₁ w₀ hw₀t, hwB⟩ h1
      · exact Set.disjoint_left.1 (hDisj w₀ v hvNot) ⟨Set.mem_iInter₂.1 hy₂ w₀ hw₀t, hwB⟩ h2
    exact (D.supportOpen_antitone hSF) (hAsub w₀ y (Set.mem_iInter₂.1 hy w₀ hw₀t))
  choose Q hQopen hyQ hQprop using hQ_ex
  exact ⟨Q, fun y ↦ ⟨hQopen y, hyQ y⟩, hQprop⟩

/-- Deform an arbitrary continuous map `f : C(Z, D.Space)` (over paracompact Hausdorff `Z`) by a
straight-line homotopy to a locally-finite-support map `f₁ : C(Z, D.Space)`. -/
private theorem exists_straightDeformation_to_locallyFinite
    {Y : TopCat.{u}} {V : Type u} [LinearOrder V]
    (D : OrderedSupportData (paracompactOpens Y) V)
    {Z : Type u} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z]
    (f : C(Z, D.Space)) :
    ∃ (H : C(Z × I, D.Space)) (O' : V → Set Z),
      (∀ z t, RelativeRealization.base D.presheaf (H (z, t)) = RelativeRealization.base D.presheaf (f z)) ∧
      (∀ z, H (z, 0) = f z) ∧
      (∀ v, IsOpen (O' v)) ∧ LocallyFinite O' ∧
      (∀ v, ∀ z ∈ O' v, 0 < (D.weights (f z)).weights v) ∧
      (∀ v, tsupport (fun z ↦ (D.weights (H (z, 1))).weights v) ⊆ O' v) ∧
      (∀ V₀ : Finset V, (⋂ v ∈ V₀, O' v) ⊆
        (fun z ↦ RelativeRealization.base D.presheaf (f z)) ⁻¹' (D.supportOpen V₀).1) ∧
      (∀ z t v, (D.weights (H (z, t))).weights v =
        (1 - (t : ℝ)) * (D.weights (f z)).weights v + (t : ℝ) * (D.weights (H (z, 1))).weights v) := by
  let ι := cellularPresheafOfSupport_ι D.supportOpen (fun h ↦ D.supportOpen_antitone h)
  have : Mono ι := mono_cellularPresheafOfSupport_ι D.supportOpen (fun h ↦ D.supportOpen_antitone h)
  let O_pos : V → Set Z := fun v ↦ (fun z : Z ↦ (D.weights (f z)).weights v) ⁻¹' Set.Ioi 0
  have hOposOpen : ∀ v, IsOpen (O_pos v) := fun v ↦ by
    have hEq : (fun z : Z ↦ (D.weights (f z)).weights v) =
        fun z ↦ (relWeights ι (f z)).weights v := funext fun z ↦ by
      rw [relWeights_orderedSupportData]
    rw [show O_pos v = (fun z : Z ↦ (relWeights ι (f z)).weights v) ⁻¹' Set.Ioi 0 by simp [O_pos, hEq]]
    exact isOpen_Ioi.preimage ((continuous_relWeight ι v).comp f.continuous)
  have hOposCov : (⋃ v : V, O_pos v) = Set.univ := by
    ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_contra hAll; push Not at hAll
    have hZero : ∀ v, (D.weights (f z)).weights v = 0 := fun v ↦
      le_antisymm (not_lt.1 (hAll v)) ((D.weights (f z)).nonneg v)
    have htot := (D.weights (f z)).total
    rw [Finsupp.sum] at htot
    have hSum0 : ∑ v ∈ (D.weights (f z)).weights.support, (D.weights (f z)).weights v = 0 :=
      Finset.sum_eq_zero fun v _ ↦ hZero v
    linarith
  obtain ⟨O', hO'open, hO'cov, hO'lf, hO'sub⟩ := precise_refinement O_pos hOposOpen hOposCov
  obtain ⟨ρ, hρsub⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    isClosed_univ O' hO'open hO'lf (by rw [hO'cov])
  let g' : V → C(Z, ℝ) := fun v ↦ ρ v
  have hg'sum : ∀ z, ∑' v, g' v z = 1 := fun z ↦
    (tsum_eq_sum (s := ρ.finsupport z) fun v hv ↦ by
      by_contra hne; exact hv ((ρ.mem_finsupport z).2 hne)).trans (ρ.sum_finsupport (Set.mem_univ z))
  obtain ⟨H0, hHbase, hHweights⟩ := exists_locallyFinite_straightHomotopy ι paracompactOpens_inf_mem
    f O' hO'open hO'lf g' (fun v z ↦ ρ.nonneg v z) (fun v ↦ hρsub v) hg'sum
    (fun v z hz ↦ by rw [relWeights_orderedSupportData]; exact hO'sub v hz) (ContinuousMap.id I)
  let H : C(Z × I, D.Space) := H0
  have hH0 : ∀ z, H (z, 0) = f z := fun z ↦ by
    apply relSpace_ext ι paracompactOpens_inf_mem
    · exact hHbase z 0
    · apply StdSimplex.weights_inj.1; ext v
      have hw := hHweights z 0 v
      simp only [ContinuousMap.id_apply, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero] at hw
      exact hw
  have hH1 : ∀ z v, (D.weights (H (z, 1))).weights v = g' v z := fun z v ↦ by
    rw [← relWeights_orderedSupportData]
    have hw := hHweights z 1 v
    simp only [ContinuousMap.id_apply, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add] at hw
    exact hw
  refine ⟨H, O', hHbase, hH0, hO'open, hO'lf, fun v z hz ↦ hO'sub v hz,
    fun v ↦ ?_, fun V₀ z hz ↦ ?_, fun z t v ↦ ?_⟩
  · have hEq : (fun z ↦ (D.weights (H (z, 1))).weights v) = g' v := funext fun z ↦ hH1 z v
    rw [hEq]; exact hρsub v
  · rcases V₀.eq_empty_or_nonempty with rfl | hne
    · change RelativeRealization.base D.presheaf (f z) ∈ (D.supportOpen ∅).1
      rw [D.supportOpen_empty]; trivial
    · have hAllPos : ∀ v ∈ V₀, 0 < (relWeights ι (f z)).weights v := fun v hv ↦ by
        rw [relWeights_orderedSupportData]; exact hO'sub v (Set.mem_iInter₂.1 hz v hv)
      exact base_mem_support_of_pos_weights ι
        (cellularPresheafOfSupport_hasSupport D.supportOpen (fun h ↦ D.supportOpen_antitone h) V₀ hne)
        (f z) hAllPos
  · rw [← relWeights_orderedSupportData, ← relWeights_orderedSupportData, hH1 z v]
    exact hHweights z t v

omit [MetrizableSpace Y] in
/-- Case `n = 0` of cylinder lifting for `pullbackSlicePrecomp`. -/
private theorem cylinderLift_zero
    {p : C(X, Y)} (hp : IsProperMap p) (U : Opens Y)
    (hFine : IsFineHomotopyEquivalence (p.restrictPreimage U))
    {V : Type u} [LinearOrder V] (D : OrderedSupportData (paracompactOpens (TopCat.of Y)) V)
    (f : (∂Δ[0] : SSet.{u}) ⟶ sliceMappingSpace (Over.mk (Opens.inclusion' (X := TopCat.of Y) U)) D.obj)
    (g : (Δ[0] : SSet.{u}) ⟶ sliceMappingSpace
      (Over.mk (Opens.inclusion' (X := TopCat.of X) (preimageOpens p U) ≫ TopCat.ofHom p)) D.obj) :
    ∃ (H_top : (Δ[0] : SSet.{u}) ⟶ sliceMappingSpace (Over.mk (Opens.inclusion' (X := TopCat.of Y) U)) D.obj)
      (H_side : (∂Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶
        sliceMappingSpace (Over.mk (Opens.inclusion' (X := TopCat.of Y) U)) D.obj)
      (G : (Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶
        sliceMappingSpace
          (Over.mk (Opens.inclusion' (X := TopCat.of X) (preimageOpens p U) ≫ TopCat.ofHom p)) D.obj),
      SSet.ι₀ ≫ H_side = f ∧
      SSet.ι₁ ≫ H_side = ∂Δ[0].ι ≫ H_top ∧
      SSet.ι₀ ≫ G = g ∧
      SSet.ι₁ ≫ G = H_top ≫ pullbackSlicePrecomp p U D.obj ∧
      (∂Δ[0].ι ▷ (Δ[1] : SSet.{u})) ≫ G = H_side ≫ pullbackSlicePrecomp p U D.obj := by
  classical
  have : T2Space X := by let _ := metrizableSpaceMetric X; infer_instance
  have : ParacompactSpace X := by let _ := metrizableSpaceMetric X; infer_instance
  have : ParacompactSpace (preimageOpens p U) := by
    let _ := metrizableSpaceMetric X; infer_instance
  let pU : C(preimageOpens p U, U) := p.restrictPreimage U
  let ι := cellularPresheafOfSupport_ι D.supportOpen (fun h ↦ D.supportOpen_antitone h)
  have : Mono ι := mono_cellularPresheafOfSupport_ι D.supportOpen (fun h ↦ D.supportOpen_antitone h)
  let g₀ : SliceMappingSimplex
      (Over.mk (Opens.inclusion' (X := TopCat.of X) (preimageOpens p U) ≫ TopCat.ofHom p))
      D.obj ⦋0⦌ := SSet.yonedaEquiv g
  let g₀Map : C(preimageOpens p U × StdSimplex ℝ (Fin 1), D.Space) := g₀.1
  have : CompactSpace (StdSimplex ℝ (Fin 1)) := StdSimplex.compactSpace ℝ (Fin 1)
  have : T2Space (StdSimplex ℝ (Fin 1)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 1)).t2Space
  have : ParacompactSpace (preimageOpens p U × StdSimplex ℝ (Fin 1)) := inferInstance
  obtain ⟨H₁, W, hH₁base, hH₁0, hWopen, hWlf, _, hWsupp, hWinter, _⟩ :=
    exists_straightDeformation_to_locallyFinite D g₀Map
  let g₁ : C(preimageOpens p U × StdSimplex ℝ (Fin 1), D.Space) :=
    H₁.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))
  have hg₁_base : ∀ z, RelativeRealization.base D.presheaf (g₁ z) = p z.1.1 :=
    fun z ↦ (hH₁base z 1).trans (g₀.2 z)
  obtain ⟨Q, hQopen, hQprop⟩ := exists_supportControlCover_of_proper hp U D g₁ hg₁_base
    W hWopen hWlf hWsupp (fun V₀ z hz ↦ by
      have hbase : RelativeRealization.base D.presheaf (g₀Map z) = p z.1.1 := g₀.2 z
      change p z.1.1 ∈ (D.supportOpen V₀).1
      rw [← hbase]
      exact hWinter V₀ hz)
  obtain ⟨g_inv, hU, HX, hhU0, hhU1, hHX0, hHX1, hhUtrack, hHXtrack⟩ := hFine Q hQopen
  have hTlf : LocallyFinite fun v ↦ tsupport (fun z ↦ (D.weights (g₁ z)).weights v) :=
    hWlf.subset hWsupp
  -- Construct `H_top : C(U × |Δ^0|, D.Space)` by pulling back `g₁` along `g_inv`.
  let pullTop : C(U × StdSimplex ℝ (Fin 1), preimageOpens p U × StdSimplex ℝ (Fin 1)) :=
    ⟨fun z ↦ (g_inv z.1, z.2), (g_inv.continuous.comp continuous_fst).prodMk continuous_snd⟩
  let φTop (v : V) : C(U × StdSimplex ℝ (Fin 1), ℝ) :=
    ⟨fun z ↦ (D.weights (g₁ (pullTop z))).weights v, by
      have hEq : (fun z : U × StdSimplex ℝ (Fin 1) ↦ (D.weights (g₁ (pullTop z))).weights v) =
          fun z ↦ (relWeights ι (g₁ (pullTop z))).weights v := funext fun z ↦ by
        rw [relWeights_orderedSupportData]
      rw [hEq]
      exact (continuous_relWeight ι v).comp (g₁.continuous.comp pullTop.continuous)⟩
  obtain ⟨HtopMap, hHtopBase, hHtopWeights⟩ := exists_continuous_of_locallyFinite_tsupport D
    ⟨fun z : U × StdSimplex ℝ (Fin 1) ↦ z.1.1, continuous_subtype_val.comp continuous_fst⟩
    φTop
    (fun v z ↦ (D.weights _).nonneg v)
    (fun z ↦ by
      have htot := (D.weights (g₁ (pullTop z))).total
      rw [Finsupp.sum] at htot
      exact (tsum_eq_sum (s := (D.weights _).weights.support)
        (fun v hv ↦ Finsupp.notMem_support_iff.1 hv)).trans htot)
    ((locallyFinite_preimage_continuous pullTop.continuous hTlf).subset fun v ↦
      tsupport_comp_subset_preimage' pullTop.continuous (fun z ↦ (D.weights (g₁ z)).weights v))
    (fun ⟨y, w⟩ S hS ↦ by
      obtain ⟨y₀, hy₀⟩ := hhUtrack y
      have hyQ : y ∈ Q y₀ := hhU0 y ▸ hy₀ 0
      have hpgQ : pU (g_inv y) ∈ Q y₀ := hhU1 y ▸ hy₀ 1
      exact hQprop y₀ (pU (g_inv y)) (g_inv y) w hpgQ rfl S
        (fun v hv ↦ tsupport_comp_subset_preimage' pullTop.continuous
          (fun z ↦ (D.weights (g₁ z)).weights v) (hS v hv))
        y hyQ)
  -- Construct `G₂ : C((p⁻¹ U × |Δ^0|) × I, D.Space)` by pulling back `g₁` along `HX`.
  let pullHX : C((preimageOpens p U × StdSimplex ℝ (Fin 1)) × I,
      preimageOpens p U × StdSimplex ℝ (Fin 1)) :=
    ⟨fun q ↦ (HX (q.1.1, q.2), q.1.2),
      (HX.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst)⟩
  let φG₂ (v : V) : C((preimageOpens p U × StdSimplex ℝ (Fin 1)) × I, ℝ) :=
    ⟨fun q ↦ (D.weights (g₁ (pullHX q))).weights v, by
      have hEq : (fun q ↦ (D.weights (g₁ (pullHX q))).weights v) =
          fun q ↦ (relWeights ι (g₁ (pullHX q))).weights v := funext fun q ↦ by
        rw [relWeights_orderedSupportData]
      rw [hEq]
      exact (continuous_relWeight ι v).comp (g₁.continuous.comp pullHX.continuous)⟩
  obtain ⟨G₂, hG₂base, hG₂weights⟩ := exists_continuous_of_locallyFinite_tsupport D
    ⟨fun q : (preimageOpens p U × StdSimplex ℝ (Fin 1)) × I ↦ p q.1.1.1,
      p.continuous.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))⟩
    φG₂
    (fun v q ↦ (D.weights _).nonneg v)
    (fun q ↦ by
      have htot := (D.weights (g₁ (pullHX q))).total
      rw [Finsupp.sum] at htot
      exact (tsum_eq_sum (s := (D.weights _).weights.support)
        (fun v hv ↦ Finsupp.notMem_support_iff.1 hv)).trans htot)
    ((locallyFinite_preimage_continuous pullHX.continuous hTlf).subset fun v ↦
      tsupport_comp_subset_preimage' pullHX.continuous (fun z ↦ (D.weights (g₁ z)).weights v))
    (fun ⟨⟨x, w⟩, s⟩ S hS ↦ by
      obtain ⟨y₀, hy₀⟩ := hHXtrack x
      have hpxQ : pU x ∈ Q y₀ := hHX0 x ▸ hy₀ 0
      have hpHQ : pU (HX (x, s)) ∈ Q y₀ := hy₀ s
      exact hQprop y₀ (pU (HX (x, s))) (HX (x, s)) w hpHQ rfl S
        (fun v hv ↦ tsupport_comp_subset_preimage' pullHX.continuous
          (fun z ↦ (D.weights (g₁ z)).weights v) (hS v hv))
        (pU x) hpxQ)
  have hmatch : ∀ z, H₁ (z, 1) = G₂ (z, 0) := fun z ↦ by
    apply relSpace_ext ι paracompactOpens_inf_mem
    · exact ((hH₁base z 1).trans (g₀.2 z)).trans (hG₂base (z, 0)).symm
    · rw [relWeights_orderedSupportData, relWeights_orderedSupportData]
      apply StdSimplex.weights_inj.1; ext v
      rw [hG₂weights (z, 0) v]
      change (D.weights (g₁ z)).weights v = (D.weights (g₁ (HX (z.1, 0), z.2))).weights v
      rw [hHX0 z.1]
  let Gmap : C((preimageOpens p U × StdSimplex ℝ (Fin 1)) × I, D.Space) :=
    concatHomotopy H₁ G₂ hmatch
  have hGbase : ∀ z t, D.obj.hom (Gmap (z, t)) = p z.1.1 := fun z t ↦
    concatHomotopy_apply_eq (P := fun a ↦ RelativeRealization.base D.presheaf a = p z.1.1) hmatch
      (fun s ↦ (hH₁base z s).trans (g₀.2 z))
      (fun s ↦ hG₂base (z, s)) t
  let H_top : (Δ[0] : SSet.{u}) ⟶ sliceMappingSpace (Over.mk (Opens.inclusion' U)) D.obj :=
    SSet.yonedaEquiv.symm ⟨HtopMap, hHtopBase⟩
  let H_side : (∂Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶
      sliceMappingSpace (Over.mk (Opens.inclusion' U)) D.obj :=
    { app := fun _ ↦ ↾fun ab ↦ False.elim (by simpa using ab.1.2)
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro ab; exact False.elim (by simpa using ab.1.2) }
  let pObj : Over (TopCat.of Y) :=
    Over.mk (Opens.inclusion' (X := TopCat.of X) (preimageOpens p U) ≫ TopCat.ofHom p)
  let G : (Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ sliceMappingSpace pObj D.obj :=
    cylOfHomotopy (p := pObj) (q := D.obj) Gmap hGbase
  refine ⟨H_top, H_side, G, SSet.boundary.hom_ext₀, SSet.boundary.hom_ext₀, ?_, ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective; apply Subtype.ext; ext z
    exact (cylOfHomotopy_ι₀ (p := pObj) (q := D.obj) Gmap hGbase z).trans
      ((concatHomotopy_zero H₁ G₂ hmatch z).trans (hH₁0 z))
  · apply SSet.yonedaEquiv.injective; apply Subtype.ext; ext z
    have hHT : (SSet.yonedaEquiv (H_top ≫ pullbackSlicePrecomp p U D.obj)).1 z =
        HtopMap (pU z.1, z.2) := by
      rw [SSet.yonedaEquiv_comp]
      change (SSet.yonedaEquiv H_top).1 (pU z.1, z.2) = HtopMap (pU z.1, z.2)
      rw [Equiv.apply_symm_apply]; rfl
    rw [hHT]
    refine (cylOfHomotopy_ι₁ (p := pObj) (q := D.obj) Gmap hGbase z).trans
      ((concatHomotopy_one H₁ G₂ hmatch z).trans ?_)
    apply relSpace_ext ι paracompactOpens_inf_mem
    · exact (hG₂base (z, 1)).trans (hHtopBase (pU z.1, z.2)).symm
    · rw [relWeights_orderedSupportData, relWeights_orderedSupportData]
      apply StdSimplex.weights_inj.1; ext v
      rw [hG₂weights (z, 1) v, hHtopWeights (pU z.1, z.2) v]
      change (D.weights (g₁ (HX (z.1, 1), z.2))).weights v =
        (D.weights (g₁ (g_inv (pU z.1), z.2))).weights v
      rw [hHX1 z.1]; rfl
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro ab
    exact False.elim (by simpa using ab.1.2)

/-- Phase 1 of case `n = m + 1`: deform `(f₀, g₀)` into locally-finite-support maps `(f₁, g₁)`
compatibly along the boundary `∂Δ^{m+1}`. -/
private theorem phase1_locallyFinite_deformation
    (p : C(X, Y)) (U : Opens Y)
    {V : Type u} [LinearOrder V] (D : OrderedSupportData (paracompactOpens (TopCat.of Y)) V)
    (m : ℕ)
    (f₀ : C(U × boundarySubset (m + 1), D.Space))
    (hf₀_base : ∀ z, RelativeRealization.base D.presheaf (f₀ z) = z.1.1)
    (g₀Map : C(preimageOpens p U × StdSimplex ℝ (Fin (m + 2)), D.Space))
    (hg₀_base : ∀ z, RelativeRealization.base D.presheaf (g₀Map z) = p z.1.1)
    (hfg_pt : ∀ (x : preimageOpens p U) (w : boundarySubset (m + 1)),
      g₀Map (x, w.1) = f₀ (p.restrictPreimage U x, w)) :
    ∃ (Hside₁ : C((U × boundarySubset (m + 1)) × I, D.Space))
      (G₁ : C((preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) × I, D.Space))
      (O_Y : V → Set (U × boundarySubset (m + 1)))
      (W : V → Set (preimageOpens p U × StdSimplex ℝ (Fin (m + 2)))),
      (∀ z t, RelativeRealization.base D.presheaf (Hside₁ (z, t)) = z.1.1) ∧
      (∀ z, Hside₁ (z, 0) = f₀ z) ∧
      (∀ z t, RelativeRealization.base D.presheaf (G₁ (z, t)) = p z.1.1) ∧
      (∀ z, G₁ (z, 0) = g₀Map z) ∧
      (∀ x (w : boundarySubset (m + 1)) t, G₁ ((x, w.1), t) = Hside₁ ((p.restrictPreimage U x, w), t)) ∧
      (∀ v, IsOpen (O_Y v)) ∧ LocallyFinite O_Y ∧
      (∀ v, tsupport (fun z ↦ (D.weights (Hside₁ (z, 1))).weights v) ⊆ O_Y v) ∧
      (∀ V₀ : Finset V, (⋂ v ∈ V₀, O_Y v) ⊆ (fun z : U × boundarySubset (m + 1) ↦ z.1.1) ⁻¹' (D.supportOpen V₀).1) ∧
      (∀ v, IsOpen (W v)) ∧ LocallyFinite W ∧
      (∀ v, tsupport (fun z ↦ (D.weights (G₁ (z, 1))).weights v) ⊆ W v) ∧
      (∀ V₀ : Finset V, (⋂ v ∈ V₀, W v) ⊆ (fun z : preimageOpens p U × StdSimplex ℝ (Fin (m + 2)) ↦ p z.1.1) ⁻¹' (D.supportOpen V₀).1) := by
  classical
  have : T2Space X := by let _ := metrizableSpaceMetric X; infer_instance
  have : T2Space Y := by let _ := metrizableSpaceMetric Y; infer_instance
  have : ParacompactSpace (preimageOpens p U) := by
    let _ := metrizableSpaceMetric X; infer_instance
  have : ParacompactSpace U := by
    let _ := metrizableSpaceMetric Y; infer_instance
  let pU : C(preimageOpens p U, U) := p.restrictPreimage U
  have : CompactSpace (StdSimplex ℝ (Fin (m + 2))) := StdSimplex.compactSpace ℝ (Fin (m + 2))
  have : T2Space (StdSimplex ℝ (Fin (m + 2))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 2))).t2Space
  have : CompactSpace (boundarySubset (m + 1)) :=
    isCompact_iff_compactSpace.1 (isClosed_boundarySubset (m + 1)).isCompact
  have : T2Space (boundarySubset (m + 1)) := inferInstance
  have : ParacompactSpace (U × boundarySubset (m + 1)) := inferInstance
  have : ParacompactSpace (preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) := inferInstance
  -- Phase 1a: deform `f₀` to `f₁ ∈ Map^0(U × ∂Δ^{m+1})` via `S_Y`, extend to `Δ^{m+1}` via `retractSimplexCylinder`.
  obtain ⟨S_Y, O_Y, hSYbase, hSY0, hOYopen, hOYlf, _, hOYsupp, hOYinter, _⟩ :=
    exists_straightDeformation_to_locallyFinite D f₀
  let f₁ : C(U × boundarySubset (m + 1), D.Space) :=
    S_Y.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))
  have hf₁_base : ∀ z, RelativeRealization.base D.presheaf (f₁ z) = z.1.1 :=
    fun z ↦ (hSYbase z 1).trans (hf₀_base z)
  let G₁a_fun : (preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) × I → D.Space := fun q ↦
    let r := retractSimplexCylinder m (q.1.2, q.2)
    if h : r.1 ∈ boundarySubset (m + 1) then S_Y ((pU q.1.1, ⟨r.1, h⟩), r.2)
    else g₀Map (q.1.1, r.1)
  have hG₁a_cont : Continuous G₁a_fun := by
    let ret : C((preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) × I,
        StdSimplex ℝ (Fin (m + 2)) × I) :=
      (retractSimplexCylinder m).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd |> ContinuousMap.mk _)
    let C₁ : Set ((preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) × I) :=
      { q | (ret q).1 ∈ boundarySubset (m + 1) }
    let C₂ : Set ((preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) × I) :=
      { q | (ret q).2 = 0 }
    have hC₁ : IsClosed C₁ := (isClosed_boundarySubset (m + 1)).preimage (continuous_fst.comp ret.continuous)
    have hC₂ : IsClosed C₂ := isClosed_singleton.preimage (continuous_snd.comp ret.continuous)
    have hcov : C₁ ∪ C₂ = Set.univ := by
      ext q; simp only [C₁, C₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (retractSimplexCylinder_mem m (q.1.2, q.2)).symm
    have hf₁c : ContinuousOn G₁a_fun C₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      let toSY : C(C₁, (U × boundarySubset (m + 1)) × I) :=
        ⟨fun q ↦ ((pU q.1.1.1, ⟨(ret q.1).1, q.2⟩), (ret q.1).2),
          ((pU.continuous.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).prodMk
            (Continuous.subtype_mk (continuous_fst.comp (ret.continuous.comp continuous_subtype_val)) _)).prodMk
            (continuous_snd.comp (ret.continuous.comp continuous_subtype_val))⟩
      have heq : C₁.domRestrict G₁a_fun = S_Y.comp toSY := by
        funext q; dsimp only [Set.domRestrict, G₁a_fun, toSY, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        split_ifs with h
        · rfl
        · exact absurd q.2 h
      rw [heq]; exact (S_Y.comp toSY).continuous
    have hf₂c : ContinuousOn G₁a_fun C₂ := by
      have heq : Set.EqOn G₁a_fun (fun q ↦ g₀Map (q.1.1, (ret q).1)) C₂ := fun q hq ↦ by
        dsimp only [G₁a_fun]
        split_ifs with h
        · change S_Y ((pU q.1.1, ⟨(ret q).1, h⟩), (ret q).2) = g₀Map (q.1.1, (ret q).1)
          rw [hq, hSY0]
          exact (hfg_pt q.1.1 ⟨(ret q).1, h⟩).symm
        · rfl
      exact (g₀Map.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp ret.continuous))).continuousOn.congr heq
    rw [← continuousOn_univ, ← hcov]
    exact hf₁c.union_of_isClosed hf₂c hC₁ hC₂
  let G₁a : C((preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) × I, D.Space) := ⟨G₁a_fun, hG₁a_cont⟩
  have hG₁a_base : ∀ z t, RelativeRealization.base D.presheaf (G₁a (z, t)) = p z.1.1 := fun z t ↦ by
    dsimp only [G₁a, ContinuousMap.coe_mk, G₁a_fun]
    split_ifs with h
    · exact (hSYbase _ _).trans (hf₀_base _)
    · exact hg₀_base _
  have hG₁a_zero : ∀ z, G₁a (z, 0) = g₀Map z := fun z ↦ by
    dsimp only [G₁a, ContinuousMap.coe_mk, G₁a_fun]
    rw [retractSimplexCylinder_zero]
    split_ifs with h
    · rw [hSY0]
      exact (hfg_pt z.1 ⟨z.2, h⟩).symm
    · rfl
  have hG₁a_bdry : ∀ x (w : boundarySubset (m + 1)) t, G₁a ((x, w.1), t) = S_Y ((pU x, w), t) := by
    intro x w t
    dsimp only [G₁a, ContinuousMap.coe_mk, G₁a_fun]
    rw [retractSimplexCylinder_of_mem_boundary m w.2 t]
    split_ifs with h
    · rfl
    · exact absurd w.2 h
  let g_tilde : C(preimageOpens p U × StdSimplex ℝ (Fin (m + 2)), D.Space) :=
    G₁a.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))
  have hgt_base : ∀ z, RelativeRealization.base D.presheaf (g_tilde z) = p z.1.1 :=
    fun z ↦ hG₁a_base z 1
  have hgt_bdry : ∀ x (w : boundarySubset (m + 1)), g_tilde (x, w.1) = f₁ (pU x, w) :=
    fun x w ↦ hG₁a_bdry x w 1
  -- Phase 1b: 3-zone radial collar deforming `g_tilde` rel `∂Δ^{m+1}` to `g₁ ∈ Map^0`.
  obtain ⟨H_lf, O_X, hHlf_base, hHlf_0, hOXopen, hOXlf, hOXpos, hOXsupp, hOXinter, hHlf_weights⟩ :=
    exists_straightDeformation_to_locallyFinite D g_tilde
  let τ_collar : C(StdSimplex ℝ (Fin (m + 2)) × I, I) :=
    ⟨fun q ↦ ⟨(q.2 : ℝ) * min (3 * (1 - simplexRadius m q.1)) 1,
        mul_nonneg q.2.2.1 (le_min (mul_nonneg (by norm_num) (sub_nonneg.2 (simplexRadius_le_one m q.1))) zero_le_one),
        (mul_le_mul_of_nonneg_right q.2.2.2
          (le_min (mul_nonneg (by norm_num) (sub_nonneg.2 (simplexRadius_le_one m q.1))) zero_le_one)).trans
          (by simp)⟩,
      Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).mul
        ((continuous_const.mul (continuous_const.sub ((continuous_simplexRadius m).comp continuous_fst))).min
          continuous_const)) _⟩
  let G₁b : C((preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) × I, D.Space) :=
    H_lf.comp ((((continuous_fst.comp continuous_fst).prodMk
      ((radialScale m).continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).prodMk
      (τ_collar.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) |>
      ContinuousMap.mk _)
  have hG₁b_base : ∀ z t, RelativeRealization.base D.presheaf (G₁b (z, t)) = p z.1.1 :=
    fun z t ↦ (hHlf_base _ _).trans (hgt_base _)
  have hG₁b_zero : ∀ z, G₁b (z, 0) = g_tilde z := fun z ↦ by
    change H_lf ((z.1, radialScale m (z.2, 0)), τ_collar (z.2, 0)) = g_tilde z
    have hτ0 : τ_collar (z.2, 0) = 0 := Subtype.ext (by change ((0 : I) : ℝ) * _ = 0; simp)
    rw [radialScale_zero, hτ0, hHlf_0]
  have hG₁b_bdry : ∀ x (w : boundarySubset (m + 1)) t, G₁b ((x, w.1), t) = f₁ (pU x, w) := by
    intro x w t
    change H_lf ((x, radialScale m (w.1, t)), τ_collar (w.1, t)) = f₁ (pU x, w)
    have hr1 : simplexRadius m w.1 = 1 := (simplexRadius_eq_one_iff m w.1).2 w.2
    have hτ0 : τ_collar (w.1, t) = 0 := Subtype.ext (by
      change (t : ℝ) * min (3 * (1 - simplexRadius m w.1)) 1 = 0
      rw [hr1]; norm_num)
    rw [radialScale_of_mem_boundary m w.2 t, hτ0, hHlf_0, hgt_bdry]
  let g₁ : C(preimageOpens p U × StdSimplex ℝ (Fin (m + 2)), D.Space) :=
    G₁b.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))
  -- Witness `g₁ ∈ Map^0` using the 3-zone open sets `W_v`.
  let scale1 : C(preimageOpens p U × StdSimplex ℝ (Fin (m + 2)),
      preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) :=
    ⟨fun z ↦ (z.1, radialScale m (z.2, 1)),
      continuous_fst.prodMk ((radialScale m).continuous.comp (continuous_snd.prodMk continuous_const))⟩
  let U_inner : Set (preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) :=
    { z | simplexRadius m z.2 < 2 / 3 }
  let U_outer : Set (preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) :=
    { z | (1 / 2 : ℝ) < simplexRadius m z.2 }
  have hUinner_open : IsOpen U_inner :=
    isOpen_lt ((continuous_simplexRadius m).comp continuous_snd) continuous_const
  have hUouter_open : IsOpen U_outer :=
    isOpen_lt continuous_const ((continuous_simplexRadius m).comp continuous_snd)
  let φ_out : C(U_outer, U × boundarySubset (m + 1)) :=
    ⟨fun z ↦ (pU z.1.1, ⟨radialScale m (z.1.2, 1), radialScale_one_mem_boundary m z.2.le⟩),
      (pU.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (Continuous.subtype_mk ((radialScale m).continuous.comp
          ((continuous_snd.comp continuous_subtype_val).prodMk continuous_const)) _)⟩
  let W_outer (v : V) : Set (preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) :=
    Subtype.val '' (φ_out ⁻¹' O_Y v)
  have hWouter_open (v : V) : IsOpen (W_outer v) :=
    hUouter_open.isOpenMap_subtype_val _ ((hOYopen v).preimage φ_out.continuous)
  have hWouter_lf : LocallyFinite W_outer := by
    intro z₀
    by_cases hr : (1 / 2 : ℝ) ≤ simplexRadius m z₀.2
    · let U_closed : Set (preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) :=
        { z | (1 / 2 : ℝ) ≤ simplexRadius m z.2 }
      let φ_cl : C(U_closed, U × boundarySubset (m + 1)) :=
        ⟨fun z ↦ (pU z.1.1, ⟨radialScale m (z.1.2, 1), radialScale_one_mem_boundary m z.2⟩),
          (pU.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
            (Continuous.subtype_mk ((radialScale m).continuous.comp
              ((continuous_snd.comp continuous_subtype_val).prodMk continuous_const)) _)⟩
      obtain ⟨N_cl, hNcl_nhds, hNcl_fin⟩ :=
        locallyFinite_preimage_continuous φ_cl.continuous hOYlf ⟨z₀, hr⟩
      rw [nhds_induced] at hNcl_nhds
      obtain ⟨M, hMnhds, hMsub⟩ := hNcl_nhds
      refine ⟨M, hMnhds, hNcl_fin.subset fun v ⟨z, hzW, hzM⟩ ↦ ?_⟩
      obtain ⟨⟨z', hz'out⟩, hz'O, rfl⟩ := hzW
      have hz'le : (1 / 2 : ℝ) ≤ simplexRadius m z'.2 := le_of_lt hz'out
      exact ⟨⟨z', hz'le⟩, hz'O, hMsub hzM⟩
    · push Not at hr
      refine ⟨{ z | simplexRadius m z.2 < 1 / 2 },
        (isOpen_lt ((continuous_simplexRadius m).comp continuous_snd) continuous_const).mem_nhds hr,
        Set.finite_empty.subset fun v ⟨z, hzW, hzlt⟩ ↦ ?_⟩
      obtain ⟨⟨z', hz'out⟩, _, rfl⟩ := hzW
      have h1 : (1 / 2 : ℝ) < simplexRadius m z'.2 := hz'out
      have h2 : simplexRadius m z'.2 < 1 / 2 := hzlt
      linarith
  let W (v : V) : Set (preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) :=
    (U_inner ∩ scale1 ⁻¹' O_X v) ∪ W_outer v
  have hWopen (v : V) : IsOpen (W v) :=
    (hUinner_open.inter ((hOXopen v).preimage scale1.continuous)).union (hWouter_open v)
  have hWlf : LocallyFinite W := by
    have h1 : LocallyFinite (fun v ↦ U_inner ∩ scale1 ⁻¹' O_X v) :=
      (locallyFinite_preimage_continuous scale1.continuous hOXlf).subset
        (fun v ↦ Set.inter_subset_right)
    intro z
    obtain ⟨M₁, hM₁, hfin₁⟩ := h1 z
    obtain ⟨M₂, hM₂, hfin₂⟩ := hWouter_lf z
    refine ⟨M₁ ∩ M₂, Filter.inter_mem hM₁ hM₂, (hfin₁.union hfin₂).subset fun v ⟨x, hxW, hxM⟩ ↦ ?_⟩
    rcases hxW with hx1 | hx2
    · exact Or.inl ⟨x, hx1, hxM.1⟩
    · exact Or.inr ⟨x, hx2, hxM.2⟩
  have hOuterIncl : ∀ (v : V) (z : U_outer), scale1 z.1 ∈ O_X v → φ_out z ∈ O_Y v := by
    intro v z hOX
    have hpos : 0 < (D.weights (g_tilde (scale1 z.1))).weights v := hOXpos v (scale1 z.1) hOX
    have hbd : g_tilde (scale1 z.1) = f₁ (φ_out z) :=
      hgt_bdry z.1.1 ⟨radialScale m (z.1.2, 1), radialScale_one_mem_boundary m z.2.le⟩
    rw [hbd] at hpos
    exact hOYsupp v (subset_tsupport _ hpos.ne')
  have hWsupp : ∀ v, tsupport (fun z ↦ (D.weights (g₁ z)).weights v) ⊆ W v := by
    intro v z₀ hz₀
    by_cases hr : simplexRadius m z₀.2 < 2 / 3
    · left
      refine ⟨hr, ?_⟩
      apply hOXsupp v
      have hEq_on : Set.EqOn (fun z ↦ (D.weights (g₁ z)).weights v)
          (fun z ↦ (D.weights (H_lf (scale1 z, 1))).weights v) U_inner := by
        intro z hz
        have hτ1 : τ_collar (z.2, 1) = 1 := Subtype.ext (by
          change ((1 : I) : ℝ) * min (3 * (1 - simplexRadius m z.2)) 1 = 1
          rw [Set.Icc.coe_one, one_mul, min_eq_right (by linarith [show simplexRadius m z.2 < 2 / 3 from hz])])
        change (D.weights (H_lf (scale1 z, τ_collar (z.2, 1)))).weights v = _
        rw [hτ1]
      have hz₀_ts : z₀ ∈ tsupport (fun z ↦ (D.weights (H_lf (scale1 z, 1))).weights v) := by
        rw [tsupport, mem_closure_iff_nhds] at hz₀ ⊢
        intro N hN
        obtain ⟨z, hzNU, hzPos⟩ := hz₀ (N ∩ U_inner) (Filter.inter_mem hN (hUinner_open.mem_nhds hr))
        refine ⟨z, hzNU.1, ?_⟩
        change (D.weights (H_lf (scale1 z, 1))).weights v ≠ 0
        have hEq := hEq_on hzNU.2
        dsimp only at hEq
        rw [← hEq]
        exact hzPos
      exact tsupport_comp_subset_preimage' scale1.continuous
        (fun z ↦ (D.weights (H_lf (z, 1))).weights v) hz₀_ts
    · right
      push Not at hr
      have hout : z₀ ∈ U_outer := by change (1 / 2 : ℝ) < simplexRadius m z₀.2; linarith
      refine ⟨⟨z₀, hout⟩, ?_, rfl⟩
      by_contra hnotOY
      have hnotTs : φ_out ⟨z₀, hout⟩ ∉ tsupport (fun z ↦ (D.weights (f₁ z)).weights v) :=
        fun h ↦ hnotOY (hOYsupp v h)
      let M : Set (preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) :=
        Subtype.val '' (φ_out ⁻¹' (tsupport (fun z ↦ (D.weights (f₁ z)).weights v))ᶜ)
      have hMopen : IsOpen M := hUouter_open.isOpenMap_subtype_val _
        ((isClosed_tsupport _).isOpen_compl.preimage φ_out.continuous)
      have hz₀M : z₀ ∈ M := ⟨⟨z₀, hout⟩, hnotTs, rfl⟩
      have hZeroOn : ∀ z ∈ M, (D.weights (g₁ z)).weights v = 0 := by
        rintro _ ⟨z, hzM, rfl⟩
        have hf1_zero : (D.weights (f₁ (φ_out z))).weights v = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun z ↦ (D.weights (f₁ z)).weights v) hzM
        have hgt_zero : (D.weights (g_tilde (scale1 z.1))).weights v = 0 := by
          have hbd : g_tilde (scale1 z.1) = f₁ (φ_out z) :=
            hgt_bdry z.1.1 ⟨radialScale m (z.1.2, 1), radialScale_one_mem_boundary m z.2.le⟩
          rw [hbd, hf1_zero]
        have hnotOX : scale1 z.1 ∉ O_X v := fun hOX ↦ by
          have := hOXpos v (scale1 z.1) hOX; linarith
        have hHlf1_zero : (D.weights (H_lf (scale1 z.1, 1))).weights v = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun z ↦ (D.weights (H_lf (z, 1))).weights v)
            (fun h ↦ hnotOX (hOXsupp v h))
        change (D.weights (H_lf (scale1 z.1, τ_collar (z.1.2, 1)))).weights v = 0
        rw [hHlf_weights, hgt_zero, hHlf1_zero]
        ring
      rw [tsupport, mem_closure_iff_nhds] at hz₀
      obtain ⟨z, hzM, hzNe⟩ := hz₀ M (hMopen.mem_nhds hz₀M)
      exact hzNe (hZeroOn z hzM)
  have hWinter : ∀ V₀ : Finset V, (⋂ v ∈ V₀, W v) ⊆
      (fun z : preimageOpens p U × StdSimplex ℝ (Fin (m + 2)) ↦ p z.1.1) ⁻¹' (D.supportOpen V₀).1 := by
    intro V₀ z hz
    by_cases hout : (1 / 2 : ℝ) < simplexRadius m z.2
    · have hmemY : φ_out ⟨z, hout⟩ ∈ ⋂ v ∈ V₀, O_Y v := by
        rw [Set.mem_iInter₂]
        intro v hv
        rcases Set.mem_iInter₂.1 hz v hv with ⟨_, hOX⟩ | ⟨z', hz'O, hzeq⟩
        · exact hOuterIncl v ⟨z, hout⟩ hOX
        · have : z' = ⟨z, hout⟩ := Subtype.ext hzeq
          rwa [← this]
      have hres := hOYinter V₀ hmemY
      change RelativeRealization.base D.presheaf (f₀ (φ_out ⟨z, hout⟩)) ∈ (D.supportOpen V₀).1 at hres
      rw [hf₀_base] at hres
      exact hres
    · push Not at hout
      have hmemX : scale1 z ∈ ⋂ v ∈ V₀, O_X v := by
        rw [Set.mem_iInter₂]
        intro v hv
        rcases Set.mem_iInter₂.1 hz v hv with ⟨_, hOX⟩ | ⟨z', _, hzeq⟩
        · exact hOX
        · exfalso; have hz'gt : (1 / 2 : ℝ) < simplexRadius m z'.1.2 := z'.2; rw [hzeq] at hz'gt; linarith
      have hres := hOXinter V₀ hmemX
      change RelativeRealization.base D.presheaf (g_tilde (scale1 z)) ∈ (D.supportOpen V₀).1 at hres
      rw [hgt_base] at hres
      exact hres
  let Hside_f₁ : C((U × boundarySubset (m + 1)) × I, D.Space) := f₁.comp ContinuousMap.fst
  have hm1 : ∀ z, G₁a (z, 1) = G₁b (z, 0) := fun z ↦ (hG₁b_zero z).symm
  have hms1 : ∀ z, S_Y (z, 1) = Hside_f₁ (z, 0) := fun _ ↦ rfl
  let Hside₁ := concatHomotopy S_Y Hside_f₁ hms1
  let G₁ := concatHomotopy G₁a G₁b hm1
  refine ⟨Hside₁, G₁, O_Y, W, ?_, ?_, ?_, ?_, ?_, hOYopen, hOYlf, ?_, ?_, hWopen, hWlf, ?_, hWinter⟩
  · intro z t
    exact concatHomotopy_apply_eq (P := fun a ↦ RelativeRealization.base D.presheaf a = z.1.1) hms1
      (fun s ↦ (hSYbase z s).trans (hf₀_base z)) (fun _ ↦ hf₁_base z) t
  · intro z; exact (concatHomotopy_zero S_Y Hside_f₁ hms1 z).trans (hSY0 z)
  · intro z t
    exact concatHomotopy_apply_eq (P := fun a ↦ RelativeRealization.base D.presheaf a = p z.1.1) hm1
      (fun s ↦ hG₁a_base z s) (fun s ↦ hG₁b_base z s) t
  · intro z; exact (concatHomotopy_zero G₁a G₁b hm1 z).trans (hG₁a_zero z)
  · intro x w t
    dsimp only [G₁, Hside₁, concatHomotopy, ContinuousMap.coe_mk]
    split_ifs
    · exact hG₁a_bdry x w _
    · exact hG₁b_bdry x w _
  · intro v
    have hEq : (fun z ↦ (D.weights (Hside₁ (z, 1))).weights v) = fun z ↦ (D.weights (S_Y (z, 1))).weights v :=
      funext fun z ↦ congrArg (fun a ↦ (D.weights a).weights v) (concatHomotopy_one S_Y Hside_f₁ hms1 z)
    rw [hEq]; exact hOYsupp v
  · intro V₀ z hz
    have hres := hOYinter V₀ hz
    change z.1.1 ∈ (D.supportOpen V₀).1
    rwa [← hf₀_base z]
  · intro v
    have hEq : (fun z ↦ (D.weights (G₁ (z, 1))).weights v) = fun z ↦ (D.weights (g₁ z)).weights v :=
      funext fun z ↦ congrArg (fun a ↦ (D.weights a).weights v) (concatHomotopy_one G₁a G₁b hm1 z)
    rw [hEq]; exact hWsupp v

omit [MetrizableSpace X] in
/-- Phase 2 of case `n = m + 1`: lift locally-finite-support `(f₁, g₁)` across a fine homotopy
equivalence `p.restrictPreimage U` to a map `HtopMap` on `U × |Δ^{m+1}|`. -/
private theorem phase2_fine_homotopy_lift
    {p : C(X, Y)} (hp : IsProperMap p) (U : Opens Y)
    (hFine : IsFineHomotopyEquivalence (p.restrictPreimage U))
    {V : Type u} [LinearOrder V] (D : OrderedSupportData (paracompactOpens (TopCat.of Y)) V)
    (m : ℕ)
    (f₁ : C(U × boundarySubset (m + 1), D.Space))
    (hf₁_base : ∀ z, RelativeRealization.base D.presheaf (f₁ z) = z.1.1)
    (g₁ : C(preimageOpens p U × StdSimplex ℝ (Fin (m + 2)), D.Space))
    (hg₁_base : ∀ z, RelativeRealization.base D.presheaf (g₁ z) = p z.1.1)
    (hg₁_bdry : ∀ x (w : boundarySubset (m + 1)), g₁ (x, w.1) = f₁ (p.restrictPreimage U x, w))
    (O_Y : V → Set (U × boundarySubset (m + 1)))
    (hOYopen : ∀ v, IsOpen (O_Y v)) (hOYlf : LocallyFinite O_Y)
    (hOYsupp : ∀ v, tsupport (fun z ↦ (D.weights (f₁ z)).weights v) ⊆ O_Y v)
    (hOYinter : ∀ V₀ : Finset V, (⋂ v ∈ V₀, O_Y v) ⊆ (fun z : U × boundarySubset (m + 1) ↦ z.1.1) ⁻¹' (D.supportOpen V₀).1)
    (W : V → Set (preimageOpens p U × StdSimplex ℝ (Fin (m + 2))))
    (hWopen : ∀ v, IsOpen (W v)) (hWlf : LocallyFinite W)
    (hWsupp : ∀ v, tsupport (fun z ↦ (D.weights (g₁ z)).weights v) ⊆ W v)
    (hWinter : ∀ V₀ : Finset V, (⋂ v ∈ V₀, W v) ⊆ (fun z : preimageOpens p U × StdSimplex ℝ (Fin (m + 2)) ↦ p z.1.1) ⁻¹' (D.supportOpen V₀).1) :
    ∃ (HtopMap : C(U × StdSimplex ℝ (Fin (m + 2)), D.Space))
      (Hside₂ : C((U × boundarySubset (m + 1)) × I, D.Space))
      (G₂ : C((preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) × I, D.Space)),
      (∀ z, RelativeRealization.base D.presheaf (HtopMap z) = z.1.1) ∧
      (∀ z t, RelativeRealization.base D.presheaf (Hside₂ (z, t)) = z.1.1) ∧
      (∀ z, Hside₂ (z, 0) = f₁ z) ∧
      (∀ z, Hside₂ (z, 1) = HtopMap (z.1, z.2.1)) ∧
      (∀ z t, RelativeRealization.base D.presheaf (G₂ (z, t)) = p z.1.1) ∧
      (∀ z, G₂ (z, 0) = g₁ z) ∧
      (∀ z, G₂ (z, 1) = HtopMap (p.restrictPreimage U z.1, z.2)) ∧
      (∀ x (w : boundarySubset (m + 1)) t, G₂ ((x, w.1), t) = Hside₂ ((p.restrictPreimage U x, w), t)) := by
  have : MetrizableSpace U := by let _ := metrizableSpaceMetric Y; infer_instance
  have : CompactSpace (StdSimplex ℝ (Fin (m + 2))) := StdSimplex.compactSpace ℝ (Fin (m + 2))
  have : CompactSpace (boundarySubset (m + 1)) :=
    isCompact_iff_compactSpace.1 (isClosed_boundarySubset (m + 1)).isCompact
  let pU : C(preimageOpens p U, U) := p.restrictPreimage U
  let ι := cellularPresheafOfSupport_ι D.supportOpen (fun h ↦ D.supportOpen_antitone h)
  have : Mono ι := mono_cellularPresheafOfSupport_ι D.supportOpen (fun h ↦ D.supportOpen_antitone h)
  obtain ⟨Q₁, hQ₁open, hQ₁prop⟩ := exists_supportControlCover_of_proper hp U D g₁ hg₁_base
    W hWopen hWlf hWsupp hWinter
  obtain ⟨Q₂, hQ₂open, hQ₂prop⟩ := exists_boundaryConvexCover U D f₁
    O_Y hOYopen hOYlf hOYsupp hOYinter
  let Q (y : U) : Set U := Q₁ y ∩ Q₂ y
  have hQopen (y : U) : IsOpen (Q y) ∧ y ∈ Q y :=
    ⟨(hQ₁open y).1.inter (hQ₂open y).1, (hQ₁open y).2, (hQ₂open y).2⟩
  obtain ⟨𝒰, h𝒰open, h𝒰star⟩ := exists_starRefinement_metrizable Q hQopen
  obtain ⟨g_inv, hU, HX, hhU0, hhU1, hHX0, hHX1, hhUtrack, hHXtrack⟩ := hFine 𝒰 h𝒰open
  have hTlf_g₁ : LocallyFinite fun v ↦ tsupport (fun z ↦ (D.weights (g₁ z)).weights v) :=
    hWlf.subset hWsupp
  have hTlf_f₁ : LocallyFinite fun v ↦ tsupport (fun z ↦ (D.weights (f₁ z)).weights v) :=
    hOYlf.subset hOYsupp
  -- Helper: star-refinement puts `y` and `hU(y, s)` in a single `Q c`, and puts `pU x`, `pU(HX(x, s))`, `hU(pU x, s)` in a single `Q c`.
  have hTrackY : ∀ y : U, ∃ c : U, ∀ s : I, hU (y, s) ∈ Q c := by
    intro y
    obtain ⟨y₁, hy₁⟩ := hhUtrack y
    have hy_mem : y ∈ 𝒰 y₁ := hhU0 y ▸ hy₁ 0
    obtain ⟨c, hc⟩ := h𝒰star y
    exact ⟨c, fun s ↦ hc y₁ hy_mem (hy₁ s)⟩
  have hTrackBoth : ∀ x : preimageOpens p U, ∃ c : U,
      (∀ s : I, hU (pU x, s) ∈ Q c) ∧ (∀ s : I, pU (HX (x, s)) ∈ Q c) := by
    intro x
    obtain ⟨y₁, hy₁⟩ := hhUtrack (pU x)
    obtain ⟨y₂, hy₂⟩ := hHXtrack x
    have h1 : pU x ∈ 𝒰 y₁ := hhU0 (pU x) ▸ hy₁ 0
    have h2 : pU x ∈ 𝒰 y₂ := hHX0 x ▸ hy₂ 0
    obtain ⟨c, hc⟩ := h𝒰star (pU x)
    exact ⟨c, fun s ↦ hc y₁ h1 (hy₁ s), fun s ↦ hc y₂ h2 (hy₂ s)⟩
  -- Build `HtopMap : C(U × |Δ^{m+1}|, D.Space)` from `g₁` and `g_inv`.
  let pullTop : C(U × StdSimplex ℝ (Fin (m + 2)), preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) :=
    ⟨fun z ↦ (g_inv z.1, z.2), (g_inv.continuous.comp continuous_fst).prodMk continuous_snd⟩
  let φTop (v : V) : C(U × StdSimplex ℝ (Fin (m + 2)), ℝ) :=
    ⟨fun z ↦ (D.weights (g₁ (pullTop z))).weights v, by
      have hEq : (fun z ↦ (D.weights (g₁ (pullTop z))).weights v) =
          fun z ↦ (relWeights ι (g₁ (pullTop z))).weights v := funext fun z ↦ by
        rw [relWeights_orderedSupportData]
      rw [hEq]; exact (continuous_relWeight ι v).comp (g₁.continuous.comp pullTop.continuous)⟩
  obtain ⟨HtopMap, hHtopBase, hHtopWeights⟩ := exists_continuous_of_locallyFinite_tsupport D
    ⟨fun z : U × StdSimplex ℝ (Fin (m + 2)) ↦ z.1.1, continuous_subtype_val.comp continuous_fst⟩
    φTop
    (fun v z ↦ (D.weights _).nonneg v)
    (fun z ↦ by
      have htot := (D.weights (g₁ (pullTop z))).total
      rw [Finsupp.sum] at htot
      exact (tsum_eq_sum (s := (D.weights _).weights.support)
        (fun v hv ↦ Finsupp.notMem_support_iff.1 hv)).trans htot)
    ((locallyFinite_preimage_continuous pullTop.continuous hTlf_g₁).subset fun v ↦
      tsupport_comp_subset_preimage' pullTop.continuous (fun z ↦ (D.weights (g₁ z)).weights v))
    (fun ⟨y, w⟩ S hS ↦ by
      obtain ⟨c, hc⟩ := hTrackY y
      exact hQ₁prop c (pU (g_inv y)) (g_inv y) w (hhU1 y ▸ (hc 1).1) rfl S
        (fun v hv ↦ tsupport_comp_subset_preimage' pullTop.continuous
          (fun z ↦ (D.weights (g₁ z)).weights v) (hS v hv))
        y (hhU0 y ▸ (hc 0).1))
  -- Build `HsideFine : C((U × ∂Δ^{m+1}) × I, D.Space)` from `f₁` and `hU`.
  let pullSide : C((U × boundarySubset (m + 1)) × I, U × boundarySubset (m + 1)) :=
    ⟨fun q ↦ (hU (q.1.1, q.2), q.1.2),
      (hU.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst)⟩
  let φSide (v : V) : C((U × boundarySubset (m + 1)) × I, ℝ) :=
    ⟨fun q ↦ (D.weights (f₁ (pullSide q))).weights v, by
      have hEq : (fun q ↦ (D.weights (f₁ (pullSide q))).weights v) =
          fun q ↦ (relWeights ι (f₁ (pullSide q))).weights v := funext fun q ↦ by
        rw [relWeights_orderedSupportData]
      rw [hEq]; exact (continuous_relWeight ι v).comp (f₁.continuous.comp pullSide.continuous)⟩
  obtain ⟨HsideFine, hHsideFineBase, hHsideFineWeights⟩ := exists_continuous_of_locallyFinite_tsupport D
    ⟨fun q : (U × boundarySubset (m + 1)) × I ↦ q.1.1.1,
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)⟩
    φSide
    (fun v q ↦ (D.weights _).nonneg v)
    (fun q ↦ by
      have htot := (D.weights (f₁ (pullSide q))).total
      rw [Finsupp.sum] at htot
      exact (tsum_eq_sum (s := (D.weights _).weights.support)
        (fun v hv ↦ Finsupp.notMem_support_iff.1 hv)).trans htot)
    ((locallyFinite_preimage_continuous pullSide.continuous hTlf_f₁).subset fun v ↦
      tsupport_comp_subset_preimage' pullSide.continuous (fun z ↦ (D.weights (f₁ z)).weights v))
    (fun ⟨⟨y, w⟩, s⟩ S hS ↦ by
      obtain ⟨c, hc⟩ := hTrackY y
      exact hQ₂prop c (hU (y, s)) (hU (y, s)) y w (hc s).2 (hc s).2 (hhU0 y ▸ (hc 0).2) S
        (fun v hv ↦ Or.inl (tsupport_comp_subset_preimage' pullSide.continuous
          (fun z ↦ (D.weights (f₁ z)).weights v) (hS v hv))))
  -- Build `G_raw : C((p⁻¹ U × |Δ^{m+1}|) × I, D.Space)` from `g₁` and `HX`.
  let pullHX : C((preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) × I,
      preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) :=
    ⟨fun q ↦ (HX (q.1.1, q.2), q.1.2),
      (HX.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst)⟩
  let φGraw (v : V) : C((preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) × I, ℝ) :=
    ⟨fun q ↦ (D.weights (g₁ (pullHX q))).weights v, by
      have hEq : (fun q ↦ (D.weights (g₁ (pullHX q))).weights v) =
          fun q ↦ (relWeights ι (g₁ (pullHX q))).weights v := funext fun q ↦ by
        rw [relWeights_orderedSupportData]
      rw [hEq]; exact (continuous_relWeight ι v).comp (g₁.continuous.comp pullHX.continuous)⟩
  obtain ⟨G_raw, hGrawBase, hGrawWeights⟩ := exists_continuous_of_locallyFinite_tsupport D
    ⟨fun q : (preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) × I ↦ p q.1.1.1,
      p.continuous.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))⟩
    φGraw
    (fun v q ↦ (D.weights _).nonneg v)
    (fun q ↦ by
      have htot := (D.weights (g₁ (pullHX q))).total
      rw [Finsupp.sum] at htot
      exact (tsum_eq_sum (s := (D.weights _).weights.support)
        (fun v hv ↦ Finsupp.notMem_support_iff.1 hv)).trans htot)
    ((locallyFinite_preimage_continuous pullHX.continuous hTlf_g₁).subset fun v ↦
      tsupport_comp_subset_preimage' pullHX.continuous (fun z ↦ (D.weights (g₁ z)).weights v))
    (fun ⟨⟨x, w⟩, s⟩ S hS ↦ by
      obtain ⟨c, _, hcX⟩ := hTrackBoth x
      exact hQ₁prop c (pU (HX (x, s))) (HX (x, s)) w (hcX s).1 rfl S
        (fun v hv ↦ tsupport_comp_subset_preimage' pullHX.continuous
          (fun z ↦ (D.weights (g₁ z)).weights v) (hS v hv))
        (pU x) (hHX0 x ▸ (hcX 0).1))
  -- Build convex interpolation `L : C(((p⁻¹ U × ∂Δ^{m+1}) × I) × I, D.Space)` from `p ∘ HX` to `hU ∘ p`.
  let pullL₁ : C(((preimageOpens p U × boundarySubset (m + 1)) × I) × I, U × boundarySubset (m + 1)) :=
    ⟨fun q ↦ (pU (HX (q.1.1.1, q.1.2)), q.1.1.2),
      (pU.continuous.comp (HX.continuous.comp
        ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_snd.comp continuous_fst)))).prodMk
        (continuous_snd.comp (continuous_fst.comp continuous_fst))⟩
  let pullL₂ : C(((preimageOpens p U × boundarySubset (m + 1)) × I) × I, U × boundarySubset (m + 1)) :=
    ⟨fun q ↦ (hU (pU q.1.1.1, q.1.2), q.1.1.2),
      (hU.continuous.comp
        ((pU.continuous.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).prodMk
          (continuous_snd.comp continuous_fst))).prodMk
        (continuous_snd.comp (continuous_fst.comp continuous_fst))⟩
  let φL (v : V) : C(((preimageOpens p U × boundarySubset (m + 1)) × I) × I, ℝ) :=
    ⟨fun q ↦ (1 - (q.2 : ℝ)) * (D.weights (f₁ (pullL₁ q))).weights v +
        (q.2 : ℝ) * (D.weights (f₁ (pullL₂ q))).weights v, by
      have hEq₁ : (fun q ↦ (D.weights (f₁ (pullL₁ q))).weights v) =
          fun q ↦ (relWeights ι (f₁ (pullL₁ q))).weights v := funext fun q ↦ by
        rw [relWeights_orderedSupportData]
      have hEq₂ : (fun q ↦ (D.weights (f₁ (pullL₂ q))).weights v) =
          fun q ↦ (relWeights ι (f₁ (pullL₂ q))).weights v := funext fun q ↦ by
        rw [relWeights_orderedSupportData]
      have hc₁ : Continuous (fun q ↦ (D.weights (f₁ (pullL₁ q))).weights v) := by
        rw [hEq₁]; exact (continuous_relWeight ι v).comp (f₁.continuous.comp pullL₁.continuous)
      have hc₂ : Continuous (fun q ↦ (D.weights (f₁ (pullL₂ q))).weights v) := by
        rw [hEq₂]; exact (continuous_relWeight ι v).comp (f₁.continuous.comp pullL₂.continuous)
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul hc₁).add
        ((continuous_subtype_val.comp continuous_snd).mul hc₂)⟩
  have htsL_sub (v : V) :
      tsupport (φL v) ⊆ pullL₁ ⁻¹' tsupport (fun z ↦ (D.weights (f₁ z)).weights v) ∪
        pullL₂ ⁻¹' tsupport (fun z ↦ (D.weights (f₁ z)).weights v) := by
    have hclosed : IsClosed (pullL₁ ⁻¹' tsupport (fun z ↦ (D.weights (f₁ z)).weights v) ∪
        pullL₂ ⁻¹' tsupport (fun z ↦ (D.weights (f₁ z)).weights v)) :=
      ((isClosed_tsupport _).preimage pullL₁.continuous).union
        ((isClosed_tsupport _).preimage pullL₂.continuous)
    refine closure_minimal (fun q hq ↦ ?_) hclosed
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have h1 : (D.weights (f₁ (pullL₁ q))).weights v = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun z ↦ (D.weights (f₁ z)).weights v) hnot.1
    have h2 : (D.weights (f₁ (pullL₂ q))).weights v = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun z ↦ (D.weights (f₁ z)).weights v) hnot.2
    exact hq (by change (1 - (q.2 : ℝ)) * _ + (q.2 : ℝ) * _ = 0; rw [h1, h2]; ring)
  have hL_lf : LocallyFinite (fun v ↦ tsupport (φL v)) := by
    have h1 := locallyFinite_preimage_continuous pullL₁.continuous hTlf_f₁
    have h2 := locallyFinite_preimage_continuous pullL₂.continuous hTlf_f₁
    intro q
    obtain ⟨M₁, hM₁, hfin₁⟩ := h1 q
    obtain ⟨M₂, hM₂, hfin₂⟩ := h2 q
    refine ⟨M₁ ∩ M₂, Filter.inter_mem hM₁ hM₂, (hfin₁.union hfin₂).subset fun v ⟨z, hzts, hzM⟩ ↦ ?_⟩
    rcases htsL_sub v hzts with h | h
    · exact Or.inl ⟨z, h, hzM.1⟩
    · exact Or.inr ⟨z, h, hzM.2⟩
  obtain ⟨L, hLBase, hLWeights⟩ := exists_continuous_of_locallyFinite_tsupport D
    ⟨fun q : ((preimageOpens p U × boundarySubset (m + 1)) × I) × I ↦ p q.1.1.1.1,
      p.continuous.comp (continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_fst)))⟩
    φL
    (fun v q ↦ add_nonneg
      (mul_nonneg (sub_nonneg.2 q.2.2.2) ((D.weights _).nonneg v))
      (mul_nonneg q.2.2.1 ((D.weights _).nonneg v)))
    (fun q ↦ by
      let S : Finset V := (D.weights (f₁ (pullL₁ q))).weights.support ∪
        (D.weights (f₁ (pullL₂ q))).weights.support
      have hzero : ∀ v ∉ S, φL v q = 0 := fun v hv ↦ by
        have hv1 : v ∉ (D.weights (f₁ (pullL₁ q))).weights.support := fun h ↦ hv (Finset.mem_union_left _ h)
        have hv2 : v ∉ (D.weights (f₁ (pullL₂ q))).weights.support := fun h ↦ hv (Finset.mem_union_right _ h)
        change (1 - (q.2 : ℝ)) * _ + (q.2 : ℝ) * _ = 0
        rw [Finsupp.notMem_support_iff.1 hv1, Finsupp.notMem_support_iff.1 hv2]; ring
      rw [tsum_eq_sum hzero]
      have h1 : ∑ v ∈ S, (D.weights (f₁ (pullL₁ q))).weights v = 1 := by
        have htot := (D.weights (f₁ (pullL₁ q))).total
        rw [Finsupp.sum] at htot
        exact (Finset.sum_subset Finset.subset_union_left
          fun v _ hv ↦ Finsupp.notMem_support_iff.1 hv).symm.trans htot
      have h2 : ∑ v ∈ S, (D.weights (f₁ (pullL₂ q))).weights v = 1 := by
        have htot := (D.weights (f₁ (pullL₂ q))).total
        rw [Finsupp.sum] at htot
        exact (Finset.sum_subset Finset.subset_union_right
          fun v _ hv ↦ Finsupp.notMem_support_iff.1 hv).symm.trans htot
      change ∑ v ∈ S, ((1 - (q.2 : ℝ)) * (D.weights (f₁ (pullL₁ q))).weights v +
        (q.2 : ℝ) * (D.weights (f₁ (pullL₂ q))).weights v) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]; ring)
    hL_lf
    (fun ⟨⟨⟨x, w⟩, s⟩, u⟩ S hS ↦ by
      obtain ⟨c, hcY, hcX⟩ := hTrackBoth x
      exact hQ₂prop c (pU (HX (x, s))) (hU (pU x, s)) (pU x) w
        (hcX s).2 (hcY s).2 (hHX0 x ▸ (hcX 0).2) S
        (fun v hv ↦ htsL_sub v (hS v hv)))
  -- Glue `G_raw` (`r ≤ 1/2`) and `L` (`r ≥ 1/2`) into `G₂b` on `((p⁻¹ U × |Δ^{m+1}|) × I)`.
  let u_collar (w : StdSimplex ℝ (Fin (m + 2))) : I :=
    ⟨min (max (2 * simplexRadius m w - 1) 0) 1,
      le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hu_collar_cont : Continuous u_collar :=
    Continuous.subtype_mk
      ((((continuous_const.mul (continuous_simplexRadius m)).sub continuous_const).max
        continuous_const).min continuous_const) _
  let G₂b_fun : (preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) × I → D.Space := fun q ↦
    if h : (1 / 2 : ℝ) ≤ simplexRadius m q.1.2 then
      L (((q.1.1, ⟨radialScale m (q.1.2, 1), radialScale_one_mem_boundary m h⟩), q.2), u_collar q.1.2)
    else
      G_raw ((q.1.1, radialScale m (q.1.2, 1)), q.2)
  have hG₂b_cont : Continuous G₂b_fun := by
    let C₁ : Set ((preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) × I) :=
      { q | (1 / 2 : ℝ) ≤ simplexRadius m q.1.2 }
    let C₂ : Set ((preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) × I) :=
      { q | simplexRadius m q.1.2 ≤ 1 / 2 }
    have hC₁ : IsClosed C₁ := isClosed_le continuous_const
      ((continuous_simplexRadius m).comp (continuous_snd.comp continuous_fst))
    have hC₂ : IsClosed C₂ := isClosed_le
      ((continuous_simplexRadius m).comp (continuous_snd.comp continuous_fst)) continuous_const
    have hcov : C₁ ∪ C₂ = Set.univ := by
      ext q; simp only [C₁, C₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact le_total _ _
    have hf₁c : ContinuousOn G₂b_fun C₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      let toL : C(C₁, ((preimageOpens p U × boundarySubset (m + 1)) × I) × I) :=
        ⟨fun q ↦ (((q.1.1.1, ⟨radialScale m (q.1.1.2, 1), radialScale_one_mem_boundary m q.2⟩),
            q.1.2), u_collar q.1.1.2),
          ((((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
            (Continuous.subtype_mk ((radialScale m).continuous.comp
              ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk
                continuous_const)) _)).prodMk
            (continuous_snd.comp continuous_subtype_val)).prodMk
            (hu_collar_cont.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))))⟩
      have heq : C₁.domRestrict G₂b_fun = L.comp toL := by
        funext q; dsimp only [Set.domRestrict, G₂b_fun, toL, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        split_ifs with h
        · rfl
        · exact absurd q.2 h
      rw [heq]; exact (L.comp toL).continuous
    have hf₂c : ContinuousOn G₂b_fun C₂ := by
      have heq : Set.EqOn G₂b_fun (fun q ↦ G_raw ((q.1.1, radialScale m (q.1.2, 1)), q.2)) C₂ := by
        intro q hq
        dsimp only [G₂b_fun]
        split_ifs with hge
        · have hhalf : simplexRadius m q.1.2 = 1 / 2 := le_antisymm hq hge
          have hu0 : u_collar q.1.2 = 0 := Subtype.ext (by
            change min (max (2 * simplexRadius m q.1.2 - 1) 0) 1 = 0
            rw [hhalf]; norm_num)
          apply relSpace_ext ι paracompactOpens_inf_mem
          · exact (hLBase (((q.1.1, ⟨radialScale m (q.1.2, 1), radialScale_one_mem_boundary m hge⟩),
              q.2), u_collar q.1.2)).trans (hGrawBase ((q.1.1, radialScale m (q.1.2, 1)), q.2)).symm
          · rw [relWeights_orderedSupportData, relWeights_orderedSupportData]
            apply StdSimplex.weights_inj.1; ext v
            rw [hLWeights, hGrawWeights]
            change (1 - ((u_collar q.1.2 : I) : ℝ)) * _ + ((u_collar q.1.2 : I) : ℝ) * _ = _
            rw [hu0]
            simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
            exact (congrArg (fun a ↦ (D.weights a).weights v)
              (hg₁_bdry (HX (q.1.1, q.2))
                ⟨radialScale m (q.1.2, 1), radialScale_one_mem_boundary m hge⟩)).symm
        · rfl
      exact (G_raw.continuous.comp
        (((continuous_fst.comp continuous_fst).prodMk
          ((radialScale m).continuous.comp
            ((continuous_snd.comp continuous_fst).prodMk continuous_const))).prodMk
          continuous_snd)).continuousOn.congr heq
    rw [← continuousOn_univ, ← hcov]
    exact hf₁c.union_of_isClosed hf₂c hC₁ hC₂
  let G₂b : C((preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) × I, D.Space) := ⟨G₂b_fun, hG₂b_cont⟩
  have hG₂b_base : ∀ z t, RelativeRealization.base D.presheaf (G₂b (z, t)) = p z.1.1 := fun z t ↦ by
    dsimp only [G₂b, ContinuousMap.coe_mk, G₂b_fun]
    split_ifs with h
    · exact hLBase _
    · exact hGrawBase _
  have hG₂b_zero : ∀ z, G₂b (z, 0) = g₁ (z.1, radialScale m (z.2, 1)) := fun z ↦ by
    apply relSpace_ext ι paracompactOpens_inf_mem
    · exact (hG₂b_base z 0).trans (hg₁_base (z.1, radialScale m (z.2, 1))).symm
    · rw [relWeights_orderedSupportData, relWeights_orderedSupportData]
      apply StdSimplex.weights_inj.1; ext v
      dsimp only [G₂b, ContinuousMap.coe_mk, G₂b_fun]
      split_ifs with h
      · rw [hLWeights]
        change (1 - (u_collar z.2 : ℝ)) * (D.weights (f₁ (pU (HX (z.1, 0)),
          ⟨radialScale m (z.2, 1), radialScale_one_mem_boundary m h⟩))).weights v +
          (u_collar z.2 : ℝ) * (D.weights (f₁ (hU (pU z.1, 0),
          ⟨radialScale m (z.2, 1), radialScale_one_mem_boundary m h⟩))).weights v = _
        rw [hHX0 z.1, hhU0 (pU z.1)]
        have hbd := hg₁_bdry z.1 ⟨radialScale m (z.2, 1), radialScale_one_mem_boundary m h⟩
        change g₁ (z.1, radialScale m (z.2, 1)) = f₁ (pU z.1, _) at hbd
        rw [← hbd]; ring
      · rw [hGrawWeights]
        change (D.weights (g₁ (HX (z.1, 0), radialScale m (z.2, 1)))).weights v = _
        rw [hHX0 z.1]
  have hG₂b_one : ∀ z, G₂b (z, 1) = HtopMap (pU z.1, radialScale m (z.2, 1)) := fun z ↦ by
    apply relSpace_ext ι paracompactOpens_inf_mem
    · exact (hG₂b_base z 1).trans (hHtopBase (pU z.1, radialScale m (z.2, 1))).symm
    · rw [relWeights_orderedSupportData, relWeights_orderedSupportData]
      apply StdSimplex.weights_inj.1; ext v
      rw [hHtopWeights]
      dsimp only [G₂b, ContinuousMap.coe_mk, G₂b_fun]
      split_ifs with h
      · rw [hLWeights]
        have hHX1z : HX (z.1, 1) = g_inv (pU z.1) := hHX1 z.1
        have hhU1z : hU (pU z.1, 1) = pU (g_inv (pU z.1)) := hhU1 (pU z.1)
        change (1 - (u_collar z.2 : ℝ)) * (D.weights (f₁ (pU (HX (z.1, 1)),
          ⟨radialScale m (z.2, 1), radialScale_one_mem_boundary m h⟩))).weights v +
          (u_collar z.2 : ℝ) * (D.weights (f₁ (hU (pU z.1, 1),
          ⟨radialScale m (z.2, 1), radialScale_one_mem_boundary m h⟩))).weights v =
          (D.weights (g₁ (g_inv (pU z.1), radialScale m (z.2, 1)))).weights v
        rw [hHX1z, hhU1z]
        have hbd : (D.weights (g₁ (g_inv (pU z.1), radialScale m (z.2, 1)))).weights v =
            (D.weights (f₁ (pU (g_inv (pU z.1)),
              ⟨radialScale m (z.2, 1), radialScale_one_mem_boundary m h⟩))).weights v :=
          congrArg (fun a ↦ (D.weights a).weights v)
            (hg₁_bdry (g_inv (pU z.1)) ⟨radialScale m (z.2, 1), radialScale_one_mem_boundary m h⟩)
        rw [← hbd]; ring
      · rw [hGrawWeights]
        have hHX1z : HX (z.1, 1) = g_inv (pU z.1) := hHX1 z.1
        change (D.weights (g₁ (HX (z.1, 1), radialScale m (z.2, 1)))).weights v =
          (D.weights (g₁ (g_inv (pU z.1), radialScale m (z.2, 1)))).weights v
        rw [hHX1z]
  have hG₂b_bdry : ∀ x (w : boundarySubset (m + 1)) t, G₂b ((x, w.1), t) = HsideFine ((pU x, w), t) := by
    intro x w t
    have hr1 : simplexRadius m w.1 = 1 := (simplexRadius_eq_one_iff m w.1).2 w.2
    have hge : (1 / 2 : ℝ) ≤ simplexRadius m w.1 := by linarith
    have hu1 : u_collar w.1 = 1 := Subtype.ext (by
      change min (max (2 * simplexRadius m w.1 - 1) 0) 1 = 1
      rw [hr1]; norm_num)
    apply relSpace_ext ι paracompactOpens_inf_mem
    · exact (hG₂b_base (x, w.1) t).trans (hHsideFineBase ((pU x, w), t)).symm
    · rw [relWeights_orderedSupportData, relWeights_orderedSupportData]
      apply StdSimplex.weights_inj.1; ext v
      dsimp only [G₂b, ContinuousMap.coe_mk, G₂b_fun]
      split_ifs
      rw [hLWeights, hHsideFineWeights]
      change (1 - ((u_collar w.1 : I) : ℝ)) * _ + ((u_collar w.1 : I) : ℝ) * _ = _
      rw [hu1]
      simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
      have hwEq : (⟨radialScale m (w.1, 1), radialScale_one_mem_boundary m hge⟩ : boundarySubset (m + 1)) = w :=
        Subtype.ext (radialScale_of_mem_boundary m w.2 1)
      change (D.weights (f₁ (hU (pU x, t), ⟨radialScale m (w.1, 1), _⟩))).weights v =
        (D.weights (f₁ (hU (pU x, t), w))).weights v
      rw [hwEq]
  -- Phase 2a & 2c: radial stretch before and after `G₂b`.
  let revI : C(I, I) := ⟨fun t ↦ ⟨1 - (t : ℝ), sub_nonneg.2 t.2.2, by linarith [t.2.1]⟩,
    Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _⟩
  let G₂a : C((preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) × I, D.Space) :=
    g₁.comp (((continuous_fst.comp continuous_fst).prodMk
      ((radialScale m).continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) |>
      ContinuousMap.mk _)
  let G₂c : C((preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) × I, D.Space) :=
    HtopMap.comp (((pU.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
      ((radialScale m).continuous.comp ((continuous_snd.comp continuous_fst).prodMk
        (revI.continuous.comp continuous_snd)))) |> ContinuousMap.mk _)
  -- Matching boundary homotopies `Hside_1b`, `Hside_2a`, `Hside_2c` (constant in time).
  let Hside_f₁ : C((U × boundarySubset (m + 1)) × I, D.Space) :=
    f₁.comp ContinuousMap.fst
  let Hside_top : C((U × boundarySubset (m + 1)) × I, D.Space) :=
    (HtopMap.comp ((ContinuousMap.id U).prodMap ⟨Subtype.val, continuous_subtype_val⟩)).comp
      ContinuousMap.fst
  have hHsideFine_0 : ∀ z, HsideFine (z, 0) = f₁ z := fun z ↦ by
    apply relSpace_ext ι paracompactOpens_inf_mem
    · exact (hHsideFineBase (z, 0)).trans (hf₁_base z).symm
    · rw [relWeights_orderedSupportData, relWeights_orderedSupportData]
      apply StdSimplex.weights_inj.1; ext v
      rw [hHsideFineWeights]
      change (D.weights (f₁ (hU (z.1, 0), z.2))).weights v = _
      rw [hhU0 z.1]
  have hHsideFine_1 : ∀ z, HsideFine (z, 1) = HtopMap (z.1, z.2.1) := fun z ↦ by
    apply relSpace_ext ι paracompactOpens_inf_mem
    · exact (hHsideFineBase (z, 1)).trans (hHtopBase (z.1, z.2.1)).symm
    · rw [relWeights_orderedSupportData, relWeights_orderedSupportData]
      apply StdSimplex.weights_inj.1; ext v
      rw [hHsideFineWeights, hHtopWeights]
      change (D.weights (f₁ (hU (z.1, 1), z.2))).weights v = (D.weights (g₁ (g_inv z.1, z.2.1))).weights v
      rw [hhU1 z.1, hg₁_bdry]
  -- Concatenate Phase 2a, 2b, 2c on `G` and `H_side`.
  have hrev0 : revI 0 = 1 := Subtype.ext (by change 1 - ((0 : I) : ℝ) = 1; norm_num)
  have hrev1 : revI 1 = 0 := Subtype.ext (by change 1 - ((1 : I) : ℝ) = 0; norm_num)
  have hm2 : ∀ z, G₂b (z, 1) = G₂c (z, 0) := fun z ↦ by
    rw [hG₂b_one]
    change HtopMap (pU z.1, radialScale m (z.2, 1)) = HtopMap (pU z.1, radialScale m (z.2, revI 0))
    rw [hrev0]
  have hm3 : ∀ z, G₂a (z, 1) = concatHomotopy G₂b G₂c hm2 (z, 0) := fun z ↦ by
    rw [concatHomotopy_zero, hG₂b_zero]; rfl
  let G₂ := concatHomotopy G₂a (concatHomotopy G₂b G₂c hm2) hm3
  have hms2 : ∀ z, HsideFine (z, 1) = Hside_top (z, 0) := fun z ↦ hHsideFine_1 z
  have hms3 : ∀ z, Hside_f₁ (z, 1) = concatHomotopy HsideFine Hside_top hms2 (z, 0) := fun z ↦ by
    rw [concatHomotopy_zero, hHsideFine_0]; rfl
  let Hside₂ := concatHomotopy Hside_f₁ (concatHomotopy HsideFine Hside_top hms2) hms3
  refine ⟨HtopMap, Hside₂, G₂, hHtopBase, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z t
    exact concatHomotopy_apply_eq (P := fun a ↦ RelativeRealization.base D.presheaf a = z.1.1) hms3
      (fun _ ↦ hf₁_base z)
      (fun r ↦ concatHomotopy_apply_eq (P := fun a ↦ RelativeRealization.base D.presheaf a = z.1.1) hms2
        (fun u ↦ hHsideFineBase (z, u)) (fun _ ↦ hHtopBase (z.1, z.2.1)) r) t
  · intro z; exact concatHomotopy_zero Hside_f₁ _ hms3 z
  · intro z; exact (concatHomotopy_one Hside_f₁ _ hms3 z).trans (concatHomotopy_one HsideFine _ hms2 z)
  · intro z t
    exact concatHomotopy_apply_eq (P := fun a ↦ RelativeRealization.base D.presheaf a = p z.1.1) hm3
      (fun _ ↦ hg₁_base _)
      (fun r ↦ concatHomotopy_apply_eq (P := fun a ↦ RelativeRealization.base D.presheaf a = p z.1.1) hm2
        (fun u ↦ hG₂b_base z u) (fun _ ↦ hHtopBase _) r) t
  · intro z
    refine (concatHomotopy_zero G₂a _ hm3 z).trans ?_
    change g₁ (z.1, radialScale m (z.2, 0)) = g₁ z
    rw [radialScale_zero]
  · intro z
    refine (concatHomotopy_one G₂a _ hm3 z).trans ((concatHomotopy_one G₂b _ hm2 z).trans ?_)
    change HtopMap (pU z.1, radialScale m (z.2, revI 1)) = HtopMap (pU z.1, z.2)
    rw [hrev1, radialScale_zero]
  · intro x w t
    have hG₂a_bdry : ∀ s, G₂a ((x, w.1), s) = Hside_f₁ ((pU x, w), s) := fun s ↦ by
      change g₁ (x, radialScale m (w.1, s)) = f₁ (pU x, w)
      rw [radialScale_of_mem_boundary m w.2 s, hg₁_bdry]; rfl
    have hG₂c_bdry : ∀ s, G₂c ((x, w.1), s) = Hside_top ((pU x, w), s) := fun s ↦ by
      change HtopMap (pU x, radialScale m (w.1, revI s)) = HtopMap (pU x, w.1)
      rw [radialScale_of_mem_boundary m w.2]
    dsimp only [G₂, Hside₂, concatHomotopy, ContinuousMap.coe_mk]
    split_ifs
    · exact hG₂a_bdry _
    · exact hG₂b_bdry x w _
    · exact hG₂c_bdry _

omit [MetrizableSpace X] [MetrizableSpace Y] in
/-- Extract the boundary compatibility condition for an abstract target `q : Over (TopCat.of Y)`. -/
private theorem cylinderLift_succ_extract_pt
    (p : C(X, Y)) (U : Opens Y) (q : Over (TopCat.of Y)) (m : ℕ)
    (f : (∂Δ[m + 1] : SSet.{u}) ⟶ sliceMappingSpace (Over.mk (Opens.inclusion' (X := TopCat.of Y) U)) q)
    (g : (Δ[m + 1] : SSet.{u}) ⟶ sliceMappingSpace
      (Over.mk (Opens.inclusion' (X := TopCat.of X) (preimageOpens p U) ≫ TopCat.ofHom p)) q)
    (hfg : f ≫ pullbackSlicePrecomp p U q = ∂Δ[m + 1].ι ≫ g) :
    ∀ (x : preimageOpens p U) (w : boundarySubset (m + 1)),
      (SSet.yonedaEquiv g).1 (x, w.1) =
        ((boundaryOverHomEquiv q U (m + 1)).symm f).left.hom (p.restrictPreimage U x, w) := by
  intro x ⟨w, j, hj⟩
  let fOver := (boundaryOverHomEquiv q U (m + 1)).symm f
  have hface : f = boundaryOverHomEquiv q U (m + 1) fOver :=
    ((boundaryOverHomEquiv q U (m + 1)).apply_symm_apply f).symm
  have h1 := congrArg (fun φ : (∂Δ[m + 1] : SSet.{u}) ⟶
      sliceMappingSpace
        (Over.mk (Opens.inclusion' (X := TopCat.of X) (preimageOpens p U) ≫ TopCat.ofHom p)) q ↦
      (SSet.yonedaEquiv (SSet.boundary.ι j ≫ φ)).1 (x, faceDelete j ⟨w, hj⟩)) hfg
  have hL : (SSet.yonedaEquiv (SSet.boundary.ι j ≫ f ≫ pullbackSlicePrecomp p U q)).1
      (x, faceDelete j ⟨w, hj⟩) = fOver.left.hom (p.restrictPreimage U x, ⟨w, j, hj⟩) := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    have hstep : (SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)).1 (p.restrictPreimage U x, faceDelete j ⟨w, hj⟩) =
        (SSet.yonedaEquiv (SSet.boundary.ι j ≫ boundaryOverHomEquiv q U (m + 1) fOver)).1
          (p.restrictPreimage U x, faceDelete j ⟨w, hj⟩) :=
      congrArg (fun s ↦ s.1 (p.restrictPreimage U x, faceDelete j ⟨w, hj⟩))
        (congrArg SSet.yonedaEquiv (congrArg (SSet.boundary.ι j ≫ ·) hface))
    refine hstep.trans ((boundaryOverHomEquiv_succ_ι q U m fOver j (p.restrictPreimage U x)
      (faceDelete j ⟨w, hj⟩)).trans ?_)
    exact congrArg fOver.left.hom (Prod.ext rfl (Subtype.ext (faceInsert_faceDelete j ⟨w, hj⟩)))
  have hR : (SSet.yonedaEquiv (SSet.boundary.ι j ≫ ∂Δ[m + 1].ι ≫ g)).1
      (x, faceDelete j ⟨w, hj⟩) = (SSet.yonedaEquiv g).1 (x, w) := by
    rw [← Category.assoc, SSet.boundary.ι_ι]
    have hnat := congrArg (fun s ↦ s.1 (x, faceDelete j ⟨w, hj⟩))
      (ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ j).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋m + 1⦌)))
    have hEq : (SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ g)).1 (x, faceDelete j ⟨w, hj⟩) =
        (SSet.yonedaEquiv g).1 (x, (faceDelete j ⟨w, hj⟩).map (SimplexCategory.δ j).toOrderHom) := by
      rw [SSet.yonedaEquiv_comp]
      exact hnat
    exact hEq.trans (congrArg (fun t ↦ (SSet.yonedaEquiv g).1 (x, t)) (faceInsert_faceDelete j ⟨w, hj⟩))
  exact hR.symm.trans (h1.symm.trans hL)

omit [MetrizableSpace X] [MetrizableSpace Y] in
/-- Assemble the simplicial cylinder filler from concatenated continuous homotopies for an abstract
target `q : Over (TopCat.of Y)`. -/
private theorem cylinderLift_succ_assemble
    (p : C(X, Y)) (U : Opens Y) (q : Over (TopCat.of Y)) (m : ℕ)
    (f : (∂Δ[m + 1] : SSet.{u}) ⟶ sliceMappingSpace (Over.mk (Opens.inclusion' (X := TopCat.of Y) U)) q)
    (g : (Δ[m + 1] : SSet.{u}) ⟶ sliceMappingSpace
      (Over.mk (Opens.inclusion' (X := TopCat.of X) (preimageOpens p U) ≫ TopCat.ofHom p)) q)
    (HtopMap : C(U × StdSimplex ℝ (Fin (m + 2)), q.left))
    (hHtopBase : ∀ z, q.hom (HtopMap z) = z.1.1)
    (HsideMap : C((U × boundarySubset (m + 1)) × I, q.left))
    (hSideBase : ∀ z t, q.hom (HsideMap (z, t)) = z.1.1)
    (hSide0 : ∀ z, HsideMap (z, 0) = ((boundaryOverHomEquiv q U (m + 1)).symm f).left.hom z)
    (hSide1 : ∀ z, HsideMap (z, 1) = HtopMap (z.1, z.2.1))
    (Gmap : C((preimageOpens p U × StdSimplex ℝ (Fin (m + 2))) × I, q.left))
    (hGbase : ∀ z t, q.hom (Gmap (z, t)) = p z.1.1)
    (hG0 : ∀ z, Gmap (z, 0) = (SSet.yonedaEquiv g).1 z)
    (hG1 : ∀ z, Gmap (z, 1) = HtopMap (p.restrictPreimage U z.1, z.2))
    (hCompat : ∀ x (w : boundarySubset (m + 1)) t,
      Gmap ((x, w.1), t) = HsideMap ((p.restrictPreimage U x, w), t)) :
    ∃ (H_top : (Δ[m + 1] : SSet.{u}) ⟶ sliceMappingSpace (Over.mk (Opens.inclusion' (X := TopCat.of Y) U)) q)
      (H_side : (∂Δ[m + 1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶
        sliceMappingSpace (Over.mk (Opens.inclusion' (X := TopCat.of Y) U)) q)
      (G : (Δ[m + 1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶
        sliceMappingSpace
          (Over.mk (Opens.inclusion' (X := TopCat.of X) (preimageOpens p U) ≫ TopCat.ofHom p)) q),
      SSet.ι₀ ≫ H_side = f ∧
      SSet.ι₁ ≫ H_side = ∂Δ[m + 1].ι ≫ H_top ∧
      SSet.ι₀ ≫ G = g ∧
      SSet.ι₁ ≫ G = H_top ≫ pullbackSlicePrecomp p U q ∧
      (∂Δ[m + 1].ι ▷ (Δ[1] : SSet.{u})) ≫ G = H_side ≫ pullbackSlicePrecomp p U q := by
  let pObj : Over (TopCat.of Y) :=
    Over.mk (Opens.inclusion' (X := TopCat.of X) (preimageOpens p U) ≫ TopCat.ofHom p)
  let H_top : (Δ[m + 1] : SSet.{u}) ⟶ sliceMappingSpace (Over.mk (Opens.inclusion' U)) q :=
    SSet.yonedaEquiv.symm ⟨HtopMap, hHtopBase⟩
  let H_side : (∂Δ[m + 1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶
      sliceMappingSpace (Over.mk (Opens.inclusion' (X := TopCat.of Y) U)) q :=
    boundaryCylOfHomotopy (q := q) (U := U) HsideMap hSideBase
  let G : (Δ[m + 1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ sliceMappingSpace pObj q :=
    cylOfHomotopy (p := pObj) (q := q) Gmap hGbase
  have h1 : SSet.ι₀ ≫ H_side = f := by
    refine (boundaryCylOfHomotopy_ι₀ (q := q) (U := U) HsideMap hSideBase).trans ?_
    refine (congrArg (boundaryOverHomEquiv q U (m + 1)) ?_).trans
      ((boundaryOverHomEquiv q U (m + 1)).apply_symm_apply f)
    apply Over.OverMorphism.ext; ext z; exact hSide0 z
  have h2 : SSet.ι₁ ≫ H_side = ∂Δ[m + 1].ι ≫ H_top := by
    refine (boundaryCylOfHomotopy_ι₁ (q := q) (U := U) HsideMap hSideBase).trans ?_
    refine (congrArg (boundaryOverHomEquiv q U (m + 1)) ?_).trans
      (boundary_ι_comp_yonedaEquiv_symm (q := q) (U := U) HtopMap hHtopBase).symm
    apply Over.OverMorphism.ext; ext z; exact hSide1 z
  have h3 : SSet.ι₀ ≫ G = g := by
    apply SSet.yonedaEquiv.injective; apply Subtype.ext; ext z
    exact (cylOfHomotopy_ι₀ (p := pObj) (q := q) Gmap hGbase z).trans (hG0 z)
  have h4 : SSet.ι₁ ≫ G = H_top ≫ pullbackSlicePrecomp p U q := by
    apply SSet.yonedaEquiv.injective; apply Subtype.ext; ext z
    have hHT : (SSet.yonedaEquiv (H_top ≫ pullbackSlicePrecomp p U q)).1 z =
        HtopMap (p.restrictPreimage U z.1, z.2) := by
      rw [SSet.yonedaEquiv_comp]
      change (SSet.yonedaEquiv H_top).1 (p.restrictPreimage U z.1, z.2) = _
      rw [Equiv.apply_symm_apply]; rfl
    rw [hHT]
    exact (cylOfHomotopy_ι₁ (p := pObj) (q := q) Gmap hGbase z).trans (hG1 z)
  have h5 : (∂Δ[m + 1].ι ▷ (Δ[1] : SSet.{u})) ≫ G = H_side ≫ pullbackSlicePrecomp p U q :=
    boundary_whiskerRight_cylOfHomotopy p U q HsideMap hSideBase Gmap hGbase hCompat
  exact ⟨H_top, H_side, G, h1, h2, h3, h4, h5⟩

/-- Case `n = m + 1` of cylinder lifting for `pullbackSlicePrecomp`. -/
private theorem cylinderLift_succ
    {p : C(X, Y)} (hp : IsProperMap p) (U : Opens Y)
    (hFine : IsFineHomotopyEquivalence (p.restrictPreimage U))
    {V : Type u} [LinearOrder V] (D : OrderedSupportData (paracompactOpens (TopCat.of Y)) V)
    (m : ℕ)
    (f : (∂Δ[m + 1] : SSet.{u}) ⟶ sliceMappingSpace (Over.mk (Opens.inclusion' (X := TopCat.of Y) U)) D.obj)
    (g : (Δ[m + 1] : SSet.{u}) ⟶ sliceMappingSpace
      (Over.mk (Opens.inclusion' (X := TopCat.of X) (preimageOpens p U) ≫ TopCat.ofHom p)) D.obj)
    (hfg : f ≫ pullbackSlicePrecomp p U D.obj = ∂Δ[m + 1].ι ≫ g) :
    ∃ (H_top : (Δ[m + 1] : SSet.{u}) ⟶ sliceMappingSpace (Over.mk (Opens.inclusion' (X := TopCat.of Y) U)) D.obj)
      (H_side : (∂Δ[m + 1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶
        sliceMappingSpace (Over.mk (Opens.inclusion' (X := TopCat.of Y) U)) D.obj)
      (G : (Δ[m + 1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶
        sliceMappingSpace
          (Over.mk (Opens.inclusion' (X := TopCat.of X) (preimageOpens p U) ≫ TopCat.ofHom p)) D.obj),
      SSet.ι₀ ≫ H_side = f ∧
      SSet.ι₁ ≫ H_side = ∂Δ[m + 1].ι ≫ H_top ∧
      SSet.ι₀ ≫ G = g ∧
      SSet.ι₁ ≫ G = H_top ≫ pullbackSlicePrecomp p U D.obj ∧
      (∂Δ[m + 1].ι ▷ (Δ[1] : SSet.{u})) ≫ G = H_side ≫ pullbackSlicePrecomp p U D.obj := by
  let g₀ := SSet.yonedaEquiv g
  let fOver := (boundaryOverHomEquiv D.obj U (m + 1)).symm f
  have hf₀_base : ∀ z, RelativeRealization.base D.presheaf (fOver.left.hom z) = z.1.1 :=
    fun z ↦ ConcreteCategory.congr_hom (Over.w fOver) z
  have hfg_pt := cylinderLift_succ_extract_pt p U D.obj m f g hfg
  obtain ⟨Hside₁, G₁, O_Y, W, hS1base, hS1_0, hG1base, hG1_0, hCompat₁,
      hOYopen, hOYlf, hOYsupp, hOYinter, hWopen, hWlf, hWsupp, hWinter⟩ :=
    phase1_locallyFinite_deformation p U D m fOver.left.hom hf₀_base g₀.1 g₀.2 hfg_pt
  let f₁ : C(U × boundarySubset (m + 1), D.Space) :=
    Hside₁.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))
  let g₁ : C(preimageOpens p U × StdSimplex ℝ (Fin (m + 2)), D.Space) :=
    G₁.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))
  obtain ⟨HtopMap, Hside₂, G₂, hHtopBase, hS2base, hS2_0, hS2_1, hG2base, hG2_0, hG2_1, hCompat₂⟩ :=
    phase2_fine_homotopy_lift hp U hFine D m f₁ (fun z ↦ hS1base z 1) g₁ (fun z ↦ hG1base z 1)
      (fun x w ↦ hCompat₁ x w 1) O_Y hOYopen hOYlf hOYsupp hOYinter W hWopen hWlf hWsupp hWinter
  have hms : ∀ z, Hside₁ (z, 1) = Hside₂ (z, 0) := fun z ↦ (hS2_0 z).symm
  have hm : ∀ z, G₁ (z, 1) = G₂ (z, 0) := fun z ↦ (hG2_0 z).symm
  refine cylinderLift_succ_assemble p U D.obj m f g HtopMap hHtopBase
    (concatHomotopy Hside₁ Hside₂ hms)
    (fun z t ↦ concatHomotopy_apply_eq (P := fun a ↦ RelativeRealization.base D.presheaf a = z.1.1)
      hms (fun s ↦ hS1base z s) (fun s ↦ hS2base z s) t)
    (fun z ↦ (concatHomotopy_zero Hside₁ Hside₂ hms z).trans (hS1_0 z))
    (fun z ↦ (concatHomotopy_one Hside₁ Hside₂ hms z).trans (hS2_1 z))
    (concatHomotopy G₁ G₂ hm)
    (fun z t ↦ concatHomotopy_apply_eq (P := fun a ↦ RelativeRealization.base D.presheaf a = p z.1.1)
      hm (fun s ↦ hG1base z s) (fun s ↦ hG2base z s) t)
    (fun z ↦ (concatHomotopy_zero G₁ G₂ hm z).trans (hG1_0 z))
    (fun z ↦ (concatHomotopy_one G₁ G₂ hm z).trans (hG2_1 z))
    (fun x w t ↦ by
      dsimp only [concatHomotopy, ContinuousMap.coe_mk]
      split_ifs
      · exact hCompat₁ x w _
      · exact hCompat₂ x w _)

/-- **Fine homotopy equivalence implies weak homotopy equivalence on `pullbackSlicePrecomp`.**
Let `p : C(X, Y)` be a proper map between metrizable spaces, `U : Opens Y`, and
`D : OrderedSupportData (paracompactOpens (TopCat.of Y)) V`. If `p.restrictPreimage U` is a fine
homotopy equivalence, then `pullbackSlicePrecomp p U D.obj` is a weak homotopy equivalence of Kan
complexes. -/
theorem simplicialGeometricWeakEquivalences_pullbackSlicePrecomp_of_isFineHomotopyEquivalence
    {p : C(X, Y)} (hp : IsProperMap p) (U : Opens Y)
    (hFine : IsFineHomotopyEquivalence (p.restrictPreimage U))
    {V : Type u} [LinearOrder V] (D : OrderedSupportData (paracompactOpens (TopCat.of Y)) V) :
    simplicialGeometricWeakEquivalences (pullbackSlicePrecomp p U D.obj) := by
  have : (sliceMappingSpace (Over.mk (Opens.inclusion' (X := TopCat.of Y) U)) D.obj).KanComplex :=
    sliceMappingSpace_kanComplex _ D.obj
  have : (sliceMappingSpace
      (Over.mk (Opens.inclusion' (X := TopCat.of X) (preimageOpens p U) ≫ TopCat.ofHom p))
      D.obj).KanComplex := sliceMappingSpace_kanComplex _ D.obj
  apply simplicialGeometricWeakEquivalences_of_cylinder_lifting (pullbackSlicePrecomp p U D.obj)
  intro n f g hfg
  cases n with
  | zero => exact cylinderLift_zero hp U hFine D f g
  | succ m => exact cylinderLift_succ hp U hFine D m f g hfg

/-- **Sections equivalence from fine homotopy equivalence.** Let `p : C(X, Y)` be a proper map
between metrizable spaces and let `U ⊆ Y` be open. If the restriction `p.restrictPreimage U` is a
fine homotopy equivalence, then the unit `F ⟶ p_* p^* F` is an equivalence on sections over `U`
for every sheaf `F ∈ Shv(ULift Y)`. -/
theorem isSectionsEquivalence_of_isFineHomotopyEquivalence
    {p : C(X, Y)} (hp : IsProperMap p) (U : Opens Y)
    (hFine : IsFineHomotopyEquivalence (p.restrictPreimage U))
    (F : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsSectionsEquivalence p U F := by
  have : ParacompactSpace X := by let := metrizableSpaceMetric X; infer_instance
  have : ParacompactSpace Y := by let := metrizableSpaceMetric Y; infer_instance
  exact isSectionsEquivalence_of_forall_orderedSupportData p U
    (mem_paracompactOpenBasis_of_metrizableSpace U)
    (fun V _ D ↦ simplicialGeometricWeakEquivalences_pullbackSlicePrecomp_of_isFineHomotopyEquivalence
      hp U hFine D)
    F

/-- Reduction of `HomotopyEquivalenceSectionsEquivalence` (input (2) ⇒ (1) of HTT Proposition
7.3.6.6) to showing that proper maps of locally compact ANRs satisfying
`RestrictsToHomotopyEquivalences` restrict to fine homotopy equivalences over every open subset. -/
theorem homotopyEquivalenceSectionsEquivalence_of_fineHomotopyEquivalence
    (hANR : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
      [LocallyCompactSpace A] [LocallyCompactSpace B] (q : C(A, B)),
      IsAbsoluteNeighborhoodRetract A → IsAbsoluteNeighborhoodRetract B → IsProperMap q →
        RestrictsToHomotopyEquivalences q → ∀ U : Opens B,
          IsFineHomotopyEquivalence (q.restrictPreimage U)) :
    HomotopyEquivalenceSectionsEquivalence.{u} := by
  intro X Y _ _ _ _ p hX hY hp hRestr U F
  have := hX.metrizableSpace
  have := hY.metrizableSpace
  exact isSectionsEquivalence_of_isFineHomotopyEquivalence hp U (hANR p hX hY hp hRestr U) F

end MainFineHomotopyTheorem

end

end HigherToposTheory.FineHomotopySections
