module

public import HigherToposTheory.Chapter7.ParacompactOpenBasis
public import HigherToposTheory.Chapter7.TopologicalTowerProducts
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Metrizable.Basic

import Mathlib.Data.Nat.Pairing
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.TietzeExtension

/-!
# Metric Open `Fσ` Basis, Sequential Direct Limits in `Top`, and Paracompactness of Retract Filtrations

Formalization of **HTT Remarks 7.1.1.2, 7.1.1.3**, mixed-universe sequential direct-limit utilities
extending **HTT Remark 7.1.5.9** (reusing `HigherToposTheory.Chapter7.TopologicalTowerProducts` from
Book `#1115` for the `TopCat` tower colimit characterization), and the topological paracompactness
theorem of **HTT Remark 7.1.5.10** (April 9, 2017,
[PDF pp. 709, 728, 730–731](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=709),
printed pp. 691, 710, 712–713):

1. **HTT Remark `7.1.1.2`**:
   - `IsFσ`: a subset is an `Fσ`-subset iff it is a countable union of closed subsets, proved
     equivalent to `IsGδ sᶜ` (`isFσ_iff_isGδ_compl`).
   - `mem_paracompactOpenBasis_iff_isOpen_and_isFσ`: `paracompactOpenBasis X` is the collection
     of open `Fσ`-subsets of `X`.
2. **HTT Remark `7.1.1.3`**:
   - `isOpen_mem_paracompactOpenBasis_of_pseudoMetric` and
     `isOpen_mem_paracompactOpenBasis_of_metrizable`: in every pseudometric (or metrizable) space,
     every open subset belongs to `paracompactOpenBasis X`, witnessed explicitly by the bounded
     distance function `x ↦ min 1 (Metric.infDist x Uᶜ)` (and constant `1` for `U = Set.univ`).
3. **Sequential direct-limit API & mixed-universe extension of HTT Remark `7.1.5.9`**:
   - `IsSequentialDirectLimit S`: a monotone sequence `S : ℕ → Set X` covering `X` whose induced
     topology agrees with the direct-limit topology (`IsOpen U ↔ ∀ n, IsOpen (Subtype.val ⁻¹' U)`).
   - `isSequentialDirectLimit_iff_nonempty_isColimit`: directly delegates to
     `TopologicalTowerProducts.subsetTowerCocone_isColimit_iff` (`#1115`) on the original
     `TopologicalTowerProducts.subsetTowerCocone`.
   - `IsSequentialDirectLimit.prod_locallyCompact`: genuinely mixed-universe (`X : Type u`,
     `Y : Type v`) stability under products with any `LocallyCompactSpace Y` via the compact-open
     topology adjunction `C(X × Y, Z) ≃ C(X, C(Y, Z))` (extending the same-universe `TopCat.{u}`
     product colimit in `TopologicalTowerProducts`).
   - `IsSequentialDirectLimit.prod_stdSimplex`: mixed-universe specialization to unlifted
     `X × Convexity.StdSimplex ℝ (Fin (k + 1))`.
4. **HTT Remark `7.1.5.10` (topological paracompactness theorem)**:
   - `HasSigmaLocallyFiniteRefinements` and Michael's theorem `paracompactSpace_of_sigmaLocallyFinite`
     for regular spaces.
   - `normalSpace_of_isSequentialDirectLimit_closed` and
     `t2Space_of_isSequentialDirectLimit_closed`: sequential direct limits of closed embeddings of
     normal (resp. normal `T1Space`) spaces are normal (resp. Hausdorff), proved by inductive Tietze
     extension.
   - `HasSequentialRetractions`, `paracompactSpace_of_sequential_retract_filtration`, and
     `paracompactSpace_and_t2Space_of_sequential_retract_filtration`: every sequential direct limit
     of closed embeddings of paracompact Hausdorff (or paracompact normal `T1Space`) spaces
     admitting open neighborhood retractions `r n : Y n → X n` is paracompact and Hausdorff.
     (Note: in Mathlib, `NormalSpace` alone does not imply `T1Space` or `RegularSpace`, so stagewise
     `T1Space` / `T2Space` is assumed explicitly to deduce regularity of `X` for Michael's theorem.)
-/

public section

open CategoryTheory Filter Set TopologicalSpace Topology
open scoped Topology

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Open `Fσ`-subsets and metric spaces (HTT Remarks 7.1.1.2 & 7.1.1.3) -/

/-- **HTT Remark 7.1.1.2.** A subset of a topological space is an `Fσ`-subset if it can be written
as a countable union of closed subsets. -/
@[expose]
def IsFσ {X : Type u} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ K : ℕ → Set X, (∀ n, IsClosed (K n)) ∧ s = ⋃ n, K n

theorem isFσ_iff_isGδ_compl {X : Type u} [TopologicalSpace X] {s : Set X} :
    IsFσ s ↔ IsGδ sᶜ := by
  rw [isGδ_iff_eq_iInter_nat]
  constructor
  · rintro ⟨K, hK, rfl⟩
    refine ⟨fun n ↦ (K n)ᶜ, fun n ↦ (hK n).isOpen_compl, ?_⟩
    rw [Set.compl_iUnion]
  · rintro ⟨U, hU, hEq⟩
    refine ⟨fun n ↦ (U n)ᶜ, fun n ↦ (hU n).isClosed_compl, ?_⟩
    rw [← compl_compl s, hEq, Set.compl_iInter]

/-- **HTT Remark 7.1.1.2.** The basis `paracompactOpenBasis X` of HTT Proposition `7.1.1.1` is
precisely the collection of open `Fσ`-subsets of `X`. -/
theorem mem_paracompactOpenBasis_iff_isOpen_and_isFσ {X : Type u} [TopologicalSpace X]
    {U : Set X} :
    U ∈ paracompactOpenBasis X ↔ IsOpen U ∧ IsFσ U :=
  Iff.rfl

/-- **HTT Remark 7.1.1.3 (explicit unit-interval witness).** In any pseudometric space `X`, every
open subset `U ⊆ X` is the positive locus `{x | 0 < f x}` of a continuous function `f : C(X, [0, 1])`
given by `min 1 (Metric.infDist x Uᶜ)` (when `U ≠ univ`) or constant `1` (when `U = univ`). -/
theorem exists_unitInterval_pos_of_isOpen_pseudoMetric {X : Type u} [PseudoMetricSpace X]
    {U : Set X} (hU : IsOpen U) :
    ∃ f : C(X, Set.Icc (0 : ℝ) 1), U = Set.ofPred fun x ↦ 0 < (f x : ℝ) := by
  by_cases hUniv : U = Set.univ
  · subst hUniv
    refine ⟨ContinuousMap.const X ⟨1, zero_le_one, le_rfl⟩, ?_⟩
    ext x
    simp
  · have hNE : Uᶜ.Nonempty := Set.nonempty_compl.mpr hUniv
    let g : X → ℝ := fun x ↦ min 1 (Metric.infDist x Uᶜ)
    have hgCont : Continuous g := continuous_const.min (Metric.continuous_infDist_pt Uᶜ)
    have hgMem (x : X) : g x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min zero_le_one Metric.infDist_nonneg, min_le_left _ _⟩
    refine ⟨⟨fun x ↦ ⟨g x, hgMem x⟩, hgCont.subtype_mk hgMem⟩, ?_⟩
    ext x
    change x ∈ U ↔ 0 < min 1 (Metric.infDist x Uᶜ)
    rw [lt_min_iff, and_iff_right zero_lt_one, ← hU.isClosed_compl.notMem_iff_infDist_pos hNE]
    simp

/-- **HTT Remark 7.1.1.3.** In any pseudometric space `X`, every open subset belongs to the open
`Fσ` basis `paracompactOpenBasis X`. -/
theorem isOpen_mem_paracompactOpenBasis_of_pseudoMetric {X : Type u} [PseudoMetricSpace X]
    {U : Set X} (hU : IsOpen U) : U ∈ paracompactOpenBasis X := by
  obtain ⟨f, hEq⟩ := exists_unitInterval_pos_of_isOpen_pseudoMetric hU
  have hf : Continuous (fun x ↦ (f x : ℝ)) := continuous_subtype_val.comp f.continuous
  refine ⟨hU, fun n ↦ Set.ofPred fun x ↦ (1 : ℝ) / (n + 1 : ℝ) ≤ (f x : ℝ),
    fun n ↦ isClosed_le continuous_const hf, ?_⟩
  rw [hEq]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
    exact ⟨n, hn.le⟩
  · rintro ⟨n, hn⟩
    exact (show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity).trans_le hn

/-- **HTT Remark 7.1.1.3 (metrizable spaces).** If a topological space `X` is metrizable
(`MetrizableSpace X`), then every open subset belongs to `paracompactOpenBasis X`. -/
theorem isOpen_mem_paracompactOpenBasis_of_metrizable {X : Type u} [TopologicalSpace X]
    [MetrizableSpace X] {U : Set X} (hU : IsOpen U) : U ∈ paracompactOpenBasis X := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact isOpen_mem_paracompactOpenBasis_of_pseudoMetric hU

/-! ### Section 2: Sequential direct limits in `TopCat` and products (HTT Remark 7.1.5.9) -/

/-- **HTT Proposition 7.1.5.8 / Remark 7.1.5.9 (sequential direct limit topology).** A monotone
sequence of subspaces `S : ℕ → Set X` exhibits `X` as the direct limit of `{S n}` if `⋃ n, S n = univ`
and a subset `U ⊆ X` is open iff each `S n ∩ U` is open in `S n`. -/
structure IsSequentialDirectLimit {X : Type u} [TopologicalSpace X] (S : ℕ → Set X) : Prop where
  mono : Monotone S
  iUnion_eq : (⋃ n, S n) = Set.univ
  isOpen_iff : ∀ U : Set X, IsOpen U ↔ ∀ n, IsOpen ((Subtype.val : S n → X) ⁻¹' U)

theorem IsSequentialDirectLimit.isClosed_iff {X : Type u} [TopologicalSpace X] {S : ℕ → Set X}
    (hS : IsSequentialDirectLimit S) (K : Set X) :
    IsClosed K ↔ ∀ n, IsClosed ((Subtype.val : S n → X) ⁻¹' K) := by
  rw [← isOpen_compl_iff, hS.isOpen_iff]
  simp only [Set.preimage_compl, isOpen_compl_iff]

/-- Universal property of a sequential direct limit: a map `f : X → Z` is continuous iff its
restriction to each `S n` is continuous. -/
theorem IsSequentialDirectLimit.continuous_iff {X : Type u} {Z : Type v}
    [TopologicalSpace X] [TopologicalSpace Z] {S : ℕ → Set X}
    (hS : IsSequentialDirectLimit S) (f : X → Z) :
    Continuous f ↔ ∀ n, Continuous (fun x : S n ↦ f x.1) := by
  constructor
  · intro hf n
    exact hf.comp continuous_subtype_val
  · intro hf
    rw [continuous_def]
    intro U hUo
    rw [hS.isOpen_iff]
    intro n
    exact (hf n).isOpen_preimage U hUo

/-- Auxiliary 2-point Sierpiński space in universe `u` used to test openness in the mixed-universe
product theorem `IsSequentialDirectLimit.prod_locallyCompact`. -/
private structure SierpTop : Type u where
  val : Bool

private instance : TopologicalSpace SierpTop.{u} where
  IsOpen s := ∀ a b : SierpTop.{u}, a ∈ s → a.val = false → b.val = true → b ∈ s
  isOpen_univ _ _ _ _ _ := trivial
  isOpen_inter s t hs ht a b hab ha hb := ⟨hs a b hab.1 ha hb, ht a b hab.2 ha hb⟩
  isOpen_sUnion S hS a b h ha hb := by
    rcases h with ⟨t, htS, hat⟩
    exact ⟨t, htS, hS t htS a b hat ha hb⟩

private theorem isOpen_sierpTop_true :
    IsOpen (Set.ofPred fun x : SierpTop.{u} ↦ x.val = true) := by
  intro a b _ _ hb
  exact hb

private theorem continuous_indicator_sierpTop {Y : Type v} [TopologicalSpace Y] {U : Set Y}
    (hU : IsOpen U) :
    Continuous (fun y : Y ↦ (⟨@decide (y ∈ U) (Classical.propDecidable _)⟩ : SierpTop.{u})) := by
  rw [continuous_def]
  intro s hs
  by_cases hF : (⟨false⟩ : SierpTop.{u}) ∈ s
  · have hT : (⟨true⟩ : SierpTop.{u}) ∈ s := hs ⟨false⟩ ⟨true⟩ hF rfl rfl
    have hEq : (fun y : Y ↦ (⟨@decide (y ∈ U) (Classical.propDecidable _)⟩ : SierpTop.{u})) ⁻¹' s =
        Set.univ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      cases h : @decide (y ∈ U) (Classical.propDecidable _)
      · exact hF
      · exact hT
    rw [hEq]
    exact isOpen_univ
  · by_cases hT : (⟨true⟩ : SierpTop.{u}) ∈ s
    · have hEq : (fun y : Y ↦ (⟨@decide (y ∈ U) (Classical.propDecidable _)⟩ : SierpTop.{u})) ⁻¹' s =
          U := by
        ext y
        simp only [Set.mem_preimage]
        by_cases hy : y ∈ U
        · simp [hy, hT]
        · simp [hy, hF]
      rw [hEq]
      exact hU
    · have hEq : (fun y : Y ↦ (⟨@decide (y ∈ U) (Classical.propDecidable _)⟩ : SierpTop.{u})) ⁻¹' s =
          ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        cases h : @decide (y ∈ U) (Classical.propDecidable _)
        · exact hF
        · exact hT
      rw [hEq]
      exact isOpen_empty

/-- **HTT Remark 7.1.5.9 (bridge to `TopologicalTowerProducts`).** A monotone sequence of subspaces
`S : ℕ → Set X` satisfies `IsSequentialDirectLimit S` iff the inclusion cocone
`TopologicalTowerProducts.subsetTowerCocone S hMono` is a colimit cocone in `TopCat.{u}`. -/
theorem isSequentialDirectLimit_iff_nonempty_isColimit {X : Type u} [TopologicalSpace X]
    {S : ℕ → Set X} (hMono : Monotone S) :
    IsSequentialDirectLimit S ↔
      Nonempty (Limits.IsColimit (TopologicalTowerProducts.subsetTowerCocone S hMono)) := by
  rw [TopologicalTowerProducts.subsetTowerCocone_isColimit_iff S hMono]
  exact ⟨fun hS ↦ ⟨hS.iUnion_eq, hS.isOpen_iff⟩, fun ⟨hU, hO⟩ ↦ ⟨hMono, hU, hO⟩⟩

/-- If each inclusion `S n ⊆ S (n + 1)` is a closed embedding in a sequential direct limit `X`,
then every `S n` is closed in `X`. -/
theorem IsSequentialDirectLimit.isClosed_of_isClosed_succ {X : Type u} [TopologicalSpace X]
    {S : ℕ → Set X} (hS : IsSequentialDirectLimit S)
    (hClosedSucc : ∀ n, IsClosed ((Subtype.val : S (n + 1) → X) ⁻¹' S n)) :
    ∀ n, IsClosed (S n) := by
  intro n
  rw [hS.isClosed_iff]
  intro m
  rcases le_total m n with hmn | hnm
  · have hEq : (Subtype.val : S m → X) ⁻¹' S n = Set.univ := by
      ext ⟨x, hx⟩
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      exact hS.mono hmn hx
    rw [hEq]
    exact isClosed_univ
  · induction hnm with
    | refl =>
      have hEq : (Subtype.val : S n → X) ⁻¹' S n = Set.univ := by
        ext ⟨x, hx⟩; simp
      rw [hEq]
      exact isClosed_univ
    | @step k hnk ih =>
      let i : S k → S (k + 1) := Set.inclusion (hS.mono (Nat.le_succ k))
      have hi : IsClosedEmbedding i :=
        ⟨⟨IsInducing.subtypeVal.of_comp_iff.mp IsInducing.subtypeVal, Set.inclusion_injective _⟩, by
          have hRange : Set.range i = (Subtype.val : S (k + 1) → X) ⁻¹' S k := by
            ext ⟨y, hy⟩
            simp only [Set.mem_range, Set.mem_preimage, i, Set.inclusion]
            constructor
            · rintro ⟨⟨x, hx⟩, hEq⟩
              have hxy : x = y := congrArg Subtype.val hEq
              exact hxy ▸ hx
            · intro hyk
              exact ⟨⟨y, hyk⟩, rfl⟩
          rw [hRange]
          exact hClosedSucc k⟩
      have hEq : (Subtype.val : S (k + 1) → X) ⁻¹' S n =
          i '' ((Subtype.val : S k → X) ⁻¹' S n) := by
        ext ⟨y, hy⟩
        simp only [Set.mem_preimage, Set.mem_image, i, Set.inclusion]
        constructor
        · intro hyn
          exact ⟨⟨y, hS.mono hnk hyn⟩, hyn, rfl⟩
        · rintro ⟨⟨x, _⟩, hxn, hEq⟩
          have hxy : x = y := congrArg Subtype.val hEq
          exact hxy ▸ hxn
      rw [hEq]
      exact hi.isClosedMap _ ih

/-- **Mixed-universe product stability extending HTT Remark 7.1.5.9.** If `X : Type u` is the
sequential direct limit of `{S n}` and `Y : Type v` is locally compact (`LocallyCompactSpace Y`),
then `X × Y` is the sequential direct limit of `{S n ×ˢ univ}` — proved via the compact-open
adjunction `C(X × Y, Z) ≃ C(X, C(Y, Z))`. Unlike `TopologicalTowerProducts.subsetTowerCocone_product_isColimit`
(which works in a single universe `TopCat.{u}`), this holds across distinct universes `u` and `v`. -/
theorem IsSequentialDirectLimit.prod_locallyCompact {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace Y]
    {S : ℕ → Set X} (hS : IsSequentialDirectLimit S) :
    IsSequentialDirectLimit (fun n ↦ S n ×ˢ (Set.univ : Set Y)) where
  mono m n hmn := Set.prod_mono (hS.mono hmn) Set.Subset.rfl
  iUnion_eq := by
    ext ⟨x, y⟩
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, and_true, iff_true]
    have hx : x ∈ ⋃ n, S n := by rw [hS.iUnion_eq]; trivial
    exact Set.mem_iUnion.mp hx
  isOpen_iff U := by
    constructor
    · intro hUo n
      exact continuous_subtype_val.isOpen_preimage U hUo
    · intro hOpenAll
      classical
      let χ (p : X × Y) : SierpTop.{u} := ⟨@decide (p ∈ U) (Classical.propDecidable _)⟩
      have hContSlice (n : ℕ) : Continuous (fun p : S n × Y ↦ χ (p.1.1, p.2)) := by
        let e : S n × Y → ↑(S n ×ˢ (Set.univ : Set Y)) := fun p ↦ ⟨(p.1.1, p.2), p.1.2, trivial⟩
        have heCont : Continuous e :=
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _
        have hOpenPre : IsOpen (e ⁻¹' ((Subtype.val : ↑(S n ×ˢ (Set.univ : Set Y)) → X × Y) ⁻¹' U)) :=
          heCont.isOpen_preimage _ (hOpenAll n)
        exact continuous_indicator_sierpTop hOpenPre
      have hContY (x : X) : Continuous (fun y : Y ↦ χ (x, y)) := by
        have hx : x ∈ ⋃ n, S n := by rw [hS.iUnion_eq]; trivial
        obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
        exact (hContSlice n).comp ((continuous_const (y := (⟨x, hxn⟩ : S n))).prodMk continuous_id)
      let g : X → C(Y, SierpTop.{u}) := fun x ↦ ⟨fun y ↦ χ (x, y), hContY x⟩
      have hgCont : Continuous g := by
        rw [hS.continuous_iff]
        intro n
        exact ContinuousMap.continuous_of_continuous_uncurry (fun x : S n ↦ g x.1) (hContSlice n)
      have hχCont : Continuous χ :=
        ContinuousMap.continuous_uncurry_of_continuous ⟨g, hgCont⟩
      have hPre : χ ⁻¹' (Set.ofPred fun z : SierpTop.{u} ↦ z.val = true) = U := by
        ext p
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, χ, decide_eq_true_eq]
      rw [← hPre]
      exact hχCont.isOpen_preimage _ isOpen_sierpTop_true

/-- **Mixed-universe standard topological simplex specialization.** If `X : Type u` is the sequential
direct limit of `{S n}`, then `X × |Δ^k|` (for unlifted `Convexity.StdSimplex ℝ (Fin (k + 1)) : Type 0`)
is the sequential direct limit of `{S n × |Δ^k|}` for every `k : ℕ`. -/
theorem IsSequentialDirectLimit.prod_stdSimplex {X : Type u} [TopologicalSpace X]
    {S : ℕ → Set X} (hS : IsSequentialDirectLimit S) (k : ℕ) :
    IsSequentialDirectLimit
      (fun n ↦ S n ×ˢ (Set.univ : Set (Convexity.StdSimplex ℝ (Fin (k + 1))))) := by
  have : T2Space (Convexity.StdSimplex ℝ (Fin (k + 1))) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  exact hS.prod_locallyCompact

/-! ### Section 3: Michael's theorem (regular + `σ`-locally finite refinements ⇒ paracompact) -/

/-- A topological space `X` has *countably locally finite (`σ`-locally finite) open refinements*
(HTT Remark `7.1.5.10`, citing Munkres [60]) if every open covering `{U a}` of `X` admits an open
refinement indexed by `Σ n : ℕ, β n` such that each subfamily `{V n b}_{b : β n}` is locally finite. -/
@[expose]
def HasSigmaLocallyFiniteRefinements (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (α : Type u) (U : α → Set X), (∀ a, IsOpen (U a)) → (⋃ a, U a) = Set.univ →
    ∃ (β : ℕ → Type u) (V : ∀ n, β n → Set X),
      (∀ n b, IsOpen (V n b)) ∧
      (∀ n, LocallyFinite (V n)) ∧
      (⋃ n, ⋃ b, V n b) = Set.univ ∧
      (∀ n b, ∃ a, V n b ⊆ U a)

/-- **Michael's theorem (1953) / Munkres Lemma 41.3.** Every regular topological space in which
every open covering admits a countably locally finite (`σ`-locally finite) open refinement is
paracompact (`ParacompactSpace X`). -/
theorem paracompactSpace_of_sigmaLocallyFinite (X : Type u) [TopologicalSpace X]
    [RegularSpace X] (hSigma : HasSigmaLocallyFiniteRefinements X) :
    ParacompactSpace X := by
  classical
  -- Step 1: Any countable open cover `W : ℕ → Set X` has a locally finite open refinement:
  have hCountable (W : ℕ → Set X) (hWo : ∀ n, IsOpen (W n)) (hWCov : (⋃ n, W n) = Set.univ) :
      ∃ (H : ℕ → Set X) (r : ℕ → ℕ),
        (∀ m, IsOpen (H m)) ∧ LocallyFinite H ∧ (⋃ m, H m) = Set.univ ∧
        (∀ m, H m ⊆ W (r m)) := by
    -- By regularity, choose for each `x : X` an open neighborhood `O x` with `closure (O x) ⊆ W (n x)`:
    have hReg (x : X) : ∃ (n : ℕ) (O : Set X), IsOpen O ∧ x ∈ O ∧ closure O ⊆ W n := by
      have hx : x ∈ ⋃ n, W n := by rw [hWCov]; trivial
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
      have hNhds : W n ∈ 𝓝ˢ ({x} : Set X) := by
        rw [nhdsSet_singleton]
        exact (hWo n).mem_nhds hxn
      obtain ⟨O, hOo, hxO, hCl⟩ := isCompact_singleton.exists_isOpen_closure_subset hNhds
      exact ⟨n, O, hOo, hxO rfl, hCl⟩
    choose nX O hOo hxO hOCl using hReg
    have hOCov : (⋃ x : X, O x) = Set.univ := by
      apply Set.Subset.antisymm (Set.subset_univ _)
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, hxO x⟩
    -- Take a `σ`-locally finite open refinement `{D k b}` of `{O x}`:
    obtain ⟨γ, D, hDo, hDLF, hDCov, hDSub⟩ := hSigma X O hOo hOCov
    have hDCl (k : ℕ) (b : γ k) : ∃ n : ℕ, closure (D k b) ⊆ W n := by
      obtain ⟨x, hx⟩ := hDSub k b
      exact ⟨nX x, (closure_mono hx).trans (hOCl x)⟩
    -- Group by `(k, n) : ℕ × ℕ`:
    let G (p : ℕ × ℕ) : Set X := ⋃ (b : γ p.1) (_ : closure (D p.1 b) ⊆ W p.2), D p.1 b
    let F (p : ℕ × ℕ) : Set X := ⋃ (b : γ p.1) (_ : closure (D p.1 b) ⊆ W p.2), closure (D p.1 b)
    have hGo (p : ℕ × ℕ) : IsOpen (G p) :=
      isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦ hDo p.1 b
    have hFc (p : ℕ × ℕ) : IsClosed (F p) := by
      let S : Set (γ p.1) := Set.ofPred fun b ↦ closure (D p.1 b) ⊆ W p.2
      have hEq : F p = ⋃ b : S, closure (D p.1 b.1) := by
        ext x
        simp [F, S]
      rw [hEq]
      exact ((hDLF p.1).closure.comp_injective Subtype.val_injective).isClosed_iUnion
        fun _ ↦ isClosed_closure
    have hGF (p : ℕ × ℕ) : G p ⊆ F p :=
      Set.iUnion₂_mono fun _ _ ↦ subset_closure
    have hFW (p : ℕ × ℕ) : F p ⊆ W p.2 :=
      Set.iUnion₂_subset fun _ h ↦ h
    have hGCov : (⋃ p : ℕ × ℕ, G p) = Set.univ := by
      apply Set.Subset.antisymm (Set.subset_univ _)
      intro x _
      have hx : x ∈ ⋃ k, ⋃ b, D k b := by rw [hDCov]; trivial
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
      obtain ⟨b, hxb⟩ := Set.mem_iUnion.mp hxk
      obtain ⟨n, hbn⟩ := hDCl k b
      exact Set.mem_iUnion.mpr ⟨(k, n), Set.mem_iUnion₂.mpr ⟨b, hbn, hxb⟩⟩
    -- Re-index `ℕ × ℕ` by `ℕ`:
    let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
    let G' (m : ℕ) : Set X := G (e m)
    let F' (m : ℕ) : Set X := F (e m)
    let r (m : ℕ) : ℕ := (e m).2
    let H (m : ℕ) : Set X := W (r m) \ ⋃ (j : Fin m), F' j.1
    refine ⟨H, r, ?_, ?_, ?_, fun _ ↦ Set.sdiff_subset⟩
    · intro m
      exact (hWo (r m)).sdiff (isClosed_iUnion_of_finite fun j ↦ hFc (e j.1))
    · intro x
      have hx : x ∈ ⋃ p : ℕ × ℕ, G p := by rw [hGCov]; trivial
      obtain ⟨p, hxp⟩ := Set.mem_iUnion.mp hx
      let m₀ := e.symm p
      have hxm₀ : x ∈ G' m₀ := by simpa only [G', m₀, Equiv.apply_symm_apply] using hxp
      refine ⟨G' m₀, (hGo (e m₀)).mem_nhds hxm₀, (Set.finite_Iic m₀).subset ?_⟩
      rintro m ⟨y, hyH, hyG⟩
      by_contra hNotLe
      have hLt : m₀ < m := Nat.lt_of_not_ge hNotLe
      exact hyH.2 (Set.mem_iUnion.mpr ⟨⟨m₀, hLt⟩, hGF (e m₀) hyG⟩)
    · apply Set.Subset.antisymm (Set.subset_univ _)
      intro x _
      have hEx : ∃ m : ℕ, x ∈ F' m := by
        have hx : x ∈ ⋃ p : ℕ × ℕ, G p := by rw [hGCov]; trivial
        obtain ⟨p, hxp⟩ := Set.mem_iUnion.mp hx
        exact ⟨e.symm p, by simpa only [F', Equiv.apply_symm_apply] using hGF p hxp⟩
      let m := Nat.find hEx
      have hm : x ∈ F' m := Nat.find_spec hEx
      refine Set.mem_iUnion.mpr ⟨m, hFW (e m) hm, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro j
      exact Nat.find_min hEx j.isLt
  -- Step 2: Refine any open cover `U : ι → Set X` to a locally finite open cover:
  refine ⟨fun ι U hUo hUCov ↦ ?_⟩
  obtain ⟨β, V, hVo, hVLF, hVCov, hVSub⟩ := hSigma ι U hUo hUCov
  let W (n : ℕ) : Set X := ⋃ b : β n, V n b
  have hWo (n : ℕ) : IsOpen (W n) := isOpen_iUnion (hVo n)
  have hWCov : (⋃ n, W n) = Set.univ := hVCov
  obtain ⟨H, r, hHo, hHLF, hHCov, hHSub⟩ := hCountable W hWo hWCov
  let κ : Type u := Σ m : ℕ, β (r m)
  let T (p : κ) : Set X := H p.1 ∩ V (r p.1) p.2
  have hTo (p : κ) : IsOpen (T p) := (hHo p.1).inter (hVo (r p.1) p.2)
  have hTCov : (⋃ p : κ, T p) = Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    have hxH : x ∈ ⋃ m, H m := by rw [hHCov]; trivial
    obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hxH
    obtain ⟨b, hxb⟩ := Set.mem_iUnion.mp (hHSub m hxm)
    exact Set.mem_iUnion.mpr ⟨⟨m, b⟩, hxm, hxb⟩
  have hTLF : LocallyFinite T := by
    intro x
    obtain ⟨N₀, hN₀, hFin₀⟩ := hHLF x
    choose N hN hFinN using fun m ↦ hVLF (r m) x
    let M₀ : Set ℕ := Set.ofPred fun m ↦ (H m ∩ N₀).Nonempty
    refine ⟨N₀ ∩ ⋂ m ∈ M₀, N m,
      Filter.inter_mem hN₀ ((Filter.biInter_mem hFin₀).2 fun m _ ↦ hN m), ?_⟩
    refine (hFin₀.biUnion fun m _ ↦ (hFinN m).image (fun b ↦ (⟨m, b⟩ : κ))).subset ?_
    rintro ⟨m, b⟩ ⟨y, ⟨hyH, hyV⟩, hyN₀, hyNM⟩
    have hmM₀ : m ∈ M₀ := ⟨y, hyH, hyN₀⟩
    exact Set.mem_iUnion₂.mpr ⟨m, hmM₀, Set.mem_image_of_mem _
      ⟨y, hyV, Set.mem_iInter₂.mp hyNM m hmM₀⟩⟩
  have hTSub (p : κ) : ∃ i : ι, T p ⊆ U i := by
    obtain ⟨i, hi⟩ := hVSub (r p.1) p.2
    exact ⟨i, Set.inter_subset_right.trans hi⟩
  exact ⟨κ, T, hTo, hTCov, hTLF, hTSub⟩

/-! ### Section 4: Normality, Hausdorffness, and Paracompactness of Sequential Direct Limits (HTT Remark 7.1.5.10) -/

/-- Helper: pasting two continuous functions on closed subsets `A, B` of a space `Y` that agree on
`A ∩ B` produces a continuous function on `A ∪ B`. -/
private theorem continuous_pasting_two_closed {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {A B : Set Y} (hA : IsClosed A) (hB : IsClosed B)
    (f : C(A, Z)) (g : C(B, Z))
    (hAgree : ∀ (y : Y) (hyA : y ∈ A) (hyB : y ∈ B), f ⟨y, hyA⟩ = g ⟨y, hyB⟩) :
    ∃ h : C(↑(A ∪ B), Z),
      (∀ (y : Y) (hyA : y ∈ A), h ⟨y, Or.inl hyA⟩ = f ⟨y, hyA⟩) ∧
      (∀ (y : Y) (hyB : y ∈ B), h ⟨y, Or.inr hyB⟩ = g ⟨y, hyB⟩) := by
  classical
  let hFun (y : ↑(A ∪ B)) : Z := if hyA : y.1 ∈ A then f ⟨y.1, hyA⟩ else g ⟨y.1, y.2.resolve_left hyA⟩
  have hOnA (y : Y) (hyA : y ∈ A) : hFun ⟨y, Or.inl hyA⟩ = f ⟨y, hyA⟩ := by
    simp [hFun, hyA]
  have hOnB (y : Y) (hyB : y ∈ B) : hFun ⟨y, Or.inr hyB⟩ = g ⟨y, hyB⟩ := by
    by_cases hyA : y ∈ A
    · simp only [hFun, hyA, ↓reduceDIte]
      exact hAgree y hyA hyB
    · simp [hFun, hyA]
  have hCont : Continuous hFun := by
    let A' : Set ↑(A ∪ B) := Subtype.val ⁻¹' A
    let B' : Set ↑(A ∪ B) := Subtype.val ⁻¹' B
    let fA : C(A', Z) :=
      ⟨fun z ↦ f ⟨z.1.1, z.2⟩,
        f.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
    let fB : C(B', Z) :=
      ⟨fun z ↦ g ⟨z.1.1, z.2⟩,
        g.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
    have hContA : ContinuousOn hFun A' := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : A'.domRestrict hFun = (fA : A' → Z) := by
        funext z
        exact hOnA z.1.1 z.2
      rw [heq]
      exact fA.continuous
    have hContB : ContinuousOn hFun B' := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : B'.domRestrict hFun = (fB : B' → Z) := by
        funext z
        exact hOnB z.1.1 z.2
      rw [heq]
      exact fB.continuous
    have hCover : A' ∪ B' = Set.univ := by
      ext z
      exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ z.2⟩
    rw [← continuousOn_univ, ← hCover]
    exact hContA.union_of_isClosed hContB
      (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val)
  exact ⟨⟨hFun, hCont⟩, hOnA, hOnB⟩

/-- Any sequential direct limit of closed embeddings of normal spaces is normal (`NormalSpace X`),
proved by inductive Tietze extension of a separating function `f : X → ℝ` taking values `0` on `A`
and `1` on `B`. -/
theorem normalSpace_of_isSequentialDirectLimit_closed {X : Type u} [TopologicalSpace X]
    {S : ℕ → Set X} (hS : IsSequentialDirectLimit S)
    (hClosed : ∀ n, IsClosed (S n))
    (hNorm : ∀ n, NormalSpace (S n)) :
    NormalSpace X := by
  classical
  refine ⟨fun A B hA hB hDisj ↦ ?_⟩
  -- Inductively construct compatible continuous functions `f n : C(S n, ℝ)` equal to `0` on `A ∩ S n`
  -- and `1` on `B ∩ S n`:
  have hStep : ∀ (n : ℕ) (f : C(S n, ℝ)),
      (∀ x : S n, x.1 ∈ A → f x = 0) →
      (∀ x : S n, x.1 ∈ B → f x = 1) →
      ∃ f' : C(S (n + 1), ℝ),
        (∀ x : S n, f' ⟨x.1, hS.mono (Nat.le_succ n) x.2⟩ = f x) ∧
        (∀ x : S (n + 1), x.1 ∈ A → f' x = 0) ∧
        (∀ x : S (n + 1), x.1 ∈ B → f' x = 1) := by
    intro n f hfA hfB
    let : NormalSpace (S (n + 1)) := hNorm (n + 1)
    let Sn : Set (S (n + 1)) := Subtype.val ⁻¹' S n
    let An : Set (S (n + 1)) := Subtype.val ⁻¹' A
    let Bn : Set (S (n + 1)) := Subtype.val ⁻¹' B
    have hSnC : IsClosed Sn := (hClosed n).preimage continuous_subtype_val
    have hAnC : IsClosed An := hA.preimage continuous_subtype_val
    have hBnC : IsClosed Bn := hB.preimage continuous_subtype_val
    -- First paste `0` on `An` and `1` on `Bn`:
    obtain ⟨gAB, hgA, hgB⟩ := continuous_pasting_two_closed hAnC hBnC
      (ContinuousMap.const An (0 : ℝ)) (ContinuousMap.const Bn (1 : ℝ))
      (fun y hyA hyB ↦ (Set.disjoint_left.mp hDisj hyA hyB).elim)
    -- Next paste `f` on `Sn` and `gAB` on `An ∪ Bn`:
    let fOnSn : C(Sn, ℝ) :=
      ⟨fun y ↦ f ⟨y.1.1, y.2⟩, f.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
    obtain ⟨gAll, hgSn, hgAB⟩ := continuous_pasting_two_closed hSnC (hAnC.union hBnC)
      fOnSn gAB (fun y hySn hyAB ↦ by
        rcases hyAB with hyA | hyB
        · rw [hgA y hyA]; exact hfA ⟨y.1, hySn⟩ hyA
        · rw [hgB y hyB]; exact hfB ⟨y.1, hySn⟩ hyB)
    -- Apply Tietze extension on the normal space `S (n + 1)`:
    obtain ⟨f', hf'⟩ := gAll.exists_restrict_eq (hSnC.union (hAnC.union hBnC))
    refine ⟨f', ?_, ?_, ?_⟩
    · intro x
      let y : S (n + 1) := ⟨x.1, hS.mono (Nat.le_succ n) x.2⟩
      have hy : y ∈ Sn ∪ (An ∪ Bn) := Or.inl x.2
      have hEq := congrArg (fun φ : C(↑(Sn ∪ (An ∪ Bn)), ℝ) ↦ φ ⟨y, hy⟩) hf'
      exact hEq.trans (hgSn y x.2)
    · intro x hxA
      have hy : x ∈ Sn ∪ (An ∪ Bn) := Or.inr (Or.inl hxA)
      have hEq := congrArg (fun φ : C(↑(Sn ∪ (An ∪ Bn)), ℝ) ↦ φ ⟨x, hy⟩) hf'
      exact hEq.trans ((hgAB x (Or.inl hxA)).trans (hgA x hxA))
    · intro x hxB
      have hy : x ∈ Sn ∪ (An ∪ Bn) := Or.inr (Or.inr hxB)
      have hEq := congrArg (fun φ : C(↑(Sn ∪ (An ∪ Bn)), ℝ) ↦ φ ⟨x, hy⟩) hf'
      exact hEq.trans ((hgAB x (Or.inr hxB)).trans (hgB x hxB))
  -- Base case `n = 0` via Urysohn's lemma on normal `S 0`:
  have hBase : ∃ f₀ : C(S 0, ℝ),
      (∀ x : S 0, x.1 ∈ A → f₀ x = 0) ∧ (∀ x : S 0, x.1 ∈ B → f₀ x = 1) := by
    let : NormalSpace (S 0) := hNorm 0
    have hA0 : IsClosed ((Subtype.val : S 0 → X) ⁻¹' A) := hA.preimage continuous_subtype_val
    have hB0 : IsClosed ((Subtype.val : S 0 → X) ⁻¹' B) := hB.preimage continuous_subtype_val
    obtain ⟨f₀, h0, h1, _⟩ := exists_continuous_zero_one_of_isClosed hA0 hB0
      (hDisj.preimage Subtype.val)
    exact ⟨f₀, fun x hx ↦ h0 hx, fun x hx ↦ h1 hx⟩
  -- Build the compatible sequence `seq : ∀ n, { f : C(S n, ℝ) // ... }` by `Nat.rec`:
  let P (n : ℕ) := { f : C(S n, ℝ) //
    (∀ x : S n, x.1 ∈ A → f x = 0) ∧ (∀ x : S n, x.1 ∈ B → f x = 1) }
  let seq : ∀ n : ℕ, P n := Nat.rec
    ⟨hBase.choose, hBase.choose_spec⟩
    (fun n prev ↦
      let h := hStep n prev.1 prev.2.1 prev.2.2
      ⟨h.choose, h.choose_spec.2.1, h.choose_spec.2.2⟩)
  have hSeqStep (n : ℕ) (x : S n) :
      (seq (n + 1)).1 ⟨x.1, hS.mono (Nat.le_succ n) x.2⟩ = (seq n).1 x :=
    (hStep n (seq n).1 (seq n).2.1 (seq n).2.2).choose_spec.1 x
  have hSeqCompat : ∀ {m n : ℕ} (hmn : m ≤ n) (x : S m),
      (seq n).1 ⟨x.1, hS.mono hmn x.2⟩ = (seq m).1 x := by
    intro m n hmn x
    induction hmn with
    | refl => rfl
    | @step k hmk ih => exact (hSeqStep k ⟨x.1, hS.mono hmk x.2⟩).trans ih
  -- Assemble the global continuous function `f : X → ℝ`:
  have hPick (x : X) : ∃ n : ℕ, x ∈ S n := by
    have hx : x ∈ ⋃ n, S n := by rw [hS.iUnion_eq]; trivial
    exact Set.mem_iUnion.mp hx
  let f (x : X) : ℝ := (seq (hPick x).choose).1 ⟨x, (hPick x).choose_spec⟩
  have hf_eq (n : ℕ) (x : S n) : f x.1 = (seq n).1 x := by
    let m := (hPick x.1).choose
    have hxm : x.1 ∈ S m := (hPick x.1).choose_spec
    have h1 := hSeqCompat (le_max_left m n) ⟨x.1, hxm⟩
    have h2 := hSeqCompat (le_max_right m n) x
    exact h1.symm.trans h2
  have hfCont : Continuous f :=
    (hS.continuous_iff f).2 fun n ↦ (seq n).1.continuous.congr fun x ↦ (hf_eq n x).symm
  refine ⟨Set.ofPred fun x ↦ f x < 1 / 2, Set.ofPred fun x ↦ 1 / 2 < f x,
    isOpen_lt hfCont continuous_const, isOpen_lt continuous_const hfCont, ?_, ?_, ?_⟩
  · intro x hxA
    obtain ⟨n, hxn⟩ := hPick x
    change f x < 1 / 2
    rw [hf_eq n ⟨x, hxn⟩, (seq n).2.1 ⟨x, hxn⟩ hxA]
    norm_num
  · intro x hxB
    obtain ⟨n, hxn⟩ := hPick x
    change 1 / 2 < f x
    rw [hf_eq n ⟨x, hxn⟩, (seq n).2.2 ⟨x, hxn⟩ hxB]
    norm_num
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    change f x < 1 / 2 at hx1
    change 1 / 2 < f x at hx2
    linarith

/-- Any sequential direct limit of `T1Space` subspaces is `T1Space`. -/
theorem t1Space_of_isSequentialDirectLimit {X : Type u} [TopologicalSpace X]
    {S : ℕ → Set X} (hS : IsSequentialDirectLimit S)
    (hT1 : ∀ n, T1Space (S n)) :
    T1Space X := by
  refine ⟨fun x ↦ ?_⟩
  rw [hS.isClosed_iff]
  intro n
  let : T1Space (S n) := hT1 n
  by_cases hxn : x ∈ S n
  · have hEq : (Subtype.val : S n → X) ⁻¹' {x} = {⟨x, hxn⟩} := by
      ext ⟨y, hy⟩; simp [Subtype.ext_iff]
    rw [hEq]
    exact isClosed_singleton
  · have hEq : (Subtype.val : S n → X) ⁻¹' {x} = ∅ := by
      ext ⟨y, hy⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro rfl
      exact hxn hy
    rw [hEq]
    exact isClosed_empty

/-- Any sequential direct limit of closed embeddings of normal `T1Space` (in particular paracompact
Hausdorff) spaces is Hausdorff (`T2Space X`). -/
theorem t2Space_of_isSequentialDirectLimit_closed {X : Type u} [TopologicalSpace X]
    {S : ℕ → Set X} (hS : IsSequentialDirectLimit S)
    (hClosed : ∀ n, IsClosed (S n))
    (hT1 : ∀ n, T1Space (S n))
    (hNorm : ∀ n, NormalSpace (S n)) :
    T2Space X := by
  have : NormalSpace X := normalSpace_of_isSequentialDirectLimit_closed hS hClosed hNorm
  have : T1Space X := t1Space_of_isSequentialDirectLimit hS hT1
  infer_instance

/-- **HTT Remark 7.1.5.10 (condition (b): open neighborhood retractions).** For each `n : ℕ`, there
exists an open neighborhood `Y n` of `S n` in `S (n + 1)` together with a continuous retraction
`r n : Y n → S n` fixing `S n`. -/
structure HasSequentialRetractions {X : Type u} [TopologicalSpace X] (S : ℕ → Set X)
    (hMono : Monotone S) where
  /-- Open neighborhood `Y n` of `S n` inside `S (n + 1)`. -/
  nbhd : ∀ n : ℕ, Set (S (n + 1))
  isOpen_nbhd : ∀ n : ℕ, IsOpen (nbhd n)
  subset_nbhd : ∀ (n : ℕ) (x : S n), (⟨x.1, hMono (Nat.le_succ n) x.2⟩ : S (n + 1)) ∈ nbhd n
  /-- Continuous retraction `r n : Y n → S n`. -/
  retract : ∀ n : ℕ, C(nbhd n, S n)
  retract_self : ∀ (n : ℕ) (x : S n),
    retract n ⟨⟨x.1, hMono (Nat.le_succ n) x.2⟩, subset_nbhd n x⟩ = x

/-- **HTT Remark 7.1.5.10 (core construction: `σ`-locally finite open refinements).** Let `X` be
the sequential direct limit of closed subspaces `S 0 ⊆ S 1 ⊆ ···` where each `S n` is paracompact
and normal, and each `S n` admits an open neighborhood retraction `r n : Y n → S n` in `S (n + 1)`.
Then every open covering of `X` admits a countably locally finite (`σ`-locally finite) open
refinement (executing Lurie's exact `V_β(m)` and `S_x(k)` construction). -/
theorem hasSigmaLocallyFiniteRefinements_of_sequential_retract_filtration
    {X : Type u} [TopologicalSpace X] {S : ℕ → Set X}
    (hS : IsSequentialDirectLimit S)
    (hClosed : ∀ n, IsClosed (S n))
    (hNorm : ∀ n, NormalSpace (S n))
    (hPara : ∀ n, ParacompactSpace (S n))
    (R : HasSequentialRetractions S hS.mono) :
    HasSigmaLocallyFiniteRefinements X := by
  classical
  -- For each `m : ℕ`, choose an open neighborhood `Z m` of `S m` in `S (m + 1)` with
  -- `closure (Z m) ⊆ R.nbhd m` (by normality of `S (m + 1)`):
  have hZEx (m : ℕ) : ∃ Z : Set (S (m + 1)),
      IsOpen Z ∧
      (∀ x : S m, (⟨x.1, hS.mono (Nat.le_succ m) x.2⟩ : S (m + 1)) ∈ Z) ∧
      closure Z ⊆ R.nbhd m := by
    let : NormalSpace (S (m + 1)) := hNorm (m + 1)
    let Sm : Set (S (m + 1)) := Subtype.val ⁻¹' S m
    have hSmClosed : IsClosed Sm := (hClosed m).preimage continuous_subtype_val
    have hSmSub : Sm ⊆ R.nbhd m := fun x hx ↦ R.subset_nbhd m ⟨x.1, hx⟩
    obtain ⟨Z, hZo, hSmZ, hZCl⟩ := normal_exists_closure_subset hSmClosed (R.isOpen_nbhd m) hSmSub
    exact ⟨Z, hZo, fun x ↦ hSmZ x.2, hZCl⟩
  choose Z hZo hSmZ hZCl using hZEx
  -- Now let `{U a}` be any open covering of `X`:
  intro α U hUo hUCov
  -- For each `n : ℕ`, pick a locally finite open refinement `{W n a}` of `{U a ∩ S n}` on `S n`:
  have hStageRef (n : ℕ) :
      ∃ W : α → Set (S n),
        (∀ a, IsOpen (W a)) ∧ (⋃ a, W a) = Set.univ ∧ LocallyFinite W ∧
        (∀ a, W a ⊆ Subtype.val ⁻¹' U a) := by
    let : ParacompactSpace (S n) := hPara n
    exact precise_refinement (fun a ↦ (Subtype.val : S n → X) ⁻¹' U a)
      (fun a ↦ (hUo a).preimage continuous_subtype_val)
      (by ext ⟨x, hx⟩; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
          have h : x ∈ ⋃ a, U a := by rw [hUCov]; trivial
          exact Set.mem_iUnion.mp h)
  choose W hWo hWCov hWLF hWSub using hStageRef
  -- For each `n : ℕ`, `a : α`, inductively define `Vstep n a k : Set (S k)` for ALL `k : ℕ`:
  -- for `k ≤ n`, `Vstep n a k = S k ∩ W n a`; for `k ≥ n`, `Vstep n a (k + 1)` retracts from
  -- `Vstep n a k` via `Z k` and `R.retract k`, intersected with `U a`.
  let Vstep (n : ℕ) (a : α) : ∀ k : ℕ, Set (S k) :=
    Nat.rec
      ((Subtype.val : S 0 → X) ⁻¹' ((Subtype.val : S n → X) '' W n a))
      (fun k prev ↦
        if k + 1 ≤ n then
          (Subtype.val : S (k + 1) → X) ⁻¹' ((Subtype.val : S n → X) '' W n a)
        else
          Set.ofPred fun z : S (k + 1) ↦
            ∃ hz : z ∈ Z k,
              R.retract k ⟨z, hZCl k (subset_closure hz)⟩ ∈ prev ∧ z.1 ∈ U a)
  have hVstepLE (n : ℕ) (a : α) {k : ℕ} (hkn : k ≤ n) :
      Vstep n a k = (Subtype.val : S k → X) ⁻¹' ((Subtype.val : S n → X) '' W n a) := by
    cases k with
    | zero => rfl
    | succ k => dsimp only [Vstep]; exact ite_eq_left_iff.mpr fun h ↦ (h hkn).elim
  have hVstepEqSelf (n : ℕ) (a : α) : Vstep n a n = W n a := by
    rw [hVstepLE n a le_rfl, Set.preimage_image_eq _ Subtype.val_injective]
  have hVstepSucc (n : ℕ) (a : α) {k : ℕ} (hnk : n ≤ k) :
      Vstep n a (k + 1) = Set.ofPred fun z : S (k + 1) ↦
        ∃ hz : z ∈ Z k,
          R.retract k ⟨z, hZCl k (subset_closure hz)⟩ ∈ Vstep n a k ∧ z.1 ∈ U a := by
    have hNot : ¬ k + 1 ≤ n := by omega
    dsimp only [Vstep]; exact ite_eq_right_iff.mpr fun h ↦ (hNot h).elim
  have hVstepOpen (n : ℕ) (a : α) : ∀ k : ℕ, IsOpen (Vstep n a k) := by
    intro k
    induction k with
    | zero =>
      rw [hVstepLE n a (Nat.zero_le n)]
      have hEq : (Subtype.val : S 0 → X) ⁻¹' ((Subtype.val : S n → X) '' W n a) =
          (Set.inclusion (hS.mono (Nat.zero_le n))) ⁻¹' W n a := by
        ext z
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨w, hw, hEq⟩
          have hSub : w = Set.inclusion (hS.mono (Nat.zero_le n)) z := Subtype.ext hEq
          rwa [← hSub]
        · intro hz
          exact ⟨Set.inclusion (hS.mono (Nat.zero_le n)) z, hz, rfl⟩
      rw [hEq]
      exact (hWo n a).preimage (continuous_inclusion _)
    | succ k ih =>
      by_cases hkn : k + 1 ≤ n
      · rw [hVstepLE n a hkn]
        have hEq : (Subtype.val : S (k + 1) → X) ⁻¹' ((Subtype.val : S n → X) '' W n a) =
            (Set.inclusion (hS.mono hkn)) ⁻¹' W n a := by
          ext z
          simp only [Set.mem_preimage, Set.mem_image]
          constructor
          · rintro ⟨w, hw, hEq⟩
            have hSub : w = Set.inclusion (hS.mono hkn) z := Subtype.ext hEq
            rwa [← hSub]
          · intro hz
            exact ⟨Set.inclusion (hS.mono hkn) z, hz, rfl⟩
        rw [hEq]
        exact (hWo n a).preimage (continuous_inclusion _)
      · have hnk : n ≤ k := by omega
        rw [hVstepSucc n a hnk]
        let f : R.nbhd k → S k := R.retract k
        have hOpenInNbhd : IsOpen (Subtype.val '' (f ⁻¹' Vstep n a k)) :=
          (R.isOpen_nbhd k).isOpenMap_subtype_val _ (ih.preimage (R.retract k).continuous)
        have hEq : (Set.ofPred fun z : S (k + 1) ↦
            ∃ hz : z ∈ Z k, R.retract k ⟨z, hZCl k (subset_closure hz)⟩ ∈ Vstep n a k ∧ z.1 ∈ U a) =
            Z k ∩ (Subtype.val '' (f ⁻¹' Vstep n a k)) ∩ (Subtype.val ⁻¹' U a) := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨hz, hr, hu⟩
            exact ⟨⟨hz, ⟨⟨z, hZCl k (subset_closure hz)⟩, hr, rfl⟩⟩, hu⟩
          · rintro ⟨⟨hz, ⟨⟨w, hw⟩, hr, hEqw⟩⟩, hu⟩
            subst hEqw
            exact ⟨hz, hr, hu⟩
        rw [hEq]
        exact ((hZo k).inter hOpenInNbhd).inter ((hUo a).preimage continuous_subtype_val)
  have hVstepSubU (n : ℕ) (a : α) : ∀ k : ℕ, ∀ z ∈ Vstep n a k, z.1 ∈ U a := by
    intro k z hz
    by_cases hkn : k ≤ n
    · rw [hVstepLE n a hkn] at hz
      obtain ⟨w, hw, hEq⟩ := hz
      rw [← hEq]
      exact hWSub n a hw
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hnk' : n ≤ k' := by omega
      rw [hVstepSucc n a hnk'] at hz
      exact hz.2.2
  -- Compatibility `Vstep n a (k + 1) ∩ S k = Vstep n a k` for ALL `k : ℕ`:
  have hVstepCompat (n : ℕ) (a : α) (k : ℕ) (z : S k) :
      (⟨z.1, hS.mono (Nat.le_succ k) z.2⟩ : S (k + 1)) ∈ Vstep n a (k + 1) ↔
      z ∈ Vstep n a k := by
    by_cases hkn : k + 1 ≤ n
    · rw [hVstepLE n a hkn, hVstepLE n a (Nat.le_of_succ_le hkn)]
      rfl
    · have hnk : n ≤ k := by omega
      rw [hVstepSucc n a hnk]
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, hr, _⟩
        rwa [R.retract_self k z] at hr
      · intro hz
        refine ⟨hSmZ k z, ?_, hVstepSubU n a k z hz⟩
        rwa [R.retract_self k z]
  have hVstepCompatLE (n : ℕ) (a : α) : ∀ {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (z : S k₁),
      (⟨z.1, hS.mono hk z.2⟩ : S k₂) ∈ Vstep n a k₂ ↔ z ∈ Vstep n a k₁ := by
    intro k₁ k₂ hk z
    induction hk with
    | refl => rfl
    | @step k hle ih => exact (hVstepCompat n a k ⟨z.1, hS.mono hle z.2⟩).trans ih
  -- Define `V n a : Set X := ⋃ k, Subtype.val '' Vstep n a k`:
  let V (n : ℕ) (a : α) : Set X := ⋃ k : ℕ, (Subtype.val : S k → X) '' Vstep n a k
  have hVPreimage (n : ℕ) (a : α) (k : ℕ) :
      (Subtype.val : S k → X) ⁻¹' V n a = Vstep n a k := by
    ext z
    simp only [V, Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨j, w, hw, hEq⟩
      rcases le_total k j with hkj | hjk
      · have hEq' : (⟨z.1, hS.mono hkj z.2⟩ : S j) = w := Subtype.ext hEq.symm
        rw [← hVstepCompatLE n a hkj z, hEq']
        exact hw
      · have hEq' : (⟨w.1, hS.mono hjk w.2⟩ : S k) = z := Subtype.ext hEq
        rw [← hEq', hVstepCompatLE n a hjk w]
        exact hw
    · intro hz
      exact ⟨k, z, hz, rfl⟩
  have hVOpen (n : ℕ) (a : α) : IsOpen (V n a) := by
    rw [hS.isOpen_iff]
    intro k
    rw [hVPreimage n a k]
    exact hVstepOpen n a k
  have hVSubU (n : ℕ) (a : α) : V n a ⊆ U a := by
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    obtain ⟨z, hz, rfl⟩ := hk
    exact hVstepSubU n a k z hz
  have hVCov : (⋃ n : ℕ, ⋃ a : α, V n a) = Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    have hx : x ∈ ⋃ n, S n := by rw [hS.iUnion_eq]; trivial
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
    have hW : (⟨x, hxn⟩ : S n) ∈ ⋃ a, W n a := by rw [hWCov n]; trivial
    obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp hW
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨n, ⟨x, hxn⟩, ?_, rfl⟩⟩⟩
    rwa [hVstepEqSelf n a]
  -- Helper: given an open `O₀ : Set (S m)`, propagate it along `R.retract` for ALL `k : ℕ`:
  let propStep (m : ℕ) (O₀ : Set (S m)) : ∀ k : ℕ, Set (S k) :=
    Nat.rec
      ((Subtype.val : S 0 → X) ⁻¹' ((Subtype.val : S m → X) '' O₀))
      (fun k prev ↦
        if k + 1 ≤ m then
          (Subtype.val : S (k + 1) → X) ⁻¹' ((Subtype.val : S m → X) '' O₀)
        else
          Set.ofPred fun z : S (k + 1) ↦
            ∃ hz : z ∈ R.nbhd k, R.retract k ⟨z, hz⟩ ∈ prev)
  have hPropStepLE (m : ℕ) (O₀ : Set (S m)) {k : ℕ} (hkm : k ≤ m) :
      propStep m O₀ k = (Subtype.val : S k → X) ⁻¹' ((Subtype.val : S m → X) '' O₀) := by
    cases k with
    | zero => rfl
    | succ k => dsimp only [propStep]; exact ite_eq_left_iff.mpr fun h ↦ (h hkm).elim
  have hPropStepEqSelf (m : ℕ) (O₀ : Set (S m)) : propStep m O₀ m = O₀ := by
    rw [hPropStepLE m O₀ le_rfl, Set.preimage_image_eq _ Subtype.val_injective]
  have hPropStepSucc (m : ℕ) (O₀ : Set (S m)) {k : ℕ} (hmk : m ≤ k) :
      propStep m O₀ (k + 1) = Set.ofPred fun z : S (k + 1) ↦
        ∃ hz : z ∈ R.nbhd k, R.retract k ⟨z, hz⟩ ∈ propStep m O₀ k := by
    have hNot : ¬ k + 1 ≤ m := by omega
    dsimp only [propStep]; exact ite_eq_right_iff.mpr fun h ↦ (hNot h).elim
  have hPropOpen (m : ℕ) (O₀ : Set (S m)) (hO₀ : IsOpen O₀) : ∀ k : ℕ, IsOpen (propStep m O₀ k) := by
    intro k
    induction k with
    | zero =>
      rw [hPropStepLE m O₀ (Nat.zero_le m)]
      have hEq : (Subtype.val : S 0 → X) ⁻¹' ((Subtype.val : S m → X) '' O₀) =
          (Set.inclusion (hS.mono (Nat.zero_le m))) ⁻¹' O₀ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨w, hw, hEq⟩
          have hSub : w = Set.inclusion (hS.mono (Nat.zero_le m)) z := Subtype.ext hEq
          rwa [← hSub]
        · intro hz
          exact ⟨Set.inclusion (hS.mono (Nat.zero_le m)) z, hz, rfl⟩
      rw [hEq]
      exact hO₀.preimage (continuous_inclusion _)
    | succ k ih =>
      by_cases hkm : k + 1 ≤ m
      · rw [hPropStepLE m O₀ hkm]
        have hEq : (Subtype.val : S (k + 1) → X) ⁻¹' ((Subtype.val : S m → X) '' O₀) =
            (Set.inclusion (hS.mono hkm)) ⁻¹' O₀ := by
          ext z
          simp only [Set.mem_preimage, Set.mem_image]
          constructor
          · rintro ⟨w, hw, hEq⟩
            have hSub : w = Set.inclusion (hS.mono hkm) z := Subtype.ext hEq
            rwa [← hSub]
          · intro hz
            exact ⟨Set.inclusion (hS.mono hkm) z, hz, rfl⟩
        rw [hEq]
        exact hO₀.preimage (continuous_inclusion _)
      · have hmk : m ≤ k := by omega
        rw [hPropStepSucc m O₀ hmk]
        have hEq : (Set.ofPred fun z : S (k + 1) ↦
            ∃ hz : z ∈ R.nbhd k, R.retract k ⟨z, hz⟩ ∈ propStep m O₀ k) =
            Subtype.val '' ((R.retract k) ⁻¹' propStep m O₀ k) := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨hz, hr⟩; exact ⟨⟨z, hz⟩, hr, rfl⟩
          · rintro ⟨⟨w, hw⟩, hr, hEqw⟩; subst hEqw; exact ⟨hw, hr⟩
        rw [hEq]
        exact (R.isOpen_nbhd k).isOpenMap_subtype_val _ (ih.preimage (R.retract k).continuous)
  have hPropCompat (m : ℕ) (O₀ : Set (S m)) (k : ℕ) (z : S k) :
      (⟨z.1, hS.mono (Nat.le_succ k) z.2⟩ : S (k + 1)) ∈ propStep m O₀ (k + 1) ↔
      z ∈ propStep m O₀ k := by
    by_cases hkm : k + 1 ≤ m
    · rw [hPropStepLE m O₀ hkm, hPropStepLE m O₀ (Nat.le_of_succ_le hkm)]
      rfl
    · have hmk : m ≤ k := by omega
      rw [hPropStepSucc m O₀ hmk]
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, hr⟩; rwa [R.retract_self k z] at hr
      · intro hz; refine ⟨R.subset_nbhd k z, ?_⟩; rwa [R.retract_self k z]
  have hPropCompatLE (m : ℕ) (O₀ : Set (S m)) : ∀ {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (z : S k₁),
      (⟨z.1, hS.mono hk z.2⟩ : S k₂) ∈ propStep m O₀ k₂ ↔ z ∈ propStep m O₀ k₁ := by
    intro k₁ k₂ hk z
    induction hk with
    | refl => rfl
    | @step k hle ih => exact (hPropCompat m O₀ k ⟨z.1, hS.mono hle z.2⟩).trans ih
  let propOpen (m : ℕ) (O₀ : Set (S m)) : Set X :=
    ⋃ k : ℕ, (Subtype.val : S k → X) '' propStep m O₀ k
  have hPropPre (m : ℕ) (O₀ : Set (S m)) (k : ℕ) :
      (Subtype.val : S k → X) ⁻¹' propOpen m O₀ = propStep m O₀ k := by
    ext z
    simp only [propOpen, Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨l, w, hw, hEq⟩
      rcases le_total k l with hkl | hlk
      · have hEq' : (⟨z.1, hS.mono hkl z.2⟩ : S l) = w := Subtype.ext hEq.symm
        rw [← hPropCompatLE m O₀ hkl z, hEq']
        exact hw
      · have hEq' : (⟨w.1, hS.mono hlk w.2⟩ : S k) = z := Subtype.ext hEq
        rw [← hEq', hPropCompatLE m O₀ hlk w]
        exact hw
    · intro hz
      exact ⟨k, z, hz, rfl⟩
  have hPropIsOpen (m : ℕ) (O₀ : Set (S m)) (hO₀ : IsOpen O₀) : IsOpen (propOpen m O₀) := by
    rw [hS.isOpen_iff]
    intro k
    rw [hPropPre m O₀ k]
    exact hPropOpen m O₀ hO₀ k
  -- Key stability: for `n ≤ m ≤ k`, if `propStep m O₀ k` meets `Vstep n a k`, then `O₀` meets
  -- `Vstep n a m` (completely cast-free!).
  have hPropMeet (n m : ℕ) (hnm : n ≤ m) (O₀ : Set (S m)) (a : α) :
      ∀ {k : ℕ}, m ≤ k →
        (∃ z : S k, z ∈ propStep m O₀ k ∧ z ∈ Vstep n a k) →
        (∃ z : S m, z ∈ O₀ ∧ z ∈ Vstep n a m) := by
    intro k hmk
    induction hmk with
    | refl =>
      rintro ⟨z, hO, hV⟩
      rw [hPropStepEqSelf m O₀] at hO
      exact ⟨z, hO, hV⟩
    | @step k hmk ih =>
      rintro ⟨z, hO, hV⟩
      rw [hPropStepSucc m O₀ hmk] at hO
      rw [hVstepSucc n a (hnm.trans hmk)] at hV
      rcases hO with ⟨hzR, hrO⟩
      rcases hV with ⟨hzZ, hrV, _⟩
      exact ih ⟨R.retract k ⟨z, hzR⟩, hrO, hrV⟩
  -- Prove `LocallyFinite (V n)` for every `n : ℕ`:
  have hVLF (n : ℕ) : LocallyFinite (V n) := by
    -- By induction on `m ≥ n`, every `x : S m` admits `m₀` (`n ≤ m₀ ≤ m`) and open `O₀ : Set (S m₀)`
    -- such that `x ∈ propStep m₀ O₀ m` and `propOpen m₀ O₀` meets only finitely many `V n a`:
    have hInd : ∀ {m : ℕ}, n ≤ m → ∀ x : S m,
        ∃ (m₀ : ℕ) (O₀ : Set (S m₀)),
          IsOpen O₀ ∧ n ≤ m₀ ∧ m₀ ≤ m ∧
          x ∈ propStep m₀ O₀ m ∧
          (Set.ofPred fun a : α ↦ (V n a ∩ propOpen m₀ O₀).Nonempty).Finite := by
      intro m hnm
      induction hnm with
      | refl =>
        intro x
        obtain ⟨O₀, hO₀Nhds, hFin⟩ := hWLF n x
        obtain ⟨U₀, hU₀Sub, hU₀o, hxU₀⟩ := mem_nhds_iff.mp hO₀Nhds
        refine ⟨n, U₀, hU₀o, le_rfl, le_rfl, ?_, hFin.subset ?_⟩
        · rw [hPropStepEqSelf n U₀]
          exact hxU₀
        · rintro a ⟨y, hyV, hyP⟩
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hyP
          obtain ⟨z, _, hzy⟩ := hk
          let l := max k n
          have hyl : y ∈ S l := hS.mono (le_max_left k n) (hzy ▸ z.2)
          have hlP : (⟨y, hyl⟩ : S l) ∈ propStep n U₀ l := by
            rw [← hPropPre n U₀ l]
            exact hyP
          have hlV : (⟨y, hyl⟩ : S l) ∈ Vstep n a l := by
            rw [← hVPreimage n a l]
            exact hyV
          obtain ⟨w, hwU, hwV⟩ := hPropMeet n n le_rfl U₀ a (le_max_right k n) ⟨⟨y, hyl⟩, hlP, hlV⟩
          rw [hVstepEqSelf n a] at hwV
          exact ⟨w, hwV, hU₀Sub hwU⟩
      | @step m hnm ih =>
        intro x
        by_cases hxCl : x ∈ closure (Z m)
        · let x' : S m := R.retract m ⟨x, hZCl m hxCl⟩
          obtain ⟨m₀, O₀, hO₀o, hnm₀, hm₀m, hx'Step, hFin⟩ := ih x'
          refine ⟨m₀, O₀, hO₀o, hnm₀, hm₀m.trans (Nat.le_succ m), ?_, hFin⟩
          rw [hPropStepSucc m₀ O₀ hm₀m]
          exact ⟨hZCl m hxCl, hx'Step⟩
        · -- `x ∉ closure (Z m)`: `O₀ := (closure (Z m))ᶜ` is disjoint from ALL `V n a`!
          let O₀ : Set (S (m + 1)) := (closure (Z m))ᶜ
          refine ⟨m + 1, O₀, isClosed_closure.isOpen_compl, Nat.le_succ_of_le hnm, le_rfl, ?_, ?_⟩
          · rw [hPropStepEqSelf (m + 1) O₀]
            exact hxCl
          · refine Set.finite_empty.subset ?_
            rintro a ⟨y, hyV, hyP⟩
            obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hyP
            obtain ⟨z, _, hzy⟩ := hk
            let l := max k (m + 1)
            have hyl : y ∈ S l := hS.mono (le_max_left k (m + 1)) (hzy ▸ z.2)
            have hlP : (⟨y, hyl⟩ : S l) ∈ propStep (m + 1) O₀ l := by
              rw [← hPropPre (m + 1) O₀ l]
              exact hyP
            have hlV : (⟨y, hyl⟩ : S l) ∈ Vstep n a l := by
              rw [← hVPreimage n a l]
              exact hyV
            obtain ⟨w, hwO, hwV⟩ := hPropMeet n (m + 1) (Nat.le_succ_of_le hnm) O₀ a
              (le_max_right k (m + 1)) ⟨⟨y, hyl⟩, hlP, hlV⟩
            rw [hVstepSucc n a hnm] at hwV
            exact hwO (subset_closure hwV.1)
    intro x
    have hx : x ∈ ⋃ m, S m := by rw [hS.iUnion_eq]; trivial
    obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hx
    let l := max m n
    have hxl : x ∈ S l := hS.mono (le_max_left m n) hxm
    obtain ⟨m₀, O₀, hO₀o, _, _, hxStep, hFin⟩ := hInd (le_max_right m n) ⟨x, hxl⟩
    have hxOpen : x ∈ propOpen m₀ O₀ := Set.mem_iUnion.mpr ⟨l, ⟨x, hxl⟩, hxStep, rfl⟩
    exact ⟨propOpen m₀ O₀, (hPropIsOpen m₀ O₀ hO₀o).mem_nhds hxOpen, hFin⟩
  exact ⟨fun _ ↦ α, V, hVOpen, hVLF, hVCov, fun n a ↦ ⟨a, hVSubU n a⟩⟩

/-- **HTT Remark 7.1.5.10 (paracompactness of sequential retract filtrations).** Let `X` be the
sequential direct limit of closed embeddings `S 0 ⊆ S 1 ⊆ ···` where each `S n` is paracompact,
normal, and `T1Space` (in particular paracompact Hausdorff), and each `S n` admits an open
neighborhood retraction `r n : Y n → S n` inside `S (n + 1)`. Then `X` is paracompact (and normal
and Hausdorff). -/
theorem paracompactSpace_of_sequential_retract_filtration
    {X : Type u} [TopologicalSpace X] {S : ℕ → Set X}
    (hS : IsSequentialDirectLimit S)
    (hClosed : ∀ n, IsClosed (S n))
    (hT1 : ∀ n, T1Space (S n))
    (hNorm : ∀ n, NormalSpace (S n))
    (hPara : ∀ n, ParacompactSpace (S n))
    (R : HasSequentialRetractions S hS.mono) :
    ParacompactSpace X := by
  have : NormalSpace X := normalSpace_of_isSequentialDirectLimit_closed hS hClosed hNorm
  have : T1Space X := t1Space_of_isSequentialDirectLimit hS hT1
  have : RegularSpace X := inferInstance
  exact paracompactSpace_of_sigmaLocallyFinite X
    (hasSigmaLocallyFiniteRefinements_of_sequential_retract_filtration hS hClosed hNorm hPara R)

/-- **HTT Remark 7.1.5.10 (paracompact Hausdorff form).** If each stage `S n` is paracompact
Hausdorff, then the sequential direct limit `X` with open neighborhood retractions is paracompact
Hausdorff. -/
theorem paracompactSpace_and_t2Space_of_sequential_retract_filtration
    {X : Type u} [TopologicalSpace X] {S : ℕ → Set X}
    (hS : IsSequentialDirectLimit S)
    (hClosed : ∀ n, IsClosed (S n))
    (hT2 : ∀ n, T2Space (S n))
    (hPara : ∀ n, ParacompactSpace (S n))
    (R : HasSequentialRetractions S hS.mono) :
    ParacompactSpace X ∧ T2Space X := by
  have hNorm (n : ℕ) : NormalSpace (S n) := by
    let : T2Space (S n) := hT2 n
    let : ParacompactSpace (S n) := hPara n
    infer_instance
  have hT1 (n : ℕ) : T1Space (S n) := by
    let : T2Space (S n) := hT2 n
    infer_instance
  exact ⟨paracompactSpace_of_sequential_retract_filtration hS hClosed hT1 hNorm hPara R,
    t2Space_of_isSequentialDirectLimit_closed hS hClosed hT1 hNorm⟩

end

end HigherToposTheory
