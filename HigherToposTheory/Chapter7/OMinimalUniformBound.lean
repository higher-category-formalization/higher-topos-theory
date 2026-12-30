module

public import HigherToposTheory.Chapter7.OMinimalMonotonicity
public import HigherToposTheory.Chapter7.OrderedFormulaLoci
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.Data.Finset.Order
public import Mathlib.Data.Set.Card

/-!
# Uniform Frontier Bounds for O-Minimal Theories (HTT Example 7.2.4.21 prerequisite)

Proves the uniform finiteness / frontier-size bound for 1-dimensional fibers of parametrically
definable families in any model of an o-minimal theory `T` (van den Dries, *Tame Topology and
O-minimal Structures*, Ch. 3 §2), via the First-Order Compactness Theorem:

1. `IsOMinimalTheory L T h`: every bundled model `M : FormulaLoci.Models.{u, v, w} T` satisfies
   `IsOMinimalStructure L M`.
2. `HasUniformFrontierBound L M`: for every `m : ℕ` and every parametrically definable set
   `A ⊆ M^m × M`, there is `N : ℕ` such that `(frontier { y | (x, y) ∈ A }).ncard ≤ N` for all
   `x : Fin m → M`.
3. `not_hasAltChain_of_presented` (pigeonhole): a `Presented` set with `r` pieces cannot contain
   an alternating chain of length `r + 1`.
4. `frontier_finite_and_ncard_le_of_not_hasAltChain`: a `Presented` set in an endpoint-free dense
   linear order with no alternating chain of length `N` in either polarity has finite frontier of
   cardinality at most `4 * N`.
5. `exists_uniform_altChain_bound`: by Mathlib's `Theory.isSatisfiable_iff_isFinitelySatisfiable`,
   every `L`-formula `φ : L.Formula (α ⊕ Unit)` (`[Finite α]`) admits a uniform alternating-chain
   bound across all models of an o-minimal theory `T`.
6. `hasUniformFrontierBound_of_isOMinimalTheory`: every model `M : FormulaLoci.Models.{u, v, w} T`
   of an o-minimal theory satisfies `HasUniformFrontierBound L M`.
-/

@[expose] public section

open Set Topology Filter FirstOrder Language Language.Theory
open HigherToposTheory.UnaryOMinimalTransfer HigherToposTheory.FormulaLoci
open scoped FirstOrder

namespace HigherToposTheory.OMinimal

universe u v w

/-! ### Alternating chains and frontier bounds for `Presented` sets -/

section AlternatingChains

variable {M : Type*} [LinearOrder M]

/-- An alternating chain of length `k` for `s : Set M`: strictly interleaved points
`y 0 < z 0 < y 1 < z 1 < ... < y (k - 1) < z (k - 1)` with `y i ∈ s` and `z i ∉ s`. -/
def HasAltChain (s : Set M) (k : ℕ) : Prop :=
  ∃ (y z : Fin k → M),
    (∀ i : Fin k, y i < z i) ∧
    (∀ i j : Fin k, i < j → z i < y j) ∧
    (∀ i : Fin k, y i ∈ s ∧ z i ∉ s)

theorem HasAltChain.mono {s : Set M} {k₁ k₂ : ℕ} (h : HasAltChain s k₂) (hk : k₁ ≤ k₂) :
    HasAltChain s k₁ := by
  obtain ⟨y, z, hyz, hzy, hmem⟩ := h
  refine ⟨fun i ↦ y (Fin.castLE hk i), fun i ↦ z (Fin.castLE hk i),
    fun i ↦ hyz _, fun i j hij ↦ hzy _ _ hij, fun i ↦ hmem _⟩

/-- Every `Piece.carrier` is order-convex. -/
private theorem piece_convex (p : Piece M) {a b c : M} (ha : a ∈ p.carrier) (hc : c ∈ p.carrier)
    (hab : a < b) (hbc : b < c) : b ∈ p.carrier := by
  cases p with
  | point x =>
    have h1 : a = x := ha
    have h2 : c = x := hc
    exact (ne_of_lt (hab.trans hbc) (h1.trans h2.symm)).elim
  | interval lo hi =>
    cases lo with
    | none =>
      cases hi with
      | none => trivial
      | some hi' => exact hbc.trans hc
    | some lo' =>
      cases hi with
      | none => exact ha.trans hab
      | some hi' => exact ⟨ha.1.trans hab, hbc.trans hc.2⟩

/-- **Pigeonhole bound:** a `Presented` set written as a union of `pieces` has no alternating
chain of length `pieces.card + 1`. -/
theorem not_hasAltChain_of_pieces {pieces : Finset (Piece M)} {s : Set M}
    (hs : s = ⋃ p ∈ pieces, p.carrier) :
    ¬ HasAltChain s (pieces.card + 1) := by
  rintro ⟨y, z, hyz, hzy, hmem⟩
  have hex : ∀ i : Fin (pieces.card + 1), ∃ p : pieces, y i ∈ p.1.carrier := by
    intro i
    have hi : y i ∈ ⋃ p ∈ pieces, p.carrier := hs ▸ (hmem i).1
    rcases mem_iUnion₂.mp hi with ⟨p, hp, hyp⟩
    exact ⟨⟨p, hp⟩, hyp⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hz : z i ∈ (f i).1.carrier :=
        piece_convex (f i).1 (hf i) (hij ▸ hf j) (hyz i) (hzy i j hlt)
      exact (hmem i).2 (hs ▸ mem_iUnion₂.mpr ⟨(f i).1, (f i).2, hz⟩)
    · have hz : z j ∈ (f j).1.carrier :=
        piece_convex (f j).1 (hf j) (hij.symm ▸ hf i) (hyz j) (hzy j i hgt)
      exact (hmem j).2 (hs ▸ mem_iUnion₂.mpr ⟨(f j).1, (f j).2, hz⟩)
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  omega

/-- Every `Piece.carrier` has finite frontier in the order topology. -/
private theorem piece_frontier_finite [TopologicalSpace M] [OrderTopology M] (p : Piece M) :
    (frontier p.carrier).Finite := by
  cases p with
  | point x =>
    have hsub : frontier ({x} : Set M) ⊆ {x} := by
      rw [frontier, isClosed_singleton.closure_eq]
      exact sdiff_subset
    exact (finite_singleton x).subset hsub
  | interval lo hi =>
    cases lo with
    | none =>
      cases hi with
      | none =>
        have h : (Piece.interval (none : Option M) none).carrier = univ := rfl
        rw [h, frontier_univ]
        exact finite_empty
      | some b =>
        have hsub : frontier (Iio b) ⊆ {b} := by
          intro x hx
          have hcl : x ≤ b := isClosed_Iic.closure_subset_iff.mpr Iio_subset_Iic_self hx.1
          have hnot : ¬ x < b := fun hlt ↦ hx.2 (by rw [isOpen_Iio.interior_eq]; exact hlt)
          exact le_antisymm hcl (not_lt.mp hnot)
        exact (finite_singleton b).subset hsub
    | some a =>
      cases hi with
      | none =>
        have hsub : frontier (Ioi a) ⊆ {a} := by
          intro x hx
          have hcl : a ≤ x := isClosed_Ici.closure_subset_iff.mpr Ioi_subset_Ici_self hx.1
          have hnot : ¬ a < x := fun hlt ↦ hx.2 (by rw [isOpen_Ioi.interior_eq]; exact hlt)
          exact le_antisymm (not_lt.mp hnot) hcl
        exact (finite_singleton a).subset hsub
      | some b =>
        have hsub : frontier (Ioo a b) ⊆ {a, b} := by
          intro x hx
          have hcl : x ∈ Icc a b := isClosed_Icc.closure_subset_iff.mpr Ioo_subset_Icc_self hx.1
          have hnot : ¬ (a < x ∧ x < b) := fun h ↦ hx.2 (by rw [isOpen_Ioo.interior_eq]; exact h)
          rcases eq_or_lt_of_le hcl.1 with rfl | hax
          · exact Or.inl rfl
          · rcases eq_or_lt_of_le hcl.2 with rfl | hxb
            · exact Or.inr rfl
            · exact (hnot ⟨hax, hxb⟩).elim
        exact ((finite_singleton a).union (finite_singleton b)).subset hsub

/-- The frontier of a `Presented` set is finite. -/
theorem presented_frontier_finite [TopologicalSpace M] [OrderTopology M]
    {s : Set M} (hs : Presented s) : (frontier s).Finite := by
  obtain ⟨pieces, rfl⟩ := hs
  have hsub : frontier (⋃ p ∈ pieces, p.carrier) ⊆ ⋃ p ∈ pieces, frontier p.carrier := by
    intro x hx
    have hcl_eq : closure (⋃ p ∈ pieces, p.carrier) = ⋃ p ∈ pieces, closure p.carrier := by
      simpa only [Finset.mem_coe] using
        Set.Finite.closure_biUnion pieces.finite_toSet (f := fun p : Piece M ↦ p.carrier)
    have hcl : x ∈ ⋃ p ∈ pieces, closure p.carrier := hcl_eq ▸ hx.1
    rcases mem_iUnion₂.mp hcl with ⟨p, hp, hxp⟩
    refine mem_iUnion₂.mpr ⟨p, hp, hxp, fun hxin ↦ hx.2 ?_⟩
    exact interior_mono (subset_biUnion_of_mem hp) hxin
  exact (pieces.finite_toSet.biUnion fun p _ ↦ piece_frontier_finite p).subset hsub

/-- Intersecting a `Presented` set with a closed interval `Icc a b` (`a < b`) stays `Presented`. -/
private theorem presented_inter_Icc {s : Set M} (hs : Presented s) {a b : M} (hab : a < b) :
    Presented (s ∩ Icc a b) := by
  obtain ⟨pieces, rfl⟩ := hs
  classical
  have hpiece : ∀ p : Piece M, Presented (p.carrier ∩ Icc a b) := by
    intro p
    cases p with
    | point c =>
      by_cases hc : c ∈ Icc a b
      · refine ⟨{Piece.point c}, ?_⟩
        ext z
        simp only [mem_inter_iff, Piece.carrier, mem_singleton_iff, Finset.mem_singleton,
          iUnion_iUnion_eq_left]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hc⟩⟩
      · refine ⟨∅, ?_⟩
        ext z
        simp only [mem_inter_iff, Piece.carrier, mem_singleton_iff, Finset.notMem_empty,
          iUnion_of_empty, iUnion_empty, mem_empty_iff_false, iff_false, not_and]
        rintro rfl; exact hc
    | interval lo hi =>
      have hpa : Presented ((Piece.interval lo hi).carrier ∩ {a}) := by
        by_cases h1 : a ∈ (Piece.interval lo hi).carrier
        · refine ⟨{Piece.point a}, ?_⟩
          ext z
          simp only [mem_inter_iff, Piece.carrier, mem_singleton_iff, Finset.mem_singleton,
            iUnion_iUnion_eq_left]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ h1, h⟩⟩
        · refine ⟨∅, ?_⟩
          ext z
          simp only [mem_inter_iff, mem_singleton_iff, Finset.notMem_empty, iUnion_of_empty,
            iUnion_empty, mem_empty_iff_false, iff_false, not_and]
          rintro hz rfl; exact h1 hz
      have hpb : Presented ((Piece.interval lo hi).carrier ∩ {b}) := by
        by_cases h1 : b ∈ (Piece.interval lo hi).carrier
        · refine ⟨{Piece.point b}, ?_⟩
          ext z
          simp only [mem_inter_iff, Piece.carrier, mem_singleton_iff, Finset.mem_singleton,
            iUnion_iUnion_eq_left]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ h1, h⟩⟩
        · refine ⟨∅, ?_⟩
          ext z
          simp only [mem_inter_iff, mem_singleton_iff, Finset.notMem_empty, iUnion_of_empty,
            iUnion_empty, mem_empty_iff_false, iff_false, not_and]
          rintro hz rfl; exact h1 hz
      have hpab : Presented ((Piece.interval lo hi).carrier ∩ Ioo a b) := by
        let lo' : Option M := match lo with | none => some a | some c => some (max c a)
        let hi' : Option M := match hi with | none => some b | some d => some (min d b)
        refine ⟨{Piece.interval lo' hi'}, ?_⟩
        ext z
        cases lo <;> cases hi <;> simp [lo', hi', Piece.carrier, mem_Ioo, lt_min_iff, max_lt_iff]
          <;> tauto
      obtain ⟨p₁, hp₁⟩ := hpa
      obtain ⟨p₂, hp₂⟩ := hpab
      obtain ⟨p₃, hp₃⟩ := hpb
      refine ⟨p₁ ∪ p₂ ∪ p₃, ?_⟩
      ext z
      simp only [Finset.mem_union, mem_iUnion, exists_prop]
      have hsplit : z ∈ (Piece.interval lo hi).carrier ∩ Icc a b ↔
          z ∈ (Piece.interval lo hi).carrier ∩ {a} ∨
          z ∈ (Piece.interval lo hi).carrier ∩ Ioo a b ∨
          z ∈ (Piece.interval lo hi).carrier ∩ {b} := by
        simp only [mem_inter_iff, mem_Icc, mem_singleton_iff, mem_Ioo]
        constructor
        · rintro ⟨hz, haz, hzb⟩
          rcases eq_or_lt_of_le haz with rfl | h1
          · exact Or.inl ⟨hz, rfl⟩
          · rcases eq_or_lt_of_le hzb with rfl | h2
            · exact Or.inr (Or.inr ⟨hz, rfl⟩)
            · exact Or.inr (Or.inl ⟨hz, h1, h2⟩)
        · rintro (⟨hz, rfl⟩ | ⟨hz, h1, h2⟩ | ⟨hz, rfl⟩)
          · exact ⟨hz, le_rfl, le_of_lt hab⟩
          · exact ⟨hz, le_of_lt h1, le_of_lt h2⟩
          · exact ⟨hz, le_of_lt hab, le_rfl⟩
      rw [hsplit, hp₁, hp₂, hp₃]
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro (⟨i, hi, hz⟩ | ⟨i, hi, hz⟩ | ⟨i, hi, hz⟩)
        · exact ⟨i, Or.inl (Or.inl hi), hz⟩
        · exact ⟨i, Or.inl (Or.inr hi), hz⟩
        · exact ⟨i, Or.inr hi, hz⟩
      · rintro ⟨i, (hi | hi) | hi, hz⟩
        · exact Or.inl ⟨i, hi, hz⟩
        · exact Or.inr (Or.inl ⟨i, hi, hz⟩)
        · exact Or.inr (Or.inr ⟨i, hi, hz⟩)
  choose f hf using hpiece
  refine ⟨pieces.biUnion f, ?_⟩
  ext z
  simp only [mem_inter_iff, mem_iUnion, exists_prop, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨p, hp, hzp⟩, hzab⟩
    have hz' : z ∈ ⋃ q ∈ f p, q.carrier := (hf p) ▸ ⟨hzp, hzab⟩
    rcases mem_iUnion₂.mp hz' with ⟨q, hq, hzq⟩
    exact ⟨q, ⟨p, hp, hq⟩, hzq⟩
  · rintro ⟨q, ⟨p, hp, hq⟩, hzq⟩
    have hz' : z ∈ p.carrier ∩ Icc a b := (hf p).symm ▸ mem_iUnion₂.mpr ⟨q, hq, hzq⟩
    exact ⟨⟨p, hp, hz'.1⟩, hz'.2⟩

/-- Definable connectedness on an open interval disjoint from `frontier s`: if `s` is `Presented`
and `(u, v)` is disjoint from `frontier s`, then `s` is constant (all in or all out) on `(u, v)`. -/
theorem presented_const_on_Ioo_of_disjoint_frontier
    [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [TopologicalSpace M] [OrderTopology M]
    {s : Set M} (hs : Presented s) {u v : M} (hdisj : Disjoint (Ioo u v) (frontier s))
    {x y : M} (hx : x ∈ Ioo u v) (hy : y ∈ Ioo u v) : x ∈ s ↔ y ∈ s := by
  suffices h : ∀ a b, a ∈ Ioo u v → b ∈ Ioo u v → a < b → (a ∈ s ↔ b ∈ s) by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact h x y hx hy hlt
    · exact Iff.rfl
    · exact (h y x hy hx hgt).symm
  intro a b ha hb hab
  have hPres_cap : Presented (s ∩ Icc a b) := presented_inter_Icc hs hab
  constructor
  · intro has
    by_contra hbs
    obtain ⟨c, hc⟩ := presented_exists_isLUB_of_bddAbove hPres_cap ⟨a, has, le_rfl, le_of_lt hab⟩
      ⟨b, fun z hz ↦ hz.2.2⟩
    have hac : a ≤ c := hc.1 ⟨has, le_rfl, le_of_lt hab⟩
    have hcb : c ≤ b := hc.2 fun z hz ↦ hz.2.2
    have hc_uv : c ∈ Ioo u v := ⟨lt_of_lt_of_le ha.1 hac, lt_of_le_of_lt hcb hb.2⟩
    have hc_cl : c ∈ closure s := by
      rw [mem_closure_iff_nhds]
      intro U hU
      obtain ⟨p, q, hpcq, hpqU⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
      by_cases hcs : c ∈ s
      · exact ⟨c, hpqU hpcq, hcs⟩
      · have hnotub : ¬ p ∈ upperBounds (s ∩ Icc a b) := fun h ↦ not_le_of_gt hpcq.1 (hc.2 h)
        simp only [upperBounds, Set.mem_ofPred_eq, not_forall, not_le] at hnotub
        obtain ⟨z, hz, hpz⟩ := hnotub
        exact ⟨z, hpqU ⟨hpz, lt_of_le_of_lt (hc.1 hz) hpcq.2⟩, hz.1⟩
    have hc_clc : c ∈ closure sᶜ := by
      rw [mem_closure_iff_nhds]
      intro U hU
      obtain ⟨p, q, hpcq, hpqU⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
      by_cases hcs : c ∈ s
      · have hcb' : c < b := lt_of_le_of_ne hcb fun h ↦ hbs (h ▸ hcs)
        obtain ⟨z, hcz, hzmin⟩ := exists_between (lt_min hcb' hpcq.2)
        have hzb : z < b := lt_of_lt_of_le hzmin (min_le_left _ _)
        have hzq : z < q := lt_of_lt_of_le hzmin (min_le_right _ _)
        refine ⟨z, hpqU ⟨hpcq.1.trans hcz, hzq⟩, fun hzs ↦ ?_⟩
        exact not_le_of_gt hcz (hc.1 ⟨hzs, hac.trans (le_of_lt hcz), le_of_lt hzb⟩)
      · exact ⟨c, hpqU hpcq, hcs⟩
    have hc_fr : c ∈ frontier s := by
      rw [frontier_eq_closure_inter_closure]; exact ⟨hc_cl, hc_clc⟩
    exact Set.disjoint_left.mp hdisj hc_uv hc_fr
  · intro hbs
    by_contra has
    obtain ⟨c, hc⟩ := presented_exists_isGLB_of_bddBelow hPres_cap ⟨b, hbs, le_of_lt hab, le_rfl⟩
      ⟨a, fun z hz ↦ hz.2.1⟩
    have hac : a ≤ c := hc.2 fun z hz ↦ hz.2.1
    have hcb : c ≤ b := hc.1 ⟨hbs, le_of_lt hab, le_rfl⟩
    have hc_uv : c ∈ Ioo u v := ⟨lt_of_lt_of_le ha.1 hac, lt_of_le_of_lt hcb hb.2⟩
    have hc_cl : c ∈ closure s := by
      rw [mem_closure_iff_nhds]
      intro U hU
      obtain ⟨p, q, hpcq, hpqU⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
      by_cases hcs : c ∈ s
      · exact ⟨c, hpqU hpcq, hcs⟩
      · have hnotlb : ¬ q ∈ lowerBounds (s ∩ Icc a b) := fun h ↦ not_le_of_gt hpcq.2 (hc.2 h)
        simp only [lowerBounds, Set.mem_ofPred_eq, not_forall, not_le] at hnotlb
        obtain ⟨z, hz, hzq⟩ := hnotlb
        exact ⟨z, hpqU ⟨lt_of_lt_of_le hpcq.1 (hc.1 hz), hzq⟩, hz.1⟩
    have hc_clc : c ∈ closure sᶜ := by
      rw [mem_closure_iff_nhds]
      intro U hU
      obtain ⟨p, q, hpcq, hpqU⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
      by_cases hcs : c ∈ s
      · have hac' : a < c := lt_of_le_of_ne hac fun h ↦ has (h ▸ hcs)
        obtain ⟨z, hzmax, hzc⟩ := exists_between (max_lt hac' hpcq.1)
        have haz : a < z := lt_of_le_of_lt (le_max_left _ _) hzmax
        have hpz : p < z := lt_of_le_of_lt (le_max_right _ _) hzmax
        refine ⟨z, hpqU ⟨hpz, hzc.trans hpcq.2⟩, fun hzs ↦ ?_⟩
        exact not_le_of_gt hzc (hc.1 ⟨hzs, le_of_lt haz, (le_of_lt hzc).trans hcb⟩)
      · exact ⟨c, hpqU hpcq, hcs⟩
    have hc_fr : c ∈ frontier s := by
      rw [frontier_eq_closure_inter_closure]; exact ⟨hc_cl, hc_clc⟩
    exact Set.disjoint_left.mp hdisj hc_uv hc_fr

/-- **Alternating-chain bound implies frontier-size bound:** if a `Presented` set `s` has no
alternating chain of length `N` in either polarity, then `(frontier s).ncard ≤ 4 * N`. -/
theorem frontier_ncard_le_of_not_hasAltChain
    [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [TopologicalSpace M] [OrderTopology M]
    {s : Set M} (hs : Presented s) {N : ℕ}
    (hPos : ¬ HasAltChain s N) (hNeg : ¬ HasAltChain sᶜ N) :
    (frontier s).ncard ≤ 4 * N := by
  classical
  have hfin : (frontier s).Finite := presented_frontier_finite hs
  let F : Finset M := hfin.toFinset
  have hcard_eq : (frontier s).ncard = F.card := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
  rw [hcard_eq]
  by_contra hgt
  push Not at hgt
  let r : ℕ := F.card
  let b : Fin r ↪o M := F.orderEmbOfFin rfl
  have hb_mem : ∀ j : Fin r, b j ∈ frontier s := fun j ↦
    hfin.mem_toFinset.mp (F.orderEmbOfFin_mem rfl j)
  -- Pick `m : Fin (r + 1) → M` strictly interleaving `b`: `m 0 < b 0 < m 1 < ... < b (r - 1) < m r`.
  have hr_pos : 0 < r := by omega
  have hm_ex : ∀ j : Fin (r + 1), ∃ x : M,
      (∀ (hj : j.1 < r), x < b ⟨j.1, hj⟩) ∧
      (∀ (hj : 0 < j.1), b ⟨j.1 - 1, by omega⟩ < x) := by
    intro j
    by_cases h0 : j.1 = 0
    · obtain ⟨x, hx⟩ := exists_lt (b ⟨0, hr_pos⟩)
      refine ⟨x, fun hj ↦ ?_, fun hj ↦ by omega⟩
      have hjeq : (⟨j.1, hj⟩ : Fin r) = ⟨0, hr_pos⟩ := Fin.ext h0
      exact hjeq ▸ hx
    · by_cases htop : j.1 < r
      · have hlt : b ⟨j.1 - 1, by omega⟩ < b ⟨j.1, htop⟩ :=
          b.strictMono (Fin.mk_lt_mk.mpr (by omega))
        obtain ⟨x, hx1, hx2⟩ := exists_between hlt
        exact ⟨x, fun _ ↦ hx2, fun _ ↦ hx1⟩
      · obtain ⟨x, hx⟩ := exists_gt (b ⟨j.1 - 1, by omega⟩)
        exact ⟨x, fun hj ↦ (htop hj).elim, fun _ ↦ hx⟩
  choose m hm_lt hm_gt using hm_ex
  -- For each `j : Fin r`, the triple `(m j, b j, m (j + 1))` cannot all lie in `s` nor all outside `s`.
  have hflip : ∀ j : Fin r,
      (∃ u v : M, m ⟨j.1, by omega⟩ ≤ u ∧ u < v ∧ v ≤ m ⟨j.1 + 1, by omega⟩ ∧ u ∈ s ∧ v ∉ s) ∨
      (∃ u v : M, m ⟨j.1, by omega⟩ ≤ u ∧ u < v ∧ v ≤ m ⟨j.1 + 1, by omega⟩ ∧ u ∉ s ∧ v ∈ s) := by
    intro j
    have hmj_lt : m ⟨j.1, by omega⟩ < b j := hm_lt ⟨j.1, by omega⟩ j.2
    have hbj_lt : b j < m ⟨j.1 + 1, by omega⟩ := by
      have := hm_gt ⟨j.1 + 1, by omega⟩ (Nat.succ_pos _)
      simpa using this
    -- Neither `(m j, b j)` nor `(b j, m (j + 1))` meets `frontier s`.
    have hdisjL : Disjoint (Ioo (m ⟨j.1, by omega⟩) (b j)) (frontier s) := by
      refine Set.disjoint_left.mpr fun z hz hzf ↦ ?_
      have hzR : z ∈ Set.range b := by
        rw [Finset.range_orderEmbOfFin]
        exact hfin.mem_toFinset.mpr hzf
      obtain ⟨k, hk⟩ := hzR
      have hkj : k < j := b.strictMono.lt_iff_lt.mp (hk.symm ▸ hz.2)
      have hle : k.1 ≤ j.1 - 1 := by omega
      have hbk : b k ≤ b ⟨j.1 - 1, by omega⟩ := b.monotone hle
      have hgt_m : b ⟨j.1 - 1, by omega⟩ < m ⟨j.1, by omega⟩ := by
        by_cases hj0 : 0 < j.1
        · exact hm_gt ⟨j.1, by omega⟩ hj0
        · omega
      exact not_lt_of_ge hbk (hgt_m.trans (hk ▸ hz.1))
    have hdisjR : Disjoint (Ioo (b j) (m ⟨j.1 + 1, by omega⟩)) (frontier s) := by
      refine Set.disjoint_left.mpr fun z hz hzf ↦ ?_
      have hzR : z ∈ Set.range b := by
        rw [Finset.range_orderEmbOfFin]
        exact hfin.mem_toFinset.mpr hzf
      obtain ⟨k, hk⟩ := hzR
      have hjk : j < k := b.strictMono.lt_iff_lt.mp (hk.symm ▸ hz.1)
      have hle : j.1 + 1 ≤ k.1 := hjk
      have hj1_lt : j.1 + 1 < r := lt_of_le_of_lt hle k.2
      have hlt_m : m ⟨j.1 + 1, by omega⟩ < b ⟨j.1 + 1, hj1_lt⟩ := hm_lt ⟨j.1 + 1, by omega⟩ hj1_lt
      have hbk : b ⟨j.1 + 1, hj1_lt⟩ ≤ b k := b.monotone hle
      exact not_lt_of_ge hbk ((hk ▸ hz.2).trans hlt_m)
    -- Pick a point in `(m j, b j)` and a point in `(b j, m (j + 1))`.
    obtain ⟨wL, hwL1, hwL2⟩ := exists_between hmj_lt
    obtain ⟨wR, hwR1, hwR2⟩ := exists_between hbj_lt
    by_cases h1 : wL ∈ s <;> by_cases h2 : b j ∈ s <;> by_cases h3 : wR ∈ s
    · exfalso
      -- All three in `s` implies `(m j, m (j + 1)) ⊆ s`, contradicting `b j ∈ frontier s`.
      have hsub : Ioo (m ⟨j.1, by omega⟩) (m ⟨j.1 + 1, by omega⟩) ⊆ s := by
        intro z hz
        rcases lt_trichotomy z (b j) with hlt | rfl | hgt
        · exact (presented_const_on_Ioo_of_disjoint_frontier hs hdisjL ⟨hz.1, hlt⟩ ⟨hwL1, hwL2⟩).mpr h1
        · exact h2
        · exact (presented_const_on_Ioo_of_disjoint_frontier hs hdisjR ⟨hgt, hz.2⟩ ⟨hwR1, hwR2⟩).mpr h3
      exact (hb_mem j).2 (mem_interior.mpr ⟨Ioo (m ⟨j.1, by omega⟩) (m ⟨j.1 + 1, by omega⟩),
        hsub, isOpen_Ioo, hmj_lt, hbj_lt⟩)
    · exact Or.inl ⟨b j, wR, le_of_lt hmj_lt, hwR1, le_of_lt hwR2, h2, h3⟩
    · exact Or.inl ⟨wL, b j, le_of_lt hwL1, hwL2, le_of_lt hbj_lt, h1, h2⟩
    · exact Or.inl ⟨wL, b j, le_of_lt hwL1, hwL2, le_of_lt hbj_lt, h1, h2⟩
    · exact Or.inr ⟨wL, b j, le_of_lt hwL1, hwL2, le_of_lt hbj_lt, h1, h2⟩
    · exact Or.inr ⟨wL, b j, le_of_lt hwL1, hwL2, le_of_lt hbj_lt, h1, h2⟩
    · exact Or.inr ⟨b j, wR, le_of_lt hmj_lt, hwR1, le_of_lt hwR2, h2, h3⟩
    · exfalso
      -- None of the three in `s` implies `(m j, m (j + 1)) ⊆ sᶜ`, contradicting `b j ∈ closure s`.
      have hsub : Ioo (m ⟨j.1, by omega⟩) (m ⟨j.1 + 1, by omega⟩) ⊆ sᶜ := by
        intro z hz hzs
        rcases lt_trichotomy z (b j) with hlt | rfl | hgt
        · exact h1 ((presented_const_on_Ioo_of_disjoint_frontier hs hdisjL ⟨hz.1, hlt⟩ ⟨hwL1, hwL2⟩).mp hzs)
        · exact h2 hzs
        · exact h3 ((presented_const_on_Ioo_of_disjoint_frontier hs hdisjR ⟨hgt, hz.2⟩ ⟨hwR1, hwR2⟩).mp hzs)
      have hdisj_nbhd : Disjoint (Ioo (m ⟨j.1, by omega⟩) (m ⟨j.1 + 1, by omega⟩)) s :=
        Set.disjoint_left.mpr fun z hz hzs ↦ hsub hz hzs
      exact Set.disjoint_left.mp
        (hdisj_nbhd.closure_right isOpen_Ioo) ⟨hmj_lt, hbj_lt⟩ (hb_mem j).1
  -- Consider the `2 * N` strictly separated even blocks `k ↦ 2 * k` (`k : Fin (2 * N)`).
  let posSet : Finset (Fin (2 * N)) :=
    Finset.univ.filter fun k ↦
      ∃ u v : M, m ⟨2 * k.1, by omega⟩ ≤ u ∧ u < v ∧ v ≤ m ⟨2 * k.1 + 1, by omega⟩ ∧ u ∈ s ∧ v ∉ s
  let negSet : Finset (Fin (2 * N)) :=
    Finset.univ.filter fun k ↦
      ∃ u v : M, m ⟨2 * k.1, by omega⟩ ≤ u ∧ u < v ∧ v ≤ m ⟨2 * k.1 + 1, by omega⟩ ∧ u ∉ s ∧ v ∈ s
  have hcov : posSet ∪ negSet = Finset.univ := by
    ext k
    simp only [posSet, negSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact hflip ⟨2 * k.1, by omega⟩
  have hsum : 2 * N ≤ posSet.card + negSet.card := by
    calc 2 * N = (Finset.univ : Finset (Fin (2 * N))).card := by simp
      _ = (posSet ∪ negSet).card := by rw [hcov]
      _ ≤ posSet.card + negSet.card := Finset.card_union_le _ _
  have hr_gt : 4 * N < r := hgt
  -- Helper: strict monotonicity of `m` along `2 * k₁ + 1 < 2 * k₂`.
  have hm_sep : ∀ k₁ k₂ : Fin (2 * N), k₁ < k₂ →
      m ⟨2 * k₁.1 + 1, by omega⟩ < m ⟨2 * k₂.1, by omega⟩ := by
    intro k₁ k₂ hk
    have h1lt : 2 * k₁.1 + 1 < r := by omega
    have h2lt : 2 * k₂.1 - 1 < r := by omega
    have h2pos : 0 < 2 * k₂.1 := by omega
    have h1 : m ⟨2 * k₁.1 + 1, by omega⟩ < b ⟨2 * k₁.1 + 1, h1lt⟩ :=
      hm_lt ⟨2 * k₁.1 + 1, by omega⟩ h1lt
    have h2 : b ⟨2 * k₁.1 + 1, h1lt⟩ ≤ b ⟨2 * k₂.1 - 1, h2lt⟩ :=
      b.monotone (Fin.mk_le_mk.mpr (by omega))
    have h3 : b ⟨2 * k₂.1 - 1, h2lt⟩ < m ⟨2 * k₂.1, by omega⟩ :=
      hm_gt ⟨2 * k₂.1, by omega⟩ h2pos
    exact (lt_of_lt_of_le h1 h2).trans h3
  by_cases hP : N ≤ posSet.card
  · apply hPos
    let e : Fin posSet.card ↪o Fin (2 * N) := posSet.orderEmbOfFin rfl
    have he : ∀ i : Fin N, ∃ u v : M,
        m ⟨2 * (e (Fin.castLE hP i)).1, by omega⟩ ≤ u ∧ u < v ∧
        v ≤ m ⟨2 * (e (Fin.castLE hP i)).1 + 1, by omega⟩ ∧ u ∈ s ∧ v ∉ s := by
      intro i
      exact (Finset.mem_filter.mp (posSet.orderEmbOfFin_mem rfl (Fin.castLE hP i))).2
    choose y z hy hlt hz hys hzs using he
    refine ⟨y, z, hlt, fun i j hij ↦ ?_, fun i ↦ ⟨hys i, hzs i⟩⟩
    exact lt_of_le_of_lt (hz i)
      (lt_of_lt_of_le (hm_sep _ _ (e.strictMono hij)) (hy j))
  · have hQ : N ≤ negSet.card := by omega
    apply hNeg
    let e : Fin negSet.card ↪o Fin (2 * N) := negSet.orderEmbOfFin rfl
    have he : ∀ i : Fin N, ∃ u v : M,
        m ⟨2 * (e (Fin.castLE hQ i)).1, by omega⟩ ≤ u ∧ u < v ∧
        v ≤ m ⟨2 * (e (Fin.castLE hQ i)).1 + 1, by omega⟩ ∧ u ∉ s ∧ v ∈ s := by
      intro i
      exact (Finset.mem_filter.mp (negSet.orderEmbOfFin_mem rfl (Fin.castLE hQ i))).2
    choose y z hy hlt hz hys hzs using he
    refine ⟨y, z, hlt, fun i j hij ↦ ?_, fun i ↦ ⟨hys i, not_not.mpr (hzs i)⟩⟩
    exact lt_of_le_of_lt (hz i)
      (lt_of_lt_of_le (hm_sep _ _ (e.strictMono hij)) (hy j))

end AlternatingChains

/-! ### O-minimal theories and Uniform Frontier Bound via First-Order Compactness -/

section UniformBound

/-- A first-order theory `T` in an ordered language `L` is **o-minimal** (at universe `w`) if
every bundled model `M : FormulaLoci.Models.{u, v, w} T` satisfies `L.dlo` (witnessed by `h`)
and is an o-minimal structure. -/
def IsOMinimalTheory (L : Language.{u, v}) [L.IsOrdered] (T : L.Theory)
    (h : ∀ M : FormulaLoci.Models.{u, v, w} T, (M : Type _) ⊨ L.dlo) : Prop :=
  ∀ M : FormulaLoci.Models.{u, v, w} T,
    letI := FormulaLoci.modelOrderFromDLO T h M
    IsOMinimalStructure L M

/-- A structure `M` has the **uniform frontier bound** if for every `m : ℕ` and every
parametrically definable family `A ⊆ M^m × M`, the frontier size of the 1D fibers `{ y | (x, y) ∈ A }`
is uniformly bounded as `x` ranges over `M^m`. -/
def HasUniformFrontierBound (L : Language.{u, v}) [L.IsOrdered] (M : Type w)
    [L.Structure M] [LinearOrder M] [TopologicalSpace M] : Prop :=
  ∀ (m : ℕ) (A : Set ((Fin m → M) × M)),
    (Set.univ : Set M).Definable L { v : (Fin m ⊕ Unit) → M | (v ∘ Sum.inl, v (Sum.inr ())) ∈ A } →
    ∃ N : ℕ, ∀ x : Fin m → M, (frontier { y : M | (x, y) ∈ A }).ncard ≤ N

/-- Extract finitely many parameters from a parametrically definable family `A ⊆ M^m × M`:
there exist `p : ℕ`, a parameter tuple `params : Fin p → M`, and a parameter-free `L`-formula
`φ : L.Formula ((Fin p ⊕ Fin m) ⊕ Unit)` defining `A`. -/
theorem definable_exists_paramFree_formula {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {m : ℕ} {A : Set ((Fin m → M) × M)}
    (hA : (Set.univ : Set M).Definable L
      { v : (Fin m ⊕ Unit) → M | (v ∘ Sum.inl, v (Sum.inr ())) ∈ A }) :
    ∃ (p : ℕ) (params : Fin p → M) (φ : L.Formula ((Fin p ⊕ Fin m) ⊕ Unit)),
      ∀ (x : Fin m → M) (y : M),
        (x, y) ∈ A ↔ φ.Realize (Sum.elim (Sum.elim params x) (fun _ ↦ y)) := by
  classical
  rw [Set.definable_iff_exists_formula_sum] at hA
  obtain ⟨ψ, hψ⟩ := hA
  let S : Finset (Set.univ : Set M) :=
    ψ.freeVarFinset.biUnion fun z ↦ match z with
      | Sum.inl c => {c}
      | Sum.inr _ => ∅
  let e : S ≃ Fin S.card := (Fintype.equivFin S).trans (Equiv.cast (congrArg Fin (Fintype.card_coe S)))
  let params : Fin S.card → M := fun i ↦ (e.symm i).1.1
  let f : ψ.freeVarFinset → (Fin S.card ⊕ Fin m) ⊕ Unit := fun ⟨z, hz⟩ ↦
    match z, hz with
    | Sum.inl c, hz =>
      have hc : c ∈ S := Finset.mem_biUnion.mpr ⟨Sum.inl c, hz, Finset.mem_singleton_self c⟩
      Sum.inl (Sum.inl (e ⟨c, hc⟩))
    | Sum.inr (Sum.inl i), _ => Sum.inl (Sum.inr i)
    | Sum.inr (Sum.inr u), _ => Sum.inr u
  refine ⟨S.card, params, ψ.restrictFreeVar f, fun x y ↦ ?_⟩
  have hmem := Set.ext_iff.mp hψ (Sum.elim x (fun _ ↦ y))
  simp only [Set.mem_ofPred_eq, Function.comp_def, Sum.elim_inl, Sum.elim_inr] at hmem
  rw [hmem]
  symm
  refine BoundedFormula.realize_restrictFreeVar
    (Sum.elim (fun c : (Set.univ : Set M) ↦ (c : M)) (Sum.elim x (fun _ ↦ y))) ?_
  rintro ⟨z, hz⟩
  cases z with
  | inl c =>
    simp only [f, params, Sum.elim_inl, Equiv.symm_apply_apply]
  | inr b =>
    cases b <;> simp [f]

/-- Transport an `L`-structure along `Equiv.ulift : ULift.{w} N ≃ N` to lift a model into a higher
universe. -/
@[instance_reducible]
private def uliftStructure {L : Language.{u, v}} (N : Type (max u v)) [L.Structure N] :
    L.Structure (ULift.{w} N) where
  funMap f xs := ULift.up (Language.Structure.funMap f (ULift.down ∘ xs))
  RelMap R xs := Language.Structure.RelMap R (ULift.down ∘ xs)

private def uliftEquiv {L : Language.{u, v}} (N : Type (max u v)) [L.Structure N] :
    @Language.Equiv L (ULift.{w} N) N (uliftStructure.{u, v, w} N) _ :=
  letI : L.Structure (ULift.{w} N) := uliftStructure.{u, v, w} N
  { Equiv.ulift with
    map_fun' := fun _ _ ↦ rfl
    map_rel' := fun _ _ ↦ Iff.rfl }

/-- Given an `L`-formula `φ : L.Formula (α ⊕ Unit)` (`[Fintype α]`), construct the `L[[α]]`-sentence
asserting that `{ y | φ(c̄, y) }` contains an alternating chain of length `k`. -/
noncomputable def altSentence {L : Language.{u, v}} [L.IsOrdered] {α : Type} [Fintype α]
    (φ : L.Formula (α ⊕ Unit)) (k : ℕ) : L[[α]].Sentence :=
  let φc : L[[α]].Formula Unit :=
    ((L.lhomWithConstants α).onFormula φ).subst fun z ↦ match z with
      | Sum.inl a => (L.con a).term
      | Sum.inr u => Term.var u
  let ltC : (Fin k ⊕ Fin k) → (Fin k ⊕ Fin k) → L[[α]].Formula (Fin k ⊕ Fin k) := fun i j ↦
    (L.lhomWithConstants α).onFormula (atomLt (L := L) i j)
  let body : L[[α]].Formula (Fin k ⊕ Fin k) :=
    (Formula.iInf fun i : Fin k ↦ ltC (Sum.inl i) (Sum.inr i)) ⊓
    (Formula.iInf fun ij : { p : Fin k × Fin k // p.1 < p.2 } ↦
      ltC (Sum.inr ij.1.1) (Sum.inl ij.1.2)) ⊓
    (Formula.iInf fun i : Fin k ↦
      φc.relabel (fun _ ↦ Sum.inl i) ⊓ ∼(φc.relabel (fun _ ↦ Sum.inr i)))
  (body.relabel Sum.inr).iExs (Fin k ⊕ Fin k)

theorem realize_altSentence_general {L : Language.{u, v}} [L.IsOrdered] {α : Type} [Fintype α]
    {N : Type*} [L.Structure N] [L[[α]].Structure N] [(L.lhomWithConstants α).IsExpansionOn N]
    [LinearOrder N] [L.OrderedStructure N]
    (φ : L.Formula (α ⊕ Unit)) (k : ℕ) :
    let a : α → N := fun c ↦ ((L.con c).term : L[[α]].Term Empty).realize Empty.elim
    N ⊨ altSentence φ k ↔ HasAltChain { y : N | φ.Realize (Sum.elim a (fun _ ↦ y)) } k := by
  intro a
  have hlt : ∀ (i j : Fin k ⊕ Fin k) (v : (Fin k ⊕ Fin k) → N),
      ((L.lhomWithConstants α).onFormula (atomLt (L := L) i j)).Realize v ↔ v i < v j := by
    intro i j v
    rw [LHom.realize_onFormula, realize_atomLt]
  have hφc : ∀ (y : N),
      Formula.Realize
        (((L.lhomWithConstants α).onFormula φ).subst fun z ↦ match z with
          | Sum.inl c => (L.con c).term
          | Sum.inr u => Term.var u) (fun _ : Unit ↦ y) ↔
      φ.Realize (Sum.elim a (fun _ ↦ y)) := by
    intro y
    rw [Formula.Realize, BoundedFormula.realize_subst]
    have heq : (fun z ↦ Term.realize (fun _ : Unit ↦ y)
        (match z with | Sum.inl c => (L.con c).term | Sum.inr u => Term.var u)) =
        Sum.elim a (fun _ ↦ y) := by
      funext z
      cases z with
      | inl c =>
        change Language.Structure.funMap (L := L[[α]]) (L.con c) _ =
          Language.Structure.funMap (L := L[[α]]) (L.con c) _
        congr 1; exact Subsingleton.elim _ _
      | inr u => rfl
    rw [heq]
    exact (L.lhomWithConstants α).realize_onFormula φ
  simp only [Sentence.Realize, altSentence, Formula.realize_iExs, Formula.realize_relabel,
    Formula.realize_inf, Formula.realize_iInf, Formula.realize_not, hlt, HasAltChain]
  constructor
  · rintro ⟨yz, ⟨hyz, hzy⟩, hmem⟩
    refine ⟨yz ∘ Sum.inl, yz ∘ Sum.inr, hyz, fun i j hij ↦ hzy ⟨(i, j), hij⟩, fun i ↦ ?_⟩
    have hi := hmem i
    simp only [Function.comp_def, Sum.elim_inr] at hi ⊢
    exact ⟨(hφc _).mp hi.1, fun h ↦ hi.2 ((hφc _).mpr h)⟩
  · rintro ⟨y, z, hyz, hzy, hmem⟩
    refine ⟨Sum.elim y z, ⟨hyz, fun ⟨⟨i, j⟩, hij⟩ ↦ hzy i j hij⟩, fun i ↦ ?_⟩
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
    exact ⟨(hφc _).mpr (hmem i).1, fun h ↦ (hmem i).2 ((hφc _).mp h)⟩

theorem realize_altSentence {L : Language.{u, v}} [L.IsOrdered] {α : Type} [Fintype α]
    {N : Type*} [L.Structure N] [LinearOrder N] [L.OrderedStructure N]
    (a : α → N) (φ : L.Formula (α ⊕ Unit)) (k : ℕ) :
    let : (constantsOn α).Structure N := constantsOn.structure a
    N ⊨ altSentence φ k ↔ HasAltChain { y : N | φ.Realize (Sum.elim a (fun _ ↦ y)) } k := by
  let : (constantsOn α).Structure N := constantsOn.structure a
  exact realize_altSentence_general φ k

/-- **Compactness Uniform Alternating-Chain Bound:** for any o-minimal theory `T` and any `L`-formula
`φ : L.Formula (α ⊕ Unit)` (`[Fintype α]`), there is `N : ℕ` bounding the length of alternating
chains of `{ y | φ(a, y) }` uniformly across all models of `T` and all tuples `a : α → M`. -/
theorem exists_uniform_altChain_bound {L : Language.{u, v}} [L.IsOrdered] {T : L.Theory}
    {h : ∀ M : FormulaLoci.Models.{u, v, w} T, (M : Type _) ⊨ L.dlo}
    (hT : IsOMinimalTheory L T h) {α : Type} [Fintype α] (φ : L.Formula (α ⊕ Unit)) :
    ∃ N : ℕ, ∀ (M : FormulaLoci.Models.{u, v, w} T) (a : α → M),
      let := FormulaLoci.modelOrderFromDLO T h M
      ¬ HasAltChain { y : M | φ.Realize (Sum.elim a (fun _ ↦ y)) } N := by
  by_contra hNo
  simp only [not_exists, not_forall, not_not] at hNo
  let T' : L[[α]].Theory := (L.lhomWithConstants α).onTheory T ∪ Set.range (altSentence φ)
  have hFinSat : T'.IsFinitelySatisfiable := by
    intro T0 hT0
    classical
    let ks : Finset ℕ := T0.biUnion fun s ↦
      if hmem : ∃ k : ℕ, altSentence φ k = s then {hmem.choose} else ∅
    let K : ℕ := ks.sup id
    obtain ⟨M, a, hAlt⟩ := hNo K
    let : LinearOrder M := FormulaLoci.modelOrderFromDLO T h M
    let : (M : Type _) ⊨ L.dlo := h M
    let : L.OrderedStructure M := by
      change @L.OrderedStructure M _ (L.leOfStructure M) _
      infer_instance
    let : (constantsOn α).Structure M := constantsOn.structure a
    have hM_T' : (M : Type _) ⊨ (T0 : L[[α]].Theory) := by
      refine ⟨fun s hs ↦ ?_⟩
      rcases hT0 hs with hInT | ⟨k, rfl⟩
      · rcases hInT with ⟨σ, hσ, rfl⟩
        rw [LHom.realize_onSentence]
        exact Theory.realize_sentence_of_mem T hσ
      · have hex : ∃ n : ℕ, altSentence φ n = altSentence φ k := ⟨k, rfl⟩
        have hle : hex.choose ≤ K := by
          refine Finset.le_sup (f := id) ?_
          refine Finset.mem_biUnion.mpr ⟨altSentence φ k, hs, ?_⟩
          simp only [hex, ↓reduceDIte, Finset.mem_singleton]
          rfl
        rw [← hex.choose_spec]
        exact (realize_altSentence a φ hex.choose).mpr (hAlt.mono hle)
    exact Theory.Model.isSatisfiable (T := (T0 : L[[α]].Theory)) M
  have hSat : T'.IsSatisfiable := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hFinSat
  obtain ⟨N₀⟩ := hSat
  let N : Type (max u v) := N₀
  let : L.Structure N := (L.lhomWithConstants α).reduct N₀
  let : (L.lhomWithConstants α).IsExpansionOn N₀ := LHom.isExpansionOn_reduct _ _
  have hN_T : N ⊨ T := by
    refine ⟨fun σ hσ ↦ ?_⟩
    have h1 : N₀ ⊨ (L.lhomWithConstants α).onSentence σ :=
      Theory.realize_sentence_of_mem T' (Or.inl ⟨σ, hσ, rfl⟩)
    rwa [LHom.realize_onSentence] at h1
  let : L.Structure (ULift.{w} N) := uliftStructure.{u, v, w} N
  have hUL_T : ULift.{w} N ⊨ T := by
    refine ⟨fun σ hσ ↦ ?_⟩
    exact ((uliftEquiv.{u, v, w} N).toElementaryEmbedding.map_sentence σ).mpr
      (Theory.realize_sentence_of_mem T hσ)
  let : Nonempty (ULift.{w} N) := ⟨ULift.up (Classical.arbitrary N₀)⟩
  let M' : FormulaLoci.Models.{u, v, w} T := Theory.ModelType.of T (ULift.{w} N)
  have hM'_om : let := FormulaLoci.modelOrderFromDLO T h M'; IsOMinimalStructure L M' := hT M'
  let : (M' : Type _) ⊨ L.dlo := h M'
  let : LinearOrder M' := FormulaLoci.modelOrderFromDLO T h M'
  let : L.OrderedStructure M' := by
    change @L.OrderedStructure M' _ (L.leOfStructure M') _
    infer_instance
  let aN : α → N := fun c ↦ ((L.con c).term : L[[α]].Term Empty).realize (M := N₀) Empty.elim
  let a' : α → M' := fun c ↦ ULift.up (aN c)
  let S : Set M' := { y : M' | φ.Realize (Sum.elim a' (fun _ ↦ y)) }
  have hS_def : (Set.univ : Set M').Definable₁ L S := by
    show (Set.univ : Set M').Definable L { v : Fin 1 → M' | v 0 ∈ S }
    rw [Set.definable_iff_exists_formula_sum]
    refine ⟨φ.relabel (Sum.map (fun c ↦ (⟨a' c, trivial⟩ : (Set.univ : Set M')))
      (fun _ ↦ (0 : Fin 1))), ?_⟩
    ext v
    simp only [S, Set.mem_ofPred_eq, Formula.realize_relabel]
    have hEq : Sum.elim (fun c : (Set.univ : Set M') ↦ (c : M')) v ∘
        Sum.map (fun c ↦ (⟨a' c, trivial⟩ : (Set.univ : Set M'))) (fun _ : Unit ↦ (0 : Fin 1)) =
        Sum.elim a' (fun _ ↦ v 0) := by
      funext z; cases z <;> rfl
    rw [hEq]
  obtain ⟨pieces, hpieces⟩ := hM'_om S hS_def
  have hN0_alt : N₀ ⊨ altSentence φ (pieces.card + 1) :=
    Theory.realize_sentence_of_mem T' (Or.inr ⟨pieces.card + 1, rfl⟩)
  classical
  let : LinearOrder N := @LinearOrder.lift' N M' _ (ULift.up : N → M') ULift.up_injective
  have hN_ord : L.OrderedStructure N := by
    constructor
    intro x
    change Language.Structure.RelMap leSymb x ↔ (ULift.up (x 0) : M') ≤ ULift.up (x 1)
    exact (Language.OrderedStructure.relMap_leSymb (L := L) (M := M') (fun i ↦ (ULift.up (x i) : M')))
  have hAltN : HasAltChain { y : N | φ.Realize (Sum.elim aN (fun _ ↦ y)) } (pieces.card + 1) :=
    (@realize_altSentence_general L _ α _ N _ _ _ _ hN_ord φ (pieces.card + 1)).mp hN0_alt
  obtain ⟨y, z, hyz, hzy, hmem⟩ := hAltN
  have hAltM' : HasAltChain S (pieces.card + 1) := by
    refine ⟨fun i ↦ ULift.up (y i), fun i ↦ ULift.up (z i),
      fun i ↦ hyz i, fun i j hij ↦ hzy i j hij, fun i ↦ ?_⟩
    have hrel : ∀ t : N, φ.Realize (Sum.elim a' (fun _ ↦ ULift.up t)) ↔
        φ.Realize (Sum.elim aN (fun _ ↦ t)) := by
      intro t
      have h1 := (uliftEquiv.{u, v, w} (L := L) N).toElementaryEmbedding.map_formula φ
        (Sum.elim a' (fun _ ↦ ULift.up t))
      have h2 : (uliftEquiv.{u, v, w} (L := L) N).toElementaryEmbedding ∘
          Sum.elim a' (fun _ : Unit ↦ ULift.up t) = Sum.elim aN (fun _ : Unit ↦ t) := by
        funext u; cases u <;> rfl
      rw [h2] at h1
      exact h1.symm
    exact ⟨(hrel (y i)).mpr (hmem i).1, fun h ↦ (hmem i).2 ((hrel (z i)).mp h)⟩
  exact not_hasAltChain_of_pieces hpieces hAltM'

/-- **Main Theorem:** Every bundled model `M` of an o-minimal theory `T` satisfies
`HasUniformFrontierBound L M` (with the order topology induced by `modelOrderFromDLO`). -/
theorem hasUniformFrontierBound_of_isOMinimalTheory {L : Language.{u, v}} [L.IsOrdered]
    {T : L.Theory} {h : ∀ M : FormulaLoci.Models.{u, v, w} T, (M : Type _) ⊨ L.dlo}
    (hT : IsOMinimalTheory L T h) (M : FormulaLoci.Models.{u, v, w} T) :
    let := FormulaLoci.modelOrderFromDLO T h M
    let : TopologicalSpace M := Preorder.topology M
    HasUniformFrontierBound L M := by
  let : (M : Type _) ⊨ L.dlo := h M
  let : LinearOrder M := FormulaLoci.modelOrderFromDLO T h M
  let : L.OrderedStructure M := by
    change @L.OrderedStructure M _ (L.leOfStructure M) _
    infer_instance
  let : NoBotOrder M := Language.noBotOrder_of_dlo (L := L) (M := (M : Type _))
  let : NoTopOrder M := Language.noTopOrder_of_dlo (L := L) (M := (M : Type _))
  let : DenselyOrdered M := Language.denselyOrdered_of_dlo (L := L) (M := (M : Type _))
  let : NoMinOrder M := ⟨fun x ↦ by simpa only [not_le] using exists_not_ge x⟩
  let : NoMaxOrder M := ⟨fun x ↦ by simpa only [not_le] using exists_not_le x⟩
  let : TopologicalSpace M := Preorder.topology M
  let : OrderTopology M := ⟨rfl⟩
  dsimp only
  intro m A hA
  obtain ⟨p, params, φ, hφ⟩ := definable_exists_paramFree_formula hA
  obtain ⟨N₁, hN₁⟩ := exists_uniform_altChain_bound hT φ
  obtain ⟨N₂, hN₂⟩ := exists_uniform_altChain_bound hT (∼φ)
  refine ⟨4 * max N₁ N₂, fun x ↦ ?_⟩
  let s : Set M := { y : M | (x, y) ∈ A }
  have hs_eq : s = { y : M | φ.Realize (Sum.elim (Sum.elim params x) (fun _ ↦ y)) } := by
    ext y; exact hφ x y
  have hs_def : (Set.univ : Set M).Definable₁ L s := by
    show (Set.univ : Set M).Definable L { v : Fin 1 → M | v 0 ∈ s }
    rw [Set.definable_iff_exists_formula_sum]
    refine ⟨φ.relabel (Sum.map (fun z ↦ (⟨Sum.elim params x z, trivial⟩ : (Set.univ : Set M)))
      (fun _ ↦ (0 : Fin 1))), ?_⟩
    ext v
    simp only [hs_eq, Set.mem_ofPred_eq, Formula.realize_relabel]
    have hEq : Sum.elim (fun c : (Set.univ : Set M) ↦ (c : M)) v ∘
        Sum.map (fun z ↦ (⟨Sum.elim params x z, trivial⟩ : (Set.univ : Set M)))
          (fun _ : Unit ↦ (0 : Fin 1)) =
        Sum.elim (Sum.elim params x) (fun _ ↦ v 0) := by
      funext z; cases z <;> rfl
    rw [hEq]
  have hs_pres : Presented s := hT M s hs_def
  have hPos : ¬ HasAltChain s (max N₁ N₂) := fun hAlt ↦
    hN₁ M (Sum.elim params x) (hs_eq ▸ hAlt.mono (le_max_left N₁ N₂))
  have hNeg : ¬ HasAltChain sᶜ (max N₁ N₂) := by
    intro hAlt
    apply hN₂ M (Sum.elim params x)
    have hsc : sᶜ = { y : M | Formula.Realize (∼φ) (Sum.elim (Sum.elim params x) (fun _ ↦ y)) } := by
      ext y; simp [s, hs_eq, Formula.realize_not]
    exact hsc ▸ hAlt.mono (le_max_right N₁ N₂)
  exact frontier_ncard_le_of_not_hasAltChain hs_pres hPos hNeg

end UniformBound

end HigherToposTheory.OMinimal
