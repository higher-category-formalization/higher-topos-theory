/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors

Source of prefix sums and telescoping:
https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/Algebra/BigOperators/Finset/PartialSum.lean#L83-L133
https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/Algebra/BigOperators/Finset/PartialSum.lean#L174-L179
https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/Algebra/BigOperators/Finset/PartialSum.lean#L326-L330
Source of the comparison of lower cuts on the support:
https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/Data/Finsupp/OrderedCoupling/Uniqueness.lean#L52-L84
Changes: replace the lower sets by filtered finite cuts, specialize the prefix calculations
to real weights, use a local namespace,
and add the two-dimensional construction, support and uniqueness proofs.
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Preorder.Chain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# The monotone coupling of two barycentric vectors

To change the enrichment of a simplicial functor into geometric H in
[HTT Definition 1.2.10.1, p. 43](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61),
we need product stability for the geometric weak equivalences of p. 19.
Here we prove the finite weight calculation for a product of standard simplices.

A distribution on the product of two finite ordinals with totally ordered support
is determined by its marginals. The mass of a lower rectangle is the minimum of
their prefix sums. Taking successive differences in both coordinates gives
the unique such distribution, even when some weights vanish.

The [ordered coupling existence theorem](https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/Data/Finsupp/OrderedCoupling/Existence.lean#L70-L95)
uses arbitrary equal total mass. The companion [uniqueness theorem](https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/Data/Finsupp/OrderedCoupling/Uniqueness.lean#L121-L151)
uses non-strict chains and raw finitely supported functions. The theorem
`orderedCoupling_iff` identifies that formulation at normalized finite inputs
with the explicit joint weights below.
Compare the two-bin split in the [Tau Ceti prism construction](https://github.com/TauCetiProject/TauCeti/blob/c7c4564a2d2b8569c6b0b754ab2de02515355909/TauCeti/AlgebraicTopology/SimplicialSet/PrismRealization.lean#L163-L225).
-/

public section

open Convexity Finset

namespace HigherToposTheory.MonotoneCoupling
noncomputable section

variable {m n : ℕ}

/-- The sum of the weights below a cut. A cut beyond the end gives the total. -/
@[expose] def prefixSum (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n with i.val < k, x i

private theorem prefix_zero (x : Fin n → ℝ) : prefixSum 0 x = 0 := by
  simp [prefixSum]

private theorem prefix_succ {k : ℕ} (hk : k < n) (x : Fin n → ℝ) :
    prefixSum (k + 1) x = prefixSum k x + x ⟨k, hk⟩ := by
  have hfilter : univ.filter (fun i : Fin n ↦ (i : ℕ) < k + 1) =
      insert ⟨k, hk⟩ (univ.filter fun i : Fin n ↦ (i : ℕ) < k) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [prefixSum, prefixSum, hfilter, sum_insert (by simp), add_comm]

private theorem prefix_of_le {k : ℕ} (hk : n ≤ k) (x : Fin n → ℝ) :
    prefixSum k x = ∑ i, x i := by
  rw [prefixSum, filter_true_of_mem fun i _ ↦ i.isLt.trans_le hk]

private theorem telescope (F : ℝ → ℝ) (k : ℕ) (x : Fin n → ℝ) :
    prefixSum k (fun i : Fin n ↦ F (prefixSum (i.val + 1) x) - F (prefixSum i.val x)) =
      F (prefixSum k x) - F 0 := by
  induction k with
  | zero => rw [prefix_zero, prefix_zero, sub_self]
  | succ k ih =>
    by_cases hk : k < n
    · rw [prefix_succ hk, ih, prefix_succ hk x]
      exact sub_add_sub_cancel' _ _ _
    · have h : ∀ y : Fin n → ℝ, prefixSum (k + 1) y = prefixSum k y :=
        fun y ↦ (prefix_of_le (by omega) y).trans (prefix_of_le (by omega) y).symm
      rw [h, h, ih]

private theorem prefix_ext {x y : Fin n → ℝ} (h : ∀ k, prefixSum k x = prefixSum k y) :
    x = y := by
  funext i
  have := h (i.val + 1)
  rwa [prefix_succ i.isLt, prefix_succ i.isLt, h, add_right_inj] at this

private theorem prefix_mono (s : StdSimplex ℝ (Fin n)) :
    Monotone fun k ↦ prefixSum k s.weights :=
  fun _ _ h ↦ sum_le_sum_of_subset_of_nonneg
    (fun i hi ↦ by simp only [mem_filter, mem_univ, true_and] at hi ⊢; omega)
    (fun i _ _ ↦ s.nonneg i)

private theorem prefix_nonneg (s : StdSimplex ℝ (Fin n)) (k : ℕ) :
    0 ≤ prefixSum k s.weights :=
  sum_nonneg fun i _ ↦ s.nonneg i

private theorem prefix_le_one (s : StdSimplex ℝ (Fin n)) (k : ℕ) :
    prefixSum k s.weights ≤ 1 := by
  rw [← s.total_of_fintype]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ s.nonneg i)

/-- Mass of a lower rectangle, with both upper bounds excluded. -/
@[expose] def rectangle (z : Fin m × Fin n → ℝ) (k l : ℕ) : ℝ :=
  prefixSum k fun i : Fin m ↦ prefixSum l fun j : Fin n ↦ z (i, j)

private theorem rectangle_ext {z t : Fin m × Fin n → ℝ}
    (h : ∀ k l, rectangle z k l = rectangle t k l) : z = t := by
  funext ⟨i, j⟩
  exact congrFun (prefix_ext fun l ↦ congrFun (prefix_ext fun k ↦ h k l) i) j

private theorem prefix_map {A : Type} (z : StdSimplex ℝ A) (f : A → Fin n) (k : ℕ) :
    prefixSum k (z.map f).weights =
      ∑ a ∈ z.weights.support with (f a).val < k, z.weights a := by
  rw [prefixSum, sum_filter, sum_filter,
    ← Finsupp.sum_fintype (z.map f).weights (fun i r ↦ if i.val < k then r else 0) (by simp),
    StdSimplex.weights_map]
  exact Finsupp.sum_mapDomain_index (by simp) (by intros; split <;> simp)

private theorem rectangle_sum (z : StdSimplex ℝ (Fin m × Fin n)) (k l : ℕ) :
    rectangle z.weights k l =
      ∑ p ∈ (z.weights.support.filter (fun a ↦ a.1.val < k)) ∩
        (z.weights.support.filter (fun a ↦ a.2.val < l)), z.weights p := by
  unfold rectangle prefixSum
  rw [← sum_product]
  symm
  apply sum_subset
  · intro p hp
    simp at hp ⊢
    exact ⟨hp.1.2, hp.2.2⟩
  · intro p hp h
    simp only [mem_product, mem_filter, mem_univ, true_and] at hp
    by_contra hn
    have hm := Finsupp.mem_support_iff.mpr hn
    exact h (mem_inter.mpr ⟨mem_filter.mpr ⟨hm, hp.1⟩, mem_filter.mpr ⟨hm, hp.2⟩⟩)

private theorem nested (z : StdSimplex ℝ (Fin m × Fin n))
    (h : IsChain (· < ·) (z.weights.support : Set (Fin m × Fin n))) (k l : ℕ) :
    let A := z.weights.support.filter (fun p ↦ p.1.val < k)
    let B := z.weights.support.filter (fun p ↦ p.2.val < l)
    A ⊆ B ∨ B ⊆ A := by
  intro A B
  by_cases h₀ : ∃ p ∈ z.weights.support, p.1.val < k ∧ ¬p.2.val < l
  · obtain ⟨p, hp, hps, hpt⟩ := h₀
    right
    intro q hq
    obtain ⟨hq, hqt⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨hq, ?_⟩
    obtain rfl | hpq := eq_or_ne p q
    · exact hps
    obtain hpq | hqp := h hp hq hpq
    · exact (hpt (lt_of_le_of_lt (Prod.le_def.mp hpq.le).2 hqt)).elim
    · exact lt_of_le_of_lt (Prod.le_def.mp hqp.le).1 hps
  · left
    intro p hp
    obtain ⟨hp, hps⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp, by_contra fun hpt ↦ h₀ ⟨p, hp, hps, hpt⟩⟩

/-- A chain has nested lower cuts, so the smaller marginal gives the joint mass. -/
theorem rectangle_eq_min (z : StdSimplex ℝ (Fin m × Fin n))
    (h : IsChain (· < ·) (z.weights.support : Set (Fin m × Fin n))) (k l : ℕ) :
    rectangle z.weights k l =
      min (prefixSum k (z.map Prod.fst).weights) (prefixSum l (z.map Prod.snd).weights) := by
  rw [rectangle_sum, prefix_map, prefix_map]
  rcases nested z h k l with hab | hba
  · rw [inter_eq_left.mpr hab, min_eq_left
      (sum_le_sum_of_subset_of_nonneg hab (fun i _ _ ↦ z.nonneg i))]
  · rw [inter_eq_right.mpr hba, min_eq_right
      (sum_le_sum_of_subset_of_nonneg hba (fun i _ _ ↦ z.nonneg i))]

private theorem rectangle_fst (z : StdSimplex ℝ (Fin m × Fin n)) (k : ℕ) :
    rectangle z.weights k n = prefixSum k (z.map Prod.fst).weights := by
  rw [rectangle_sum, prefix_map, inter_eq_left.mpr]
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1, p.2.isLt⟩

private theorem rectangle_snd (z : StdSimplex ℝ (Fin m × Fin n)) (l : ℕ) :
    rectangle z.weights m l = prefixSum l (z.map Prod.snd).weights := by
  rw [rectangle_sum, prefix_map, inter_eq_right.mpr]
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1, p.1.isLt⟩

variable (s : StdSimplex ℝ (Fin m)) (t : StdSimplex ℝ (Fin n))

/-- The mixed difference of the two cumulative minima is the length of overlap
of the corresponding intervals of weights. -/
@[expose] def weight (p : Fin m × Fin n) : ℝ :=
  let a := prefixSum p.1.val s.weights
  let a' := prefixSum (p.1.val + 1) s.weights
  let b := prefixSum p.2.val t.weights
  let b' := prefixSum (p.2.val + 1) t.weights
  (min a' b' - min a b') - (min a' b - min a b)

private theorem mixed_nonneg {a a' b b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    0 ≤ (min a' b' - min a b') - (min a' b - min a b) := by
  simp only [min_def]
  split_ifs <;> linarith

private theorem weight_nonneg (p : Fin m × Fin n) : 0 ≤ weight s t p :=
  mixed_nonneg (prefix_mono s (Nat.le_succ p.1.val)) (prefix_mono t (Nat.le_succ p.2.val))

private theorem overlap (p : Fin m × Fin n) (h : weight s t p ≠ 0) :
    prefixSum p.1.val s.weights < prefixSum (p.2.val + 1) t.weights ∧
      prefixSum p.2.val t.weights < prefixSum (p.1.val + 1) s.weights := by
  have ha := prefix_mono s (Nat.le_succ p.1.val)
  have hb := prefix_mono t (Nat.le_succ p.2.val)
  constructor
  · by_contra! h'
    apply h
    simp only [weight, min_eq_right (h'.trans ha), min_eq_right h',
      min_eq_right (hb.trans (h'.trans ha)), min_eq_right (hb.trans h'), sub_self]
  · by_contra! h'
    apply h
    simp only [weight, min_eq_left (h'.trans hb), min_eq_left (ha.trans (h'.trans hb)),
      min_eq_left h', min_eq_left (ha.trans h'), sub_self]

private theorem rectangle_weight (k l : ℕ) :
    rectangle (weight s t) k l = min (prefixSum k s.weights) (prefixSum l t.weights) := by
  have row (i : Fin m) :
      prefixSum l (fun j : Fin n ↦ weight s t (i, j)) =
        min (prefixSum (i.val + 1) s.weights) (prefixSum l t.weights) -
          min (prefixSum i.val s.weights) (prefixSum l t.weights) := by
    have h := telescope (fun b ↦
      min (prefixSum (i.val + 1) s.weights) b - min (prefixSum i.val s.weights) b) l t.weights
    simpa only [weight, min_eq_right (prefix_nonneg s _), sub_self, sub_zero] using h
  unfold rectangle
  simp_rw [row]
  have h := telescope (fun a ↦ min a (prefixSum l t.weights)) k s.weights
  simpa only [min_eq_left (prefix_nonneg t _), sub_zero] using h

/-- The joint probability distribution with the prescribed marginals. -/
def coupling : StdSimplex ℝ (Fin m × Fin n) where
  weights := Finsupp.equivFunOnFinite.symm (weight s t)
  nonneg p := weight_nonneg s t p
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change ∑ p, weight s t p = 1
    have h := rectangle_weight s t m n
    simpa only [rectangle, prefix_of_le le_rfl, StdSimplex.total_of_fintype,
      min_self, Fintype.sum_prod_type] using h

theorem coupling_weights (p : Fin m × Fin n) :
    (coupling s t).weights p = weight s t p := by
  unfold coupling
  rfl

theorem coupling_fst : (coupling s t).map Prod.fst = s := by
  apply StdSimplex.ext
  apply DFunLike.coe_injective
  apply prefix_ext
  intro k
  rw [← rectangle_fst]
  change rectangle (weight s t) k n = _
  rw [rectangle_weight, prefix_of_le le_rfl, t.total_of_fintype, min_eq_left (prefix_le_one s k)]

theorem coupling_snd : (coupling s t).map Prod.snd = t := by
  apply StdSimplex.ext
  apply DFunLike.coe_injective
  apply prefix_ext
  intro l
  rw [← rectangle_snd]
  change rectangle (weight s t) m l = _
  rw [rectangle_weight, prefix_of_le le_rfl, s.total_of_fintype, min_eq_right (prefix_le_one t l)]

private theorem no_crossing {a b : Fin m × Fin n}
    (ha : weight s t a ≠ 0) (hb : weight s t b ≠ 0) (h : a.1 < b.1) :
    a.2 ≤ b.2 := by
  by_contra! h'
  have h₁ := (overlap s t a ha).2
  have h₂ := (overlap s t b hb).1
  have h₃ := prefix_mono s (show a.1.val + 1 ≤ b.1.val from h)
  have h₄ := prefix_mono t (show b.2.val + 1 ≤ a.2.val from h')
  exact (h₁.trans_le h₃).not_ge (h₂.le.trans h₄)

/-- Positive weights lie on a chain for the product order. -/
theorem coupling_chain :
    IsChain (· < ·) ((coupling s t).weights.support : Set (Fin m × Fin n)) := by
  intro a ha b hb ne
  have h₁ : weight s t a ≠ 0 := Finsupp.mem_support_iff.mp ha
  have h₂ : weight s t b ≠ 0 := Finsupp.mem_support_iff.mp hb
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact Or.inl (lt_of_le_of_ne ⟨h.le, no_crossing s t h₁ h₂ h⟩ ne)
  · rcases le_total a.2 b.2 with k | k
    · exact Or.inl (lt_of_le_of_ne ⟨h.le, k⟩ ne)
    · exact Or.inr (lt_of_le_of_ne ⟨h.ge, k⟩ ne.symm)
  · exact Or.inr (lt_of_le_of_ne ⟨h.le, no_crossing s t h₂ h₁ h⟩ ne.symm)

/-- Any joint distribution with chain support is recovered from its two projections. -/
theorem eq_coupling (z : StdSimplex ℝ (Fin m × Fin n))
    (h : IsChain (· < ·) (z.weights.support : Set (Fin m × Fin n))) :
    z = coupling (z.map Prod.fst) (z.map Prod.snd) := by
  apply StdSimplex.ext
  apply DFunLike.coe_injective
  apply rectangle_ext
  intro k l
  exact (rectangle_eq_min z h k l).trans (rectangle_weight _ _ k l).symm

/-- The raw finitely supported, non-strict chain formulation of ordered coupling,
specialized to the normalized marginal vectors. Its joint mass is automatically one. -/
theorem orderedCoupling_iff (w : (Fin m × Fin n) →₀ ℝ) :
    (0 ≤ w ∧ IsChain (· ≤ ·) (w.support : Set (Fin m × Fin n)) ∧
      Finsupp.mapDomain Prod.fst w = s.weights ∧ Finsupp.mapDomain Prod.snd w = t.weights) ↔
      w = (coupling s t).weights := by
  constructor
  · rintro ⟨hw, hc, hs, ht⟩
    have total : w.sum (fun _ r ↦ r) = 1 := by
      have h := s.total
      rw [← hs, Finsupp.sum_mapDomain_index (by simp) (by simp)] at h
      exact h
    let z : StdSimplex ℝ (Fin m × Fin n) := ⟨w, hw, total⟩
    have hz : IsChain (· < ·) (z.weights.support : Set (Fin m × Fin n)) := by
      intro a ha b hb ne
      exact (hc ha hb ne).imp (fun h ↦ lt_of_le_of_ne h ne) (fun h ↦ lt_of_le_of_ne h ne.symm)
    have h₁ : z.map Prod.fst = s := StdSimplex.ext hs
    have h₂ : z.map Prod.snd = t := StdSimplex.ext ht
    have h := eq_coupling z hz
    rw [h₁, h₂] at h
    exact congrArg StdSimplex.weights h
  · rintro rfl
    refine ⟨(coupling s t).nonneg, ?_, congrArg StdSimplex.weights (coupling_fst s t),
      congrArg StdSimplex.weights (coupling_snd s t)⟩
    intro a ha b hb ne
    exact (coupling_chain s t ha hb ne).imp le_of_lt le_of_lt

/-- The vertex distribution of any simplex in a product of standard simplices.
Repeated vertices are allowed. -/
theorem map_eq_coupling {d : ℕ} (w : StdSimplex ℝ (Fin d)) (f : Fin d →o Fin m × Fin n) :
    w.map f = coupling (w.map fun i ↦ (f i).1) (w.map fun i ↦ (f i).2) := by
  suffices h : IsChain (· < ·) ((w.map f).weights.support : Set (Fin m × Fin n)) by
    simpa only [StdSimplex.map_map] using eq_coupling (w.map f) h
  have mem (p : Fin m × Fin n) (hp : p ∈ (w.map f).weights.support) : p ∈ Set.range f := by
    by_contra hn
    exact Finsupp.mem_support_iff.mp hp
      ((StdSimplex.mem_range_map_iff f (w.map f)).1 ⟨w, rfl⟩ p hn)
  intro a ha b hb ne
  obtain ⟨i, rfl⟩ := mem a ha
  obtain ⟨j, rfl⟩ := mem b hb
  rcases le_total i j with hij | hji
  · exact Or.inl (lt_of_le_of_ne (f.monotone hij) ne)
  · exact Or.inr (lt_of_le_of_ne (f.monotone hji) ne.symm)

/-- There is exactly one chain-supported joint vector for any two barycentric vectors. -/
theorem existsUnique_coupling :
    ∃! z : StdSimplex ℝ (Fin m × Fin n), z.map Prod.fst = s ∧ z.map Prod.snd = t ∧
      IsChain (· < ·) (z.weights.support : Set (Fin m × Fin n)) := by
  refine ⟨coupling s t, ⟨coupling_fst s t, coupling_snd s t, coupling_chain s t⟩, ?_⟩
  rintro z ⟨hs, ht, h⟩
  simpa only [hs, ht] using eq_coupling z h

end
end HigherToposTheory.MonotoneCoupling
