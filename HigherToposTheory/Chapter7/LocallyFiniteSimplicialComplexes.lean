module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.UnitInterval

/-!
# Locally finite simplicial complexes and geometric combinatorics

This module provides lightweight geometric-combinatorial infrastructure for locally finite
simplicial complexes, used in the proof of [HTT Proposition 7.3.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=800)
to show that a map of locally compact ANRs that restricts to homotopy equivalences over all open
subsets is a fine homotopy equivalence.

* `SimplicialComplex`: abstract simplicial complexes on a vertex type `A : Type u`.
* `Realization`: geometric realization as a subspace of `A → ℝ` with the product topology, which
  agrees with the weak topology on every locally finite simplicial complex
  (`continuous_of_continuousOn_closedSimplex`).
* `extend_from_closedSimplexBoundary_of_nullHomotopic`: radial coning extension of a null-homotopic
  map from the boundary of a closed simplex to the whole closed simplex.
* `exists_subdivision_with_small_mesh`: iterated barycentric subdivision of a finite simplicial
  complex preserving dimension and subcomplexes while shrinking coordinate mesh below any `ε > 0`.
* `prismComplex`, `prismToProd`, `prodToPrism`: explicit piecewise-linear prism triangulation of
  `|L| × I` for a locally finite simplicial complex `L`.
* `shellVertices`, `shellComplex`, `bridgeComplex`: connected-component and graph-distance-shell
  decomposition of a locally finite simplicial complex into finite shells and finite bridges.
-/

public section

open Set Topology Filter
open scoped Classical unitInterval BigOperators

universe u

namespace HigherToposTheory.LocallyFiniteSimplicialComplexes

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem continuous_finset_sum {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem finset_sum_smul {ι M : Type*} [AddCommMonoid M] [Module ℝ M]
    (s : Finset ι) (f : ι → ℝ) (m : M) :
    (∑ i ∈ s, f i) • m = ∑ i ∈ s, f i • m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_smul, ih]

private theorem nsmul_eq_real_smul {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (n : ℕ) (m : M) : n • m = (n : ℝ) • m := by
  induction n with
  | zero => simp
  | succ n ih => simp [add_smul, ih]

/-! ### Section 1: Abstract simplicial complexes and geometric realization -/

/-- An abstract simplicial complex on a vertex type `A`: a collection of nonempty finite subsets
of `A` closed under taking nonempty subsets. -/
structure SimplicialComplex (A : Type u) where
  simplices : Set (Finset A)
  nonempty_of_mem : ∀ {s}, s ∈ simplices → s.Nonempty
  down_closed : ∀ {s t}, s ∈ simplices → t ⊆ s → t.Nonempty → t ∈ simplices

namespace SimplicialComplex

variable {A : Type u}

/-- A simplicial complex is locally finite if every vertex belongs to only finitely many
simplices. -/
@[expose] def IsLocallyFinite (K : SimplicialComplex A) : Prop :=
  ∀ a : A, { s : Finset A | s ∈ K.simplices ∧ a ∈ s }.Finite

/-- A simplicial complex is finite if it has only finitely many simplices. -/
@[expose] def IsFinite (K : SimplicialComplex A) : Prop :=
  K.simplices.Finite

theorem IsFinite.isLocallyFinite {K : SimplicialComplex A} (hK : K.IsFinite) :
    K.IsLocallyFinite :=
  fun _ ↦ hK.subset fun _ hs ↦ hs.1

/-- The empty simplicial complex on `A`. -/
@[expose] def empty (A : Type u) : SimplicialComplex A where
  simplices := ∅
  nonempty_of_mem h := False.elim h
  down_closed h := False.elim h

/-- Subcomplex induced on a subset `S ⊆ A` of vertices. -/
@[expose] def induced (K : SimplicialComplex A) (S : Set A) : SimplicialComplex A where
  simplices := { s ∈ K.simplices | ∀ a ∈ s, a ∈ S }
  nonempty_of_mem hs := K.nonempty_of_mem hs.1
  down_closed hs hts ht := ⟨K.down_closed hs.1 hts ht, fun a ha ↦ hs.2 a (hts ha)⟩

theorem induced_sub (K : SimplicialComplex A) (S : Set A) :
    (K.induced S).simplices ⊆ K.simplices :=
  fun _ hs ↦ hs.1

theorem induced_isFinite {K : SimplicialComplex A} {S : Set A} (hS : S.Finite) :
    (K.induced S).IsFinite := by
  refine (hS.toFinset.powerset.finite_toSet).subset fun s hs ↦ ?_
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro a ha
  exact hS.mem_toFinset.2 (hs.2 a ha)

/-- Intersection of two simplicial complexes on `A`. -/
@[expose] def inter (K₁ K₂ : SimplicialComplex A) : SimplicialComplex A where
  simplices := K₁.simplices ∩ K₂.simplices
  nonempty_of_mem hs := K₁.nonempty_of_mem hs.1
  down_closed hs hts ht := ⟨K₁.down_closed hs.1 hts ht, K₂.down_closed hs.2 hts ht⟩

/-- Union of two simplicial complexes on `A`. -/
@[expose] def union (K₁ K₂ : SimplicialComplex A) : SimplicialComplex A where
  simplices := K₁.simplices ∪ K₂.simplices
  nonempty_of_mem hs := hs.elim K₁.nonempty_of_mem K₂.nonempty_of_mem
  down_closed hs hts ht := hs.elim (fun h ↦ Or.inl (K₁.down_closed h hts ht))
    (fun h ↦ Or.inr (K₂.down_closed h hts ht))

/-- The `k`-skeleton of a simplicial complex `K`. -/
@[expose] def skeleton (K : SimplicialComplex A) (k : ℕ) : SimplicialComplex A where
  simplices := { s ∈ K.simplices | s.card ≤ k + 1 }
  nonempty_of_mem hs := K.nonempty_of_mem hs.1
  down_closed hs hts ht :=
    ⟨K.down_closed hs.1 hts ht, (Finset.card_le_card hts).trans hs.2⟩

/-- The set of vertices occurring in `K`. -/
@[expose] def vertices (K : SimplicialComplex A) : Set A :=
  { a : A | {a} ∈ K.simplices }

theorem mem_vertices_of_mem {K : SimplicialComplex A} {s : Finset A} {a : A}
    (hs : s ∈ K.simplices) (ha : a ∈ s) : a ∈ K.vertices :=
  K.down_closed hs (Finset.singleton_subset_iff.2 ha) (Finset.singleton_nonempty a)

theorem vertices_finite_of_isFinite {K : SimplicialComplex A} (hK : K.IsFinite) :
    K.vertices.Finite := by
  refine (hK.biUnion fun s _ ↦ (s : Set A).toFinite).subset fun a ha ↦ ?_
  exact Set.mem_iUnion₂.2 ⟨{a}, ha, Finset.mem_singleton_self a⟩

end SimplicialComplex

/-- The geometric realization `|K|` of a simplicial complex `K` on `A`, realized as a subspace of
`A → ℝ` with the product topology. For locally finite `K`, this agrees with the weak topology. -/
@[expose] def Realization {A : Type u} (K : SimplicialComplex A) : Type u :=
  { w : A → ℝ // (∀ a, 0 ≤ w a) ∧ ∃ s ∈ K.simplices, (∀ a ∉ s, w a = 0) ∧ ∑ a ∈ s, w a = 1 }

instance {A : Type u} (K : SimplicialComplex A) : TopologicalSpace (Realization K) :=
  inferInstanceAs (TopologicalSpace { _w : A → ℝ // _ })

instance {A : Type u} (K : SimplicialComplex A) : T2Space (Realization K) :=
  inferInstanceAs (T2Space { _w : A → ℝ // _ })

namespace Realization

variable {A : Type u} {K : SimplicialComplex A}

theorem nonneg (w : Realization K) (a : A) : 0 ≤ w.1 a :=
  w.2.1 a

theorem continuous_apply (a : A) : Continuous (fun w : Realization K ↦ w.1 a) :=
  (_root_.continuous_apply a).comp continuous_subtype_val

/-- The exact carrier simplex `{ a : A | w a ≠ 0 }` of a point `w ∈ |K|`. -/
def supportSimplex (w : Realization K) : Finset A :=
  let s := Classical.choose w.2.2
  s.filter (fun a ↦ w.1 a ≠ 0)

theorem mem_supportSimplex_iff (w : Realization K) (a : A) :
    a ∈ w.supportSimplex ↔ w.1 a ≠ 0 := by
  dsimp only [supportSimplex]
  have hs := Classical.choose_spec w.2.2
  constructor
  · intro ha; exact (Finset.mem_filter.1 ha).2
  · intro hne
    refine Finset.mem_filter.2 ⟨?_, hne⟩
    by_contra hnot
    exact hne (hs.2.1 a hnot)

theorem supportSimplex_pos_iff (w : Realization K) (a : A) :
    a ∈ w.supportSimplex ↔ 0 < w.1 a := by
  rw [mem_supportSimplex_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne (w.nonneg a) h.symm, ne_of_gt⟩

theorem eq_zero_of_notMem_supportSimplex (w : Realization K) {a : A}
    (ha : a ∉ w.supportSimplex) : w.1 a = 0 := by
  by_contra hne
  exact ha ((w.mem_supportSimplex_iff a).2 hne)

theorem sum_eq_one_of_supportSimplex_subset (w : Realization K) {s : Finset A}
    (hs : w.supportSimplex ⊆ s) : ∑ a ∈ s, w.1 a = 1 := by
  classical
  obtain ⟨s₀, _, hs₀zero, hs₀sum⟩ := w.2.2
  have h1 : ∑ a ∈ s, w.1 a = ∑ a ∈ w.supportSimplex, w.1 a := by
    symm
    refine Finset.sum_subset hs fun a _ ha ↦ w.eq_zero_of_notMem_supportSimplex ha
  have h2 : ∑ a ∈ s₀, w.1 a = ∑ a ∈ w.supportSimplex, w.1 a := by
    symm
    refine Finset.sum_subset (fun a ha ↦ ?_) fun a _ ha ↦ w.eq_zero_of_notMem_supportSimplex ha
    by_contra hnot
    exact (w.mem_supportSimplex_iff a).1 ha (hs₀zero a hnot)
  rw [h1, ← h2, hs₀sum]

theorem sum_supportSimplex_eq_one (w : Realization K) :
    ∑ a ∈ w.supportSimplex, w.1 a = 1 :=
  w.sum_eq_one_of_supportSimplex_subset Subset.rfl

theorem supportSimplex_nonempty (w : Realization K) : w.supportSimplex.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have h := w.sum_supportSimplex_eq_one
  rw [hemp, Finset.sum_empty] at h
  exact zero_ne_one h

theorem supportSimplex_mem (w : Realization K) : w.supportSimplex ∈ K.simplices := by
  have hs := Classical.choose_spec w.2.2
  refine K.down_closed hs.1 (fun a ha ↦ ?_) w.supportSimplex_nonempty
  exact (Finset.mem_filter.1 ha).1

theorem le_one (w : Realization K) (a : A) : w.1 a ≤ 1 := by
  by_cases ha : a ∈ w.supportSimplex
  · calc w.1 a ≤ ∑ b ∈ w.supportSimplex, w.1 b :=
        Finset.single_le_sum (fun b _ ↦ w.nonneg b) ha
      _ = 1 := w.sum_supportSimplex_eq_one
  · rw [w.eq_zero_of_notMem_supportSimplex ha]; exact zero_le_one

theorem ext {w₁ w₂ : Realization K} (h : ∀ a, w₁.1 a = w₂.1 a) : w₁ = w₂ :=
  Subtype.ext (funext h)

/-- The closed simplex `|s| ⊆ |K|` associated to a finset `s : Finset A`. -/
@[expose] def closedSimplex (K : SimplicialComplex A) (s : Finset A) : Set (Realization K) :=
  { w | ∀ a ∉ s, w.1 a = 0 }

theorem mem_closedSimplex_iff_supportSimplex_subset {w : Realization K} {s : Finset A} :
    w ∈ closedSimplex K s ↔ w.supportSimplex ⊆ s := by
  constructor
  · intro hw a ha
    by_contra hnot
    exact (w.mem_supportSimplex_iff a).1 ha (hw a hnot)
  · intro hsub a ha
    exact w.eq_zero_of_notMem_supportSimplex fun hmem ↦ ha (hsub hmem)

theorem isClosed_closedSimplex (K : SimplicialComplex A) (s : Finset A) :
    IsClosed (closedSimplex K s) := by
  have hEq : closedSimplex K s = ⋂ a : { a : A // a ∉ s }, { w : Realization K | w.1 a.1 = 0 } := by
    ext w; simp [closedSimplex]
  rw [hEq]
  exact isClosed_iInter fun a ↦ isClosed_eq (continuous_apply a.1) continuous_const

/-- Extending the weights by zero identifies the standard simplex on a face with the
corresponding closed simplex of the realization. -/
def closedSimplexHomeomorph (K : SimplicialComplex A) {s : Finset A}
    (hs : s ∈ K.simplices) : Convexity.StdSimplex ℝ s ≃ₜ closedSimplex K s := by
  let f (v : Convexity.StdSimplex ℝ s) (a : A) : ℝ := if ha : a ∈ s then v.weights ⟨a, ha⟩ else 0
  let extend (v : Convexity.StdSimplex ℝ s) : Realization K :=
    ⟨f v, fun a ↦ by
      dsimp [f]
      split_ifs with ha
      · exact v.nonneg ⟨a, ha⟩
      · exact le_rfl,
      ⟨s, hs, fun a ha ↦ by simp [f, ha], by
        rw [← Finset.sum_attach]
        simpa [f] using v.total_of_fintype⟩⟩
  let restrict (w : closedSimplex K s) : Convexity.StdSimplex ℝ s :=
    { weights := Finsupp.equivFunOnFinite.symm (fun a ↦ w.1.1 a.1)
      nonneg := fun a ↦ w.1.nonneg a.1
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        change ∑ a : s, w.1.1 a.1 = 1
        rw [Finset.sum_coe_sort]
        exact w.1.sum_eq_one_of_supportSimplex_subset
          (mem_closedSimplex_iff_supportSimplex_subset.1 w.2) }
  refine
    { toFun := fun v ↦ ⟨extend v, fun a ha ↦ by simp [extend, f, ha]⟩
      invFun := restrict
      left_inv := fun v ↦ Convexity.StdSimplex.ext (Finsupp.ext fun a ↦ by
        change f v a.1 = v.weights a
        simp [f, a.2])
      right_inv := fun w ↦ Subtype.ext (Realization.ext fun a ↦ by
        change f (restrict w) a = w.1.1 a
        by_cases ha : a ∈ s
        · simp [f, restrict, ha]
        · simpa [f, ha] using (w.2 a ha).symm)
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun a ↦ ?_) _) _
      continuous_invFun := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ s).continuous_iff.2
        (continuous_pi fun a ↦ (continuous_apply a.1).comp continuous_subtype_val) }
  by_cases ha : a ∈ s
  · simpa [f, ha] using Convexity.StdSimplex.continuous_weights_apply ℝ (⟨a, ha⟩ : s)
  · simp [f, ha, continuous_const]

theorem closedSimplexHomeomorph_apply_weight (K : SimplicialComplex A) {s : Finset A}
    (hs : s ∈ K.simplices) (v : Convexity.StdSimplex ℝ s) (a : s) :
    (closedSimplexHomeomorph K hs v).1.1 a.1 = v.weights a := by
  simp [closedSimplexHomeomorph, a.2]

theorem supportSimplex_closedSimplexHomeomorph_eq_iff (K : SimplicialComplex A) {s : Finset A}
    (hs : s ∈ K.simplices) (v : Convexity.StdSimplex ℝ s) :
    (closedSimplexHomeomorph K hs v).1.supportSimplex = s ↔ ∀ a, 0 < v.weights a := by
  let w := closedSimplexHomeomorph K hs v
  constructor
  · intro h a
    rw [← closedSimplexHomeomorph_apply_weight K hs]
    exact (w.1.supportSimplex_pos_iff a.1).1 (h.symm ▸ a.2)
  · intro h
    refine Finset.Subset.antisymm (mem_closedSimplex_iff_supportSimplex_subset.1 w.2)
      (fun a ha ↦ (w.1.supportSimplex_pos_iff a).2 ?_)
    rw [closedSimplexHomeomorph_apply_weight K hs v ⟨a, ha⟩]
    exact h ⟨a, ha⟩

theorem isCompact_closedSimplex (K : SimplicialComplex A) {s : Finset A} (hs : s ∈ K.simplices) :
    IsCompact (closedSimplex K s) := by
  let : CompactSpace (closedSimplex K s) := (closedSimplexHomeomorph K hs).compactSpace
  exact isCompact_iff_compactSpace.mpr ‹_›

theorem isCompact_univ_of_isFinite (hK : K.IsFinite) :
    IsCompact (Set.univ : Set (Realization K)) := by
  have hcov : (Set.univ : Set (Realization K)) = ⋃ s ∈ K.simplices, closedSimplex K s := by
    ext w; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    exact ⟨w.supportSimplex, w.supportSimplex_mem,
      mem_closedSimplex_iff_supportSimplex_subset.2 Subset.rfl⟩
  rw [hcov]
  exact hK.isCompact_biUnion fun s hs ↦ isCompact_closedSimplex K hs

theorem compactSpace_of_isFinite (hK : K.IsFinite) : CompactSpace (Realization K) :=
  isCompact_univ_iff.1 (isCompact_univ_of_isFinite hK)

/-- The boundary `|∂s| ⊆ |s|` of a closed simplex `s`. -/
@[expose] def closedSimplexBoundary (K : SimplicialComplex A) (s : Finset A) : Set (Realization K) :=
  { w ∈ closedSimplex K s | ∃ a ∈ s, w.1 a = 0 }

theorem closedSimplexHomeomorph_mem_boundary_iff (K : SimplicialComplex A) {s : Finset A}
    (hs : s ∈ K.simplices) (v : Convexity.StdSimplex ℝ s) :
    (closedSimplexHomeomorph K hs v).1 ∈ closedSimplexBoundary K s ↔ ∃ a, v.weights a = 0 := by
  constructor
  · rintro ⟨_, a, ha, hz⟩
    exact ⟨⟨a, ha⟩, (closedSimplexHomeomorph_apply_weight K hs v ⟨a, ha⟩).symm.trans hz⟩
  · rintro ⟨a, hz⟩
    exact ⟨(closedSimplexHomeomorph K hs v).2, a, a.2,
      (closedSimplexHomeomorph_apply_weight K hs v a).trans hz⟩

/-- The zero-weight boundary of the standard simplex maps homeomorphically to the
boundary of the corresponding closed simplex. -/
def closedSimplexBoundaryHomeomorph (K : SimplicialComplex A) {s : Finset A}
    (hs : s ∈ K.simplices) :
    {v : Convexity.StdSimplex ℝ s // ∃ a, v.weights a = 0} ≃ₜ closedSimplexBoundary K s := by
  let e := closedSimplexHomeomorph K hs
  let e' := e.subtype (p := fun v : Convexity.StdSimplex ℝ s ↦ ∃ a, v.weights a = 0)
    (q := fun w : closedSimplex K s ↦ (w : Realization K) ∈ closedSimplexBoundary K s)
    (fun v ↦ by exact (closedSimplexHomeomorph_mem_boundary_iff K hs v).symm)
  exact e'.trans
    { toFun := fun w ↦ ⟨w.1.1, w.2⟩
      invFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

theorem isClosed_closedSimplexBoundary (K : SimplicialComplex A) (s : Finset A) :
    IsClosed (closedSimplexBoundary K s) := by
  have hEq : closedSimplexBoundary K s =
      closedSimplex K s ∩ ⋃ a ∈ s, { w : Realization K | w.1 a = 0 } := by
    ext w; simp [closedSimplexBoundary]
  rw [hEq]
  exact (isClosed_closedSimplex K s).inter
    (s.finite_toSet.isClosed_biUnion fun a _ ↦ isClosed_eq (continuous_apply a) continuous_const)

theorem isCompact_closedSimplexBoundary (K : SimplicialComplex A) {s : Finset A}
    (hs : s ∈ K.simplices) : IsCompact (closedSimplexBoundary K s) :=
  (isCompact_closedSimplex K hs).of_isClosed_subset (isClosed_closedSimplexBoundary K s)
    fun _ hw ↦ hw.1

/-- The realization of a vertex `a` with `{a} ∈ K.simplices`. -/
@[expose] def vertexPoint (K : SimplicialComplex A) (a : A) (ha : {a} ∈ K.simplices) : Realization K :=
  ⟨fun b ↦ if b = a then 1 else 0,
    fun b ↦ by dsimp only; split_ifs <;> norm_num,
    ⟨{a}, ha, fun b hb ↦ by
      dsimp only; split_ifs with h
      · exact absurd (Finset.mem_singleton.2 h) hb
      · rfl, by simp⟩⟩

theorem vertexPoint_apply (K : SimplicialComplex A) {a : A} (ha : {a} ∈ K.simplices) (b : A) :
    (vertexPoint K a ha).1 b = if b = a then 1 else 0 :=
  rfl

/-- The subset of `|K|` corresponding to a subcomplex `K₀` of `K`. -/
@[expose] def subcomplexSet (K K₀ : SimplicialComplex A) : Set (Realization K) :=
  { w | w.supportSimplex ∈ K₀.simplices }

theorem subcomplexSet_eq_biUnion (K K₀ : SimplicialComplex A) :
    subcomplexSet K K₀ = ⋃ s ∈ K₀.simplices, closedSimplex K s := by
  ext w; constructor
  · intro hw
    exact Set.mem_iUnion₂.2 ⟨w.supportSimplex, hw,
      mem_closedSimplex_iff_supportSimplex_subset.2 Subset.rfl⟩
  · intro hw
    obtain ⟨s, hs, hws⟩ := Set.mem_iUnion₂.1 hw
    exact K₀.down_closed hs (mem_closedSimplex_iff_supportSimplex_subset.1 hws) w.supportSimplex_nonempty

/-- Inclusion `|K₀| → |K|` for a subcomplex `K₀ ≤ K`. -/
@[expose] def subcomplexIncl {K₀ K : SimplicialComplex A} (hsub : K₀.simplices ⊆ K.simplices) :
    C(Realization K₀, Realization K) :=
  ⟨fun w ↦ ⟨w.1, w.2.1, by
      obtain ⟨s, hs, h⟩ := w.2.2
      exact ⟨s, hsub hs, h⟩⟩,
    Continuous.subtype_mk continuous_subtype_val _⟩

theorem range_subcomplexIncl {K₀ K : SimplicialComplex A} (hsub : K₀.simplices ⊆ K.simplices) :
    Set.range (subcomplexIncl hsub) = subcomplexSet K K₀ := by
  ext w; constructor
  · rintro ⟨u, rfl⟩
    change (subcomplexIncl hsub u).supportSimplex ∈ K₀.simplices
    have hEq : (subcomplexIncl hsub u).supportSimplex = u.supportSimplex := by
      ext a; rw [mem_supportSimplex_iff, mem_supportSimplex_iff]; rfl
    rw [hEq]; exact u.supportSimplex_mem
  · intro hw
    refine ⟨⟨w.1, w.2.1, w.supportSimplex, hw,
      fun a ha ↦ w.eq_zero_of_notMem_supportSimplex ha, w.sum_supportSimplex_eq_one⟩, rfl⟩

/-- Homeomorphism between `|K₀|` and `subcomplexSet K K₀`. -/
def subcomplexHomeo {K₀ K : SimplicialComplex A} (hsub : K₀.simplices ⊆ K.simplices) :
    Realization K₀ ≃ₜ subcomplexSet K K₀ := by
  have hmem : ∀ u : Realization K₀, subcomplexIncl hsub u ∈ subcomplexSet K K₀ := fun u ↦ by
    rw [← range_subcomplexIncl hsub]; exact ⟨u, rfl⟩
  refine
    { toFun := fun u ↦ ⟨subcomplexIncl hsub u, hmem u⟩
      invFun := fun w ↦ ⟨w.1.1, w.1.2.1, w.1.supportSimplex, w.2,
        fun a ha ↦ w.1.eq_zero_of_notMem_supportSimplex ha, w.1.sum_supportSimplex_eq_one⟩
      left_inv := fun _ ↦ ext fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext (ext fun _ ↦ rfl)
      continuous_toFun := Continuous.subtype_mk (subcomplexIncl hsub).continuous _
      continuous_invFun := Continuous.subtype_mk
        (continuous_pi fun a ↦ (continuous_apply (K := K) a).comp continuous_subtype_val) _ }

/-! ### Section 2: Pasting lemmas for locally finite simplicial complexes -/

/-- A continuous-on function on finitely many closed sets is continuous on their union. -/
theorem continuousOn_biUnion_finset {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {ι : Type*} (S : Finset ι) (C : ι → Set X) (f : X → Z)
    (hC : ∀ i ∈ S, IsClosed (C i)) (hf : ∀ i ∈ S, ContinuousOn f (C i)) :
    ContinuousOn f (⋃ i ∈ S, C i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hEq : (⋃ i ∈ insert a S, C i) = C a ∪ ⋃ i ∈ S, C i := by
      ext x; simp
    rw [hEq]
    refine (hf a (Finset.mem_insert_self a S)).union_of_isClosed
      (ih (fun i hi ↦ hC i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
      (hC a (Finset.mem_insert_self a S))
      (S.finite_toSet.isClosed_biUnion fun i hi ↦ hC i (Finset.mem_insert_of_mem hi))

/-- **Locally finite pasting lemma.** On a locally finite simplicial complex `K`, a map
`f : |K| → Z` is continuous if its restriction to every closed simplex `|s|` is continuous. -/
theorem continuous_of_continuousOn_closedSimplex {Z : Type*} [TopologicalSpace Z]
    (hLF : K.IsLocallyFinite) (f : Realization K → Z)
    (hf : ∀ s ∈ K.simplices, ContinuousOn f (closedSimplex K s)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro w
  obtain ⟨a₀, ha₀⟩ := w.supportSimplex_nonempty
  have hpos : 0 < w.1 a₀ := (w.supportSimplex_pos_iff a₀).1 ha₀
  let O : Set (Realization K) := { u | 0 < u.1 a₀ }
  have hO_open : IsOpen O := isOpen_lt continuous_const (continuous_apply a₀)
  have hwO : w ∈ O := hpos
  let S : Finset (Finset A) := (hLF a₀).toFinset
  have hO_sub : O ⊆ ⋃ s ∈ S, closedSimplex K s := by
    intro u hu
    refine Set.mem_iUnion₂.2 ⟨u.supportSimplex, ?_,
      mem_closedSimplex_iff_supportSimplex_subset.2 Subset.rfl⟩
    exact (hLF a₀).mem_toFinset.2 ⟨u.supportSimplex_mem, (u.supportSimplex_pos_iff a₀).2 hu⟩
  have hcontU : ContinuousOn f (⋃ s ∈ S, closedSimplex K s) :=
    continuousOn_biUnion_finset S (closedSimplex K) f
      (fun s _ ↦ isClosed_closedSimplex K s)
      (fun s hs ↦ hf s ((hLF a₀).mem_toFinset.1 hs).1)
  exact (hcontU.mono hO_sub).continuousAt (hO_open.mem_nhds hwO)

/-- **Locally finite product pasting lemma.** On `|K| × T` for a locally finite simplicial complex
`K` and any space `T`, a map `f : |K| × T → Z` is continuous if its restriction to `|s| × univ` is
continuous for every simplex `s ∈ K.simplices`. -/
theorem continuous_prod_of_continuousOn_closedSimplex {T Z : Type*}
    [TopologicalSpace T] [TopologicalSpace Z]
    (hLF : K.IsLocallyFinite) (f : Realization K × T → Z)
    (hf : ∀ s ∈ K.simplices, ContinuousOn f (closedSimplex K s ×ˢ Set.univ)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  rintro ⟨w, t⟩
  obtain ⟨a₀, ha₀⟩ := w.supportSimplex_nonempty
  have hpos : 0 < w.1 a₀ := (w.supportSimplex_pos_iff a₀).1 ha₀
  let O : Set (Realization K × T) := { q | 0 < q.1.1 a₀ }
  have hO_open : IsOpen O := isOpen_lt continuous_const ((continuous_apply a₀).comp continuous_fst)
  let S : Finset (Finset A) := (hLF a₀).toFinset
  have hO_sub : O ⊆ ⋃ s ∈ S, closedSimplex K s ×ˢ Set.univ := by
    rintro ⟨u, t'⟩ hu
    refine Set.mem_iUnion₂.2 ⟨u.supportSimplex, ?_,
      ⟨mem_closedSimplex_iff_supportSimplex_subset.2 Subset.rfl, trivial⟩⟩
    exact (hLF a₀).mem_toFinset.2 ⟨u.supportSimplex_mem, (u.supportSimplex_pos_iff a₀).2 hu⟩
  have hcontU : ContinuousOn f (⋃ s ∈ S, closedSimplex K s ×ˢ Set.univ) :=
    continuousOn_biUnion_finset S (fun s ↦ closedSimplex K s ×ˢ Set.univ) f
      (fun s _ ↦ (isClosed_closedSimplex K s).prod isClosed_univ)
      (fun s hs ↦ hf s ((hLF a₀).mem_toFinset.1 hs).1)
  exact (hcontU.mono hO_sub).continuousAt (hO_open.mem_nhds hpos)

theorem isClosed_subcomplexSet_of_isLocallyFinite (hLF : K.IsLocallyFinite)
    {K₀ : SimplicialComplex A} :
    IsClosed (subcomplexSet K K₀) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro w hw
  obtain ⟨a₀, ha₀⟩ := w.supportSimplex_nonempty
  let O : Set (Realization K) := { u | 0 < u.1 a₀ }
  have hO_open : IsOpen O := isOpen_lt continuous_const (continuous_apply a₀)
  let S : Finset (Finset A) := (hLF a₀).toFinset
  let C : Set (Realization K) := ⋃ s ∈ S.filter (fun s ↦ s ∈ K₀.simplices), closedSimplex K s
  have hC_closed : IsClosed C :=
    (S.filter (fun s ↦ s ∈ K₀.simplices)).finite_toSet.isClosed_biUnion
      fun s _ ↦ isClosed_closedSimplex K s
  have hwC : w ∉ C := by
    intro hmem
    obtain ⟨s, hs, hws⟩ := Set.mem_iUnion₂.1 hmem
    have hs₀ : s ∈ K₀.simplices := (Finset.mem_filter.1 hs).2
    exact hw (K₀.down_closed hs₀ (mem_closedSimplex_iff_supportSimplex_subset.1 hws)
      w.supportSimplex_nonempty)
  refine Filter.mem_of_superset ((hO_open.inter hC_closed.isOpen_compl).mem_nhds
    ⟨(w.supportSimplex_pos_iff a₀).1 ha₀, hwC⟩) fun u ⟨huO, huC⟩ huK₀ ↦ huC ?_
  refine Set.mem_iUnion₂.2 ⟨u.supportSimplex, ?_,
    mem_closedSimplex_iff_supportSimplex_subset.2 Subset.rfl⟩
  exact Finset.mem_filter.2 ⟨(hLF a₀).mem_toFinset.2
    ⟨u.supportSimplex_mem, (u.supportSimplex_pos_iff a₀).2 huO⟩, huK₀⟩

/-! ### Section 3: Radial coning extension from a simplex boundary -/

/-- **Radial coning extension.** Let `s ∈ K.simplices` have at least two vertices. Any continuous
map `g_bdry : |∂s| → Z` that is null-homotopic via `H : |∂s| × I → Z` to a point `x₀ : Z` extends
to a continuous map `g : |s| → Z` whose image is contained in `{x₀} ∪ range H`. -/
theorem extend_from_closedSimplexBoundary_of_nullHomotopic {Z : Type*} [TopologicalSpace Z]
    (K : SimplicialComplex A) {s : Finset A} (hs : s ∈ K.simplices) (hcard : 2 ≤ s.card)
    (g_bdry : C(closedSimplexBoundary K s, Z)) (x₀ : Z)
    (H : C(closedSimplexBoundary K s × I, Z))
    (hH0 : ∀ u, H (u, 0) = g_bdry u)
    (hH1 : ∀ u, H (u, 1) = x₀) :
    ∃ g : C(closedSimplex K s, Z),
      (∀ u (hu : u ∈ closedSimplexBoundary K s), g ⟨u, hu.1⟩ = g_bdry ⟨u, hu⟩) ∧
      (∀ w, g w = x₀ ∨ ∃ u : closedSimplexBoundary K s, ∃ t : I, g w = H (u, t)) := by
  classical
  have hsne : s.Nonempty := K.nonempty_of_mem hs
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by positivity
  let bary : A → ℝ := fun a ↦ if a ∈ s then 1 / (s.card : ℝ) else 0
  let coneFun : closedSimplexBoundary K s × I → closedSimplex K s := fun q ↦
    ⟨⟨fun a ↦ (1 - (q.2 : ℝ)) * q.1.1.1 a + (q.2 : ℝ) * bary a,
      fun a ↦ add_nonneg
        (mul_nonneg (sub_nonneg.2 q.2.2.2) (q.1.1.nonneg a))
        (mul_nonneg q.2.2.1 (by dsimp only [bary]; split_ifs <;> positivity)),
      ⟨s, hs, fun a ha ↦ by
        simp only [bary, ha, ↓reduceIte, mul_zero, add_zero]
        rw [q.1.2.1 a ha, mul_zero], by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hsum1 : ∑ a ∈ s, q.1.1.1 a = 1 :=
          q.1.1.sum_eq_one_of_supportSimplex_subset
            (mem_closedSimplex_iff_supportSimplex_subset.1 q.1.2.1)
        have hsum2 : ∑ a ∈ s, bary a = 1 := by
          trans ∑ _a ∈ s, (1 / (s.card : ℝ))
          · exact Finset.sum_congr rfl fun a ha ↦ by simp [bary, ha]
          · rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne']
        rw [hsum1, hsum2]; ring⟩⟩,
      fun a ha ↦ by
        change (1 - (q.2 : ℝ)) * q.1.1.1 a + (q.2 : ℝ) * bary a = 0
        simp only [bary, ha, ↓reduceIte, mul_zero, add_zero]
        rw [q.1.2.1 a ha, mul_zero]⟩
  have hcone_cont : Continuous coneFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun a ↦ ?_) _) _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      ((continuous_apply a).comp (continuous_subtype_val.comp continuous_fst))).add
      ((continuous_subtype_val.comp continuous_snd).mul continuous_const)
  have hcone_min (q : closedSimplexBoundary K s × I) :
      s.inf' hsne (fun a ↦ (coneFun q).1.1 a) = (q.2 : ℝ) / (s.card : ℝ) := by
    apply le_antisymm
    · obtain ⟨a₀, ha₀s, ha₀z⟩ := q.1.2.2
      calc s.inf' hsne (fun a ↦ (coneFun q).1.1 a)
          ≤ (coneFun q).1.1 a₀ := Finset.inf'_le _ ha₀s
        _ = (1 - (q.2 : ℝ)) * q.1.1.1 a₀ + (q.2 : ℝ) * bary a₀ := rfl
        _ = (q.2 : ℝ) / (s.card : ℝ) := by
            rw [ha₀z, mul_zero, zero_add]; simp only [bary, ha₀s, ↓reduceIte]; ring
    · rw [Finset.le_inf'_iff]
      intro a ha
      change (q.2 : ℝ) / (s.card : ℝ) ≤ (1 - (q.2 : ℝ)) * q.1.1.1 a + (q.2 : ℝ) * bary a
      have h1 : 0 ≤ (1 - (q.2 : ℝ)) * q.1.1.1 a :=
        mul_nonneg (sub_nonneg.2 q.2.2.2) (q.1.1.nonneg a)
      simp only [bary, ha, ↓reduceIte, mul_one_div]
      linarith
  have hcone_surj : Function.Surjective coneFun := by
    intro w
    let m : ℝ := s.inf' hsne (fun a ↦ w.1.1 a)
    have hm_nonneg : 0 ≤ m := (Finset.le_inf'_iff hsne _).2 fun a _ ↦ w.1.nonneg a
    have hm_le : (s.card : ℝ) * m ≤ 1 := by
      calc (s.card : ℝ) * m = ∑ _a ∈ s, m := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ s, w.1.1 a := Finset.sum_le_sum fun a ha ↦ Finset.inf'_le _ ha
        _ = 1 := w.1.sum_eq_one_of_supportSimplex_subset
            (mem_closedSimplex_iff_supportSimplex_subset.1 w.2)
    let t : I := ⟨(s.card : ℝ) * m, mul_nonneg hcard_pos.le hm_nonneg, hm_le⟩
    by_cases ht1 : (t : ℝ) = 1
    · obtain ⟨a₀, ha₀⟩ := hsne
      have hne_s : ∃ a₁ ∈ s, a₁ ≠ a₀ := by
        by_contra hall; push Not at hall
        have hsub : s ⊆ {a₀} := fun a ha ↦ Finset.mem_singleton.2 (hall a ha)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hle
        omega
      obtain ⟨a₁, ha₁s, ha₁ne⟩ := hne_s
      have ha₀_mem : {a₀} ∈ K.simplices := K.mem_vertices_of_mem hs ha₀
      let u₀ : closedSimplexBoundary K s :=
        ⟨vertexPoint K a₀ ha₀_mem,
          ⟨fun a ha ↦ by
              rw [vertexPoint_apply]; split_ifs with h; exact absurd (h ▸ ha₀) ha; rfl,
           ⟨a₁, ha₁s, by rw [vertexPoint_apply]; simp [ha₁ne]⟩⟩⟩
      refine ⟨(u₀, t), Subtype.ext (ext fun a ↦ ?_)⟩
      change (1 - (t : ℝ)) * u₀.1.1 a + (t : ℝ) * bary a = w.1.1 a
      rw [ht1, sub_self, zero_mul, zero_add, one_mul]
      by_cases ha : a ∈ s
      · simp only [bary, ha, ↓reduceIte]
        have hm_eq : m = 1 / (s.card : ℝ) := by
          have : (s.card : ℝ) * m = 1 := ht1
          field_simp [hcard_pos.ne'] at this ⊢; linarith
        have hge : ∀ b ∈ s, 1 / (s.card : ℝ) ≤ w.1.1 b := fun b hb ↦
          hm_eq ▸ Finset.inf'_le (fun c ↦ w.1.1 c) hb
        have hsum : ∑ b ∈ s, (w.1.1 b - 1 / (s.card : ℝ)) = 0 := by
          rw [Finset.sum_sub_distrib,
            w.1.sum_eq_one_of_supportSimplex_subset
              (mem_closedSimplex_iff_supportSimplex_subset.1 w.2),
            Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne', sub_self]
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun b hb ↦ sub_nonneg.2 (hge b hb))).1 hsum a ha
        linarith
      · simp only [bary, ha, ↓reduceIte]; exact (w.2 a ha).symm
    · have h1mt_pos : 0 < 1 - (t : ℝ) := lt_of_le_of_ne (sub_nonneg.2 t.2.2) (fun h ↦ ht1 (by linarith))
      obtain ⟨a_min, ha_min_s, ha_min_eq⟩ := Finset.exists_mem_eq_inf' hsne (fun a ↦ w.1.1 a)
      let u_fun : A → ℝ := fun a ↦ if a ∈ s then (w.1.1 a - m) / (1 - (t : ℝ)) else 0
      have hu_nonneg : ∀ a, 0 ≤ u_fun a := fun a ↦ by
        dsimp only [u_fun]; split_ifs with ha
        · exact div_nonneg (sub_nonneg.2 (Finset.inf'_le _ ha)) h1mt_pos.le
        · exact le_rfl
      have hu_sum : ∑ a ∈ s, u_fun a = 1 := by
        trans ∑ a ∈ s, (w.1.1 a - m) / (1 - (t : ℝ))
        · exact Finset.sum_congr rfl fun a ha ↦ by simp [u_fun, ha]
        · rw [← Finset.sum_div, Finset.sum_sub_distrib,
            w.1.sum_eq_one_of_supportSimplex_subset
              (mem_closedSimplex_iff_supportSimplex_subset.1 w.2),
            Finset.sum_const, nsmul_eq_mul]
          exact div_self h1mt_pos.ne'
      let u : closedSimplexBoundary K s :=
        ⟨⟨u_fun, hu_nonneg, ⟨s, hs, fun a ha ↦ by simp [u_fun, ha], hu_sum⟩⟩,
          ⟨fun a ha ↦ by simp [u_fun, ha],
           ⟨a_min, ha_min_s, by simp [u_fun, ha_min_s, ← ha_min_eq, m]⟩⟩⟩
      refine ⟨(u, t), Subtype.ext (ext fun a ↦ ?_)⟩
      change (1 - (t : ℝ)) * u_fun a + (t : ℝ) * bary a = w.1.1 a
      by_cases ha : a ∈ s
      · simp only [u_fun, bary, ha, ↓reduceIte]
        rw [mul_div_cancel₀ _ h1mt_pos.ne']
        change w.1.1 a - m + (s.card : ℝ) * m * (1 / (s.card : ℝ)) = w.1.1 a
        field_simp [hcard_pos.ne']; ring
      · simp only [u_fun, bary, ha, ↓reduceIte, mul_zero, add_zero]
        exact (w.2 a ha).symm
  have : CompactSpace (closedSimplexBoundary K s) :=
    isCompact_iff_compactSpace.1 (isCompact_closedSimplexBoundary K hs)
  have hquot : Topology.IsQuotientMap coneFun :=
    hcone_cont.isClosedMap.isQuotientMap hcone_cont hcone_surj
  have hcompat : ∀ q₁ q₂, coneFun q₁ = coneFun q₂ → H q₁ = H q₂ := by
    intro q₁ q₂ heq
    have ht : (q₁.2 : ℝ) = (q₂.2 : ℝ) := by
      have hm1 := hcone_min q₁
      have hm2 := hcone_min q₂
      rw [heq] at hm1
      have hdiv : (q₁.2 : ℝ) / (s.card : ℝ) = (q₂.2 : ℝ) / (s.card : ℝ) := hm1.symm.trans hm2
      exact (div_left_inj₀ hcard_pos.ne').1 hdiv
    have ht_eq : q₁.2 = q₂.2 := Subtype.ext ht
    by_cases h1 : (q₁.2 : ℝ) = 1
    · have hq1 : q₁.2 = 1 := Subtype.ext h1
      have hq2 : q₂.2 = 1 := ht_eq.symm.trans hq1
      rw [show q₁ = (q₁.1, 1) from Prod.ext rfl hq1,
          show q₂ = (q₂.1, 1) from Prod.ext rfl hq2, hH1, hH1]
    · have h1mt : 1 - (q₁.2 : ℝ) ≠ 0 := fun h ↦ h1 (by linarith)
      have hu : q₁.1 = q₂.1 := by
        apply Subtype.ext; apply ext; intro a
        have ha := congrArg (fun w : closedSimplex K s ↦ w.1.1 a) heq
        change (1 - (q₁.2 : ℝ)) * q₁.1.1.1 a + (q₁.2 : ℝ) * bary a =
          (1 - (q₂.2 : ℝ)) * q₂.1.1.1 a + (q₂.2 : ℝ) * bary a at ha
        rw [← ht] at ha
        exact mul_left_cancel₀ h1mt (add_right_cancel ha)
      exact congrArg H (Prod.ext hu ht_eq)
  let g_fun : closedSimplex K s → Z := fun w ↦ H (Classical.choose (hcone_surj w))
  have hg_comp : g_fun ∘ coneFun = H := by
    funext q
    exact hcompat _ q (Classical.choose_spec (hcone_surj (coneFun q)))
  have hg_cont : Continuous g_fun := by
    rw [hquot.continuous_iff, hg_comp]
    exact H.continuous
  refine ⟨⟨g_fun, hg_cont⟩, fun u hu ↦ ?_, fun w ↦ Or.inr ⟨(Classical.choose (hcone_surj w)).1,
    (Classical.choose (hcone_surj w)).2, rfl⟩⟩
  have hq0 : coneFun (⟨u, hu⟩, 0) = ⟨u, hu.1⟩ := by
    apply Subtype.ext; apply ext; intro a
    change (1 - ((0 : I) : ℝ)) * u.1 a + ((0 : I) : ℝ) * bary a = u.1 a
    simp
  calc g_fun ⟨u, hu.1⟩ = (g_fun ∘ coneFun) (⟨u, hu⟩, 0) := by simp [hq0]
    _ = H (⟨u, hu⟩, 0) := by rw [hg_comp]
    _ = g_bdry ⟨u, hu⟩ := hH0 ⟨u, hu⟩

/-! ### Section 4: Barycentric subdivision and mesh shrinkage -/

/-- The first barycentric subdivision `sd K` of a simplicial complex `K` on `A`: its vertices are
simplices of `K` (encoded in `Finset A`), and its simplices are nonempty chains under `⊆`. -/
def barycentricSubdivision (K : SimplicialComplex A) : SimplicialComplex (Finset A) where
  simplices := { c : Finset (Finset A) |
    c.Nonempty ∧ (∀ s ∈ c, s ∈ K.simplices) ∧ (∀ s ∈ c, ∀ t ∈ c, s ⊆ t ∨ t ⊆ s) }
  nonempty_of_mem hc := hc.1
  down_closed hc hsub hne :=
    ⟨hne, fun s hs ↦ hc.2.1 s (hsub hs), fun s hs t ht ↦ hc.2.2 s (hsub hs) t (hsub ht)⟩

theorem barycentricSubdivision_isFinite {K : SimplicialComplex A} (hK : K.IsFinite) :
    (barycentricSubdivision K).IsFinite := by
  refine (hK.toFinset.powerset.finite_toSet).subset fun c hc ↦ ?_
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro s hs
  exact hK.mem_toFinset.2 (hc.2.1 s hs)

theorem barycentricSubdivision_dim_le {K : SimplicialComplex A} {d : ℕ}
    (hdim : ∀ s ∈ K.simplices, s.card ≤ d + 1) :
    ∀ c ∈ (barycentricSubdivision K).simplices, c.card ≤ d + 1 := by
  classical
  intro c hc
  have hinj : Set.InjOn Finset.card (c : Set (Finset A)) := by
    intro s hs t ht hcard
    rcases hc.2.2 s hs t ht with hst | hts
    · exact Finset.eq_of_subset_of_card_le hst hcard.ge
    · exact (Finset.eq_of_subset_of_card_le hts hcard.le).symm
  have hsub : c.image Finset.card ⊆ Finset.Icc 1 (d + 1) := by
    intro n hn
    obtain ⟨s, hsc, rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_Icc.2 ⟨Finset.card_pos.2 (K.nonempty_of_mem (hc.2.1 s hsc)),
      hdim s (hc.2.1 s hsc)⟩
  calc c.card = (c.image Finset.card).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (d + 1)).card := Finset.card_le_card hsub
    _ = d + 1 := by simp

/-- The barycenter weights of a nonempty finset `s : Finset A`. -/
def barycenterWeight (s : Finset A) (a : A) : ℝ :=
  if a ∈ s then 1 / (s.card : ℝ) else 0

theorem barycenterWeight_nonneg (s : Finset A) (a : A) : 0 ≤ barycenterWeight s a := by
  dsimp only [barycenterWeight]; split_ifs <;> positivity

theorem sum_barycenterWeight {s : Finset A} (hs : s.Nonempty) :
    ∑ a ∈ s, barycenterWeight s a = 1 := by
  have hpos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hs
  trans ∑ _a ∈ s, (1 / (s.card : ℝ))
  · exact Finset.sum_congr rfl fun a ha ↦ by simp [barycenterWeight, ha]
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hpos.ne']

/-- The largest simplex in a nonempty chain `c ∈ (barycentricSubdivision K).simplices`. -/
def chainMax {K : SimplicialComplex A} {c : Finset (Finset A)}
    (hc : c ∈ (barycentricSubdivision K).simplices) : Finset A :=
  Classical.choose (Finset.exists_max_image c Finset.card hc.1)

theorem chainMax_mem {K : SimplicialComplex A} {c : Finset (Finset A)}
    (hc : c ∈ (barycentricSubdivision K).simplices) : chainMax hc ∈ c :=
  (Classical.choose_spec (Finset.exists_max_image c Finset.card hc.1)).1

theorem subset_chainMax {K : SimplicialComplex A} {c : Finset (Finset A)}
    (hc : c ∈ (barycentricSubdivision K).simplices) {s : Finset A} (hs : s ∈ c) :
    s ⊆ chainMax hc := by
  have hmax := (Classical.choose_spec (Finset.exists_max_image c Finset.card hc.1)).2 s hs
  rcases hc.2.2 s hs (chainMax hc) (chainMax_mem hc) with hsub | hsup
  · exact hsub
  · exact (Finset.eq_of_subset_of_card_le hsup hmax).symm.subset

/-- The canonical affine map `|sd K| → |K|` sending each vertex `s` to its barycenter. -/
def sdMap (K : SimplicialComplex A) (w : Realization (barycentricSubdivision K)) :
    Realization K :=
  let c := w.supportSimplex
  have hc : c ∈ (barycentricSubdivision K).simplices := w.supportSimplex_mem
  let s_max := chainMax hc
  ⟨fun a ↦ ∑ s ∈ c, w.1 s * barycenterWeight s a,
    fun a ↦ Finset.sum_nonneg fun s _ ↦ mul_nonneg (w.nonneg s) (barycenterWeight_nonneg s a),
    ⟨s_max, hc.2.1 s_max (chainMax_mem hc), fun a ha ↦ by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hnot : a ∉ s := fun has ↦ ha (subset_chainMax hc hs has)
      simp [barycenterWeight, hnot], by
      rw [Finset.sum_comm]
      trans ∑ s ∈ c, w.1 s * 1
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        have hsub : s ⊆ s_max := subset_chainMax hc hs
        have hsum_eq : ∑ a ∈ s_max, barycenterWeight s a = ∑ a ∈ s, barycenterWeight s a := by
          symm
          refine Finset.sum_subset hsub fun a _ ha ↦ by simp [barycenterWeight, ha]
        rw [hsum_eq]
        exact sum_barycenterWeight (K.nonempty_of_mem (hc.2.1 s hs))
      · simp only [mul_one]; exact w.sum_supportSimplex_eq_one⟩⟩

theorem sdMap_apply_eq_sum {K : SimplicialComplex A}
    (w : Realization (barycentricSubdivision K)) {c : Finset (Finset A)}
    (hw : w ∈ closedSimplex (barycentricSubdivision K) c) (a : A) :
    (sdMap K w).1 a = ∑ s ∈ c, w.1 s * barycenterWeight s a := by
  change ∑ s ∈ w.supportSimplex, w.1 s * barycenterWeight s a = _
  refine Finset.sum_subset (mem_closedSimplex_iff_supportSimplex_subset.1 hw) fun s _ hs ↦ ?_
  rw [w.eq_zero_of_notMem_supportSimplex hs, zero_mul]

theorem continuous_sdMap (K : SimplicialComplex A) (hLF : (barycentricSubdivision K).IsLocallyFinite) :
    Continuous (sdMap K) := by
  refine continuous_of_continuousOn_closedSimplex hLF (sdMap K) fun c _ ↦ ?_
  have hcont : Continuous (fun w : Realization (barycentricSubdivision K) ↦
      fun a : A ↦ ∑ s ∈ c, w.1 s * barycenterWeight s a) :=
    continuous_pi fun a ↦ continuous_finset_sum c fun s _ ↦
      (continuous_apply s).mul continuous_const
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.subtype_mk ?_ _
  have heq : (fun w : closedSimplex (barycentricSubdivision K) c ↦ (sdMap K w.1).1) =
      (fun w : Realization (barycentricSubdivision K) ↦
        fun a : A ↦ ∑ s ∈ c, w.1 s * barycenterWeight s a) ∘ Subtype.val := by
    funext w; funext a; exact sdMap_apply_eq_sum w.1 w.2 a
  change Continuous (fun w : closedSimplex (barycentricSubdivision K) c ↦ (sdMap K w.1).1)
  rw [heq]
  exact hcont.comp continuous_subtype_val

theorem sdMap_supportSimplex (K : SimplicialComplex A) (w : Realization (barycentricSubdivision K)) :
    (sdMap K w).supportSimplex = chainMax w.supportSimplex_mem := by
  have hc := w.supportSimplex_mem
  ext a; rw [mem_supportSimplex_iff]
  change (∑ s ∈ w.supportSimplex, w.1 s * barycenterWeight s a) ≠ 0 ↔ a ∈ chainMax hc
  constructor
  · intro hne
    by_contra hnot
    apply hne
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have : a ∉ s := fun has ↦ hnot (subset_chainMax hc hs has)
    simp [barycenterWeight, this]
  · intro ha
    have hpos : 0 < ∑ s ∈ w.supportSimplex, w.1 s * barycenterWeight s a := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (fun s _ ↦ mul_nonneg (w.nonneg s) (barycenterWeight_nonneg s a)) (chainMax_mem hc))
      have hwpos : 0 < w.1 (chainMax hc) := (w.supportSimplex_pos_iff _).1 (chainMax_mem hc)
      have hcard_pos : (0 : ℝ) < ((chainMax hc).card : ℝ) := by
        exact_mod_cast Finset.card_pos.2 (K.nonempty_of_mem (hc.2.1 _ (chainMax_mem hc)))
      simp only [barycenterWeight, ha, ↓reduceIte]
      positivity
    exact ne_of_gt hpos

theorem sdMap_bijective (K : SimplicialComplex A) : Function.Bijective (sdMap K) := by
  classical
  constructor
  · -- Injectivity: the support chain and weights are uniquely determined by the level sets of `sdMap w`.
    intro w₁ w₂ heq
    have hlevel : ∀ (w : Realization (barycentricSubdivision K)) (a : A),
        (sdMap K w).1 a = ∑ s ∈ w.supportSimplex.filter (fun s ↦ a ∈ s),
          w.1 s / (s.card : ℝ) := fun w a ↦ by
      change ∑ s ∈ w.supportSimplex, w.1 s * barycenterWeight s a = _
      rw [← Finset.sum_filter_add_sum_filter_not w.supportSimplex (fun s ↦ a ∈ s)]
      have h2 : ∑ s ∈ w.supportSimplex.filter (fun s ↦ a ∉ s),
          w.1 s * barycenterWeight s a = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by simp [barycenterWeight, (Finset.mem_filter.1 hs).2]
      rw [h2, add_zero]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp only [barycenterWeight, (Finset.mem_filter.1 hs).2, ↓reduceIte]; ring
    -- Show every nonempty upper level set `{a | u a ≥ r}` for `r > 0` equals a unique `s ∈ c`,
    -- and conversely every `s ∈ c` is `{a | u a ≥ min_{b ∈ s} u b}`.
    have hupper : ∀ (w : Realization (barycentricSubdivision K)) (s : Finset A)
        (hsc : s ∈ w.supportSimplex),
          let hsne := K.nonempty_of_mem (w.supportSimplex_mem.2.1 s hsc)
          let r := s.inf' hsne (fun a ↦ (sdMap K w).1 a)
          0 < r ∧ ∀ a : A, a ∈ s ↔ r ≤ (sdMap K w).1 a := by
      intro w s hsc
      have hc := w.supportSimplex_mem
      have hsne := K.nonempty_of_mem (hc.2.1 s hsc)
      -- For any `a ∈ s`, `sdMap w a = ∑_{t ∈ c, a ∈ t} w t / |t| ≥ ∑_{t ∈ c, s ⊆ t} w t / |t|`.
      -- Moreover, there exists `a₀ ∈ s` not in any strict subset `t ⊂ s` of `c` (otherwise
      -- `s = ⋃_{t ∈ c, t ⊂ s} t`, impossible since the strict subsets form a chain so their union is
      -- the largest strict subset!). For such `a₀`, `sdMap w a₀ = ∑_{t ∈ c, s ⊆ t} w t / |t|`.
      let c_sub := w.supportSimplex.filter (fun t ↦ t ⊂ s)
      have ha₀_ex : ∃ a₀ ∈ s, ∀ t ∈ w.supportSimplex, t ⊂ s → a₀ ∉ t := by
        by_cases hemp : c_sub.Nonempty
        · obtain ⟨t₀, ht₀m, ht₀max⟩ := Finset.exists_max_image c_sub Finset.card hemp
          have ht₀ss : t₀ ⊂ s := (Finset.mem_filter.1 ht₀m).2
          obtain ⟨a₀, ha₀s, ha₀nt⟩ := Finset.exists_of_ssubset ht₀ss
          refine ⟨a₀, ha₀s, fun t htc htss ha₀t ↦ ha₀nt ?_⟩
          have htm : t ∈ c_sub := Finset.mem_filter.2 ⟨htc, htss⟩
          rcases hc.2.2 t htc t₀ (Finset.mem_filter.1 ht₀m).1 with hsub | hsup
          · exact hsub ha₀t
          · exact (Finset.eq_of_subset_of_card_le hsup (ht₀max t htm)).symm.subset ha₀t
        · rw [Finset.not_nonempty_iff_eq_empty] at hemp
          obtain ⟨a₀, ha₀s⟩ := hsne
          exact ⟨a₀, ha₀s, fun t htc htss _ ↦ by
            have : t ∈ c_sub := Finset.mem_filter.2 ⟨htc, htss⟩
            rw [hemp] at this; exact Finset.notMem_empty t this⟩
      obtain ⟨a₀, ha₀s, ha₀_only⟩ := ha₀_ex
      let val : ℝ := ∑ t ∈ w.supportSimplex.filter (fun t ↦ s ⊆ t), w.1 t / (t.card : ℝ)
      have hval_pos : 0 < val := by
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum
          (fun t _ ↦ div_nonneg (w.nonneg t) (Nat.cast_nonneg _))
          (Finset.mem_filter.2 ⟨hsc, Subset.rfl⟩))
        have hwpos : 0 < w.1 s := (w.supportSimplex_pos_iff s).1 hsc
        have hcp : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hsne
        positivity
      have ha₀_eq : (sdMap K w).1 a₀ = val := by
        rw [hlevel w a₀]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext t; simp only [Finset.mem_filter, and_congr_right_iff]
        intro htc
        constructor
        · intro ha₀t
          rcases hc.2.2 s hsc t htc with hst | hts
          · exact hst
          · by_cases heq' : t = s
            · exact heq'.symm.subset
            · exact absurd ha₀t (ha₀_only t htc (Finset.ssubset_iff_subset_ne.2 ⟨hts, heq'⟩))
        · intro hst; exact hst ha₀s
      have hge_val : ∀ a ∈ s, val ≤ (sdMap K w).1 a := by
        intro a ha
        rw [hlevel w a]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_)
          fun t _ _ ↦ div_nonneg (w.nonneg t) (Nat.cast_nonneg _)
        obtain ⟨htc, hst⟩ := Finset.mem_filter.1 ht
        exact Finset.mem_filter.2 ⟨htc, hst ha⟩
      have hlt_val : ∀ a, a ∉ s → (sdMap K w).1 a < val := by
        intro a ha
        rw [hlevel w a]
        have hsub : w.supportSimplex.filter (fun t ↦ a ∈ t) ⊆
            (w.supportSimplex.filter (fun t ↦ s ⊆ t)).erase s := by
          intro t ht
          obtain ⟨htc, hat⟩ := Finset.mem_filter.1 ht
          refine Finset.mem_erase.2 ⟨fun heq' ↦ ha (heq' ▸ hat), Finset.mem_filter.2 ⟨htc, ?_⟩⟩
          rcases hc.2.2 s hsc t htc with hst | hts
          · exact hst
          · exact absurd (hts hat) ha
        have hs_mem : s ∈ w.supportSimplex.filter (fun t ↦ s ⊆ t) :=
          Finset.mem_filter.2 ⟨hsc, Subset.rfl⟩
        have hsum_split : val = w.1 s / (s.card : ℝ) +
            ∑ t ∈ (w.supportSimplex.filter (fun t ↦ s ⊆ t)).erase s, w.1 t / (t.card : ℝ) :=
          (Finset.add_sum_erase _ _ hs_mem).symm
        have hle : ∑ t ∈ w.supportSimplex.filter (fun t ↦ a ∈ t), w.1 t / (t.card : ℝ) ≤
            ∑ t ∈ (w.supportSimplex.filter (fun t ↦ s ⊆ t)).erase s, w.1 t / (t.card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun t _ _ ↦ div_nonneg (w.nonneg t) (Nat.cast_nonneg _)
        have hsp : 0 < w.1 s / (s.card : ℝ) := by
          have hwpos : 0 < w.1 s := (w.supportSimplex_pos_iff s).1 hsc
          have hcp : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hsne
          positivity
        linarith
      have hinf_eq : s.inf' hsne (fun a ↦ (sdMap K w).1 a) = val := by
        apply le_antisymm
        · exact (Finset.inf'_le (fun a ↦ (sdMap K w).1 a) ha₀s).trans ha₀_eq.le
        · exact (Finset.le_inf'_iff hsne _).2 hge_val
      refine ⟨hinf_eq.symm ▸ hval_pos, fun a ↦ ?_⟩
      rw [hinf_eq]
      exact ⟨hge_val a, fun hle ↦ by by_contra hnot; linarith [hlt_val a hnot]⟩
    -- Next: every `s ∈ w₁.supportSimplex` also belongs to `w₂.supportSimplex` (and symmetrically).
    have hsup_sub : ∀ (w w' : Realization (barycentricSubdivision K)),
        sdMap K w = sdMap K w' → w.supportSimplex ⊆ w'.supportSimplex := by
      intro w w' hww' s hsc
      obtain ⟨hr_pos, hr_iff⟩ := hupper w s hsc
      let hsne := K.nonempty_of_mem (w.supportSimplex_mem.2.1 s hsc)
      let r := s.inf' hsne (fun a ↦ (sdMap K w).1 a)
      -- Consider all `t ∈ w'.supportSimplex` whose minimum value of `sdMap w'` is `≥ r`...
      -- Actually: let `t` be the smallest `t ∈ w'.supportSimplex` containing `s`? Even better:
      -- pick `a₀ ∈ s` achieving `r = (sdMap K w).1 a₀ = (sdMap K w').1 a₀ > 0`.
      obtain ⟨a₀, ha₀s, ha₀r⟩ := Finset.exists_mem_eq_inf' hsne (fun a ↦ (sdMap K w).1 a)
      -- Let `t₀` be the SMALLEST simplex in `w'.supportSimplex` containing `a₀`!
      have ha₀_pos : 0 < (sdMap K w').1 a₀ := by rw [← hww', ← ha₀r]; exact hr_pos
      have hex_t : (w'.supportSimplex.filter (fun t ↦ a₀ ∈ t)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 := hlevel w' a₀
        rw [hemp, Finset.sum_empty] at h0
        linarith
      obtain ⟨t₀, ht₀m, ht₀min⟩ := Finset.exists_min_image _ Finset.card hex_t
      have ht₀c : t₀ ∈ w'.supportSimplex := (Finset.mem_filter.1 ht₀m).1
      have ha₀t₀ : a₀ ∈ t₀ := (Finset.mem_filter.1 ht₀m).2
      obtain ⟨_, ht₀_iff⟩ := hupper w' t₀ ht₀c
      -- Show `t₀.inf' (sdMap w') = (sdMap w') a₀ = r`!
      have ht₀_inf : t₀.inf' (K.nonempty_of_mem (w'.supportSimplex_mem.2.1 t₀ ht₀c))
          (fun a ↦ (sdMap K w').1 a) = r := by
        apply le_antisymm
        · exact (Finset.inf'_le (fun a ↦ (sdMap K w').1 a) ha₀t₀).trans
            (by rw [← hww']; exact ha₀r.symm.le)
        · rw [Finset.le_inf'_iff]
          intro b hbt₀
          have hr_eq : r = (sdMap K w').1 a₀ := ha₀r.trans (congrArg (fun u ↦ u.1 a₀) hww')
          rw [hr_eq, hlevel w' b, hlevel w' a₀]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_)
            fun t _ _ ↦ div_nonneg (w'.nonneg t) (Nat.cast_nonneg _)
          obtain ⟨htc, ha₀t⟩ := Finset.mem_filter.1 ht
          have hsub : t₀ ⊆ t := by
            rcases w'.supportSimplex_mem.2.2 t₀ ht₀c t htc with h1 | h2
            · exact h1
            · exact (Finset.eq_of_subset_of_card_le h2 (ht₀min t ht)).symm.subset
          exact Finset.mem_filter.2 ⟨htc, hsub hbt₀⟩
      have hst₀ : s = t₀ := by
        ext a
        have h1 : a ∈ s ↔ r ≤ (sdMap K w).1 a := hr_iff a
        have h2 : a ∈ t₀ ↔ r ≤ (sdMap K w').1 a := by simpa [ht₀_inf] using ht₀_iff a
        rw [h1, h2, hww']
      exact hst₀ ▸ ht₀c
    have hsupp_eq : w₁.supportSimplex = w₂.supportSimplex :=
      Finset.Subset.antisymm (hsup_sub w₁ w₂ heq) (hsup_sub w₂ w₁ heq.symm)
    -- Now induct on `s ∈ c` from largest to smallest to show `w₁ s = w₂ s`!
    have hsum_eq : ∀ s ∈ w₁.supportSimplex,
        ∑ t ∈ w₁.supportSimplex.filter (fun t ↦ s ⊆ t), w₁.1 t / (t.card : ℝ) =
        ∑ t ∈ w₁.supportSimplex.filter (fun t ↦ s ⊆ t), w₂.1 t / (t.card : ℝ) := by
      intro s hsc
      have hsne := K.nonempty_of_mem (w₁.supportSimplex_mem.2.1 s hsc)
      have hsc2 : s ∈ w₂.supportSimplex := hsupp_eq ▸ hsc
      -- Pick `a₀ ∈ s` not in any strict subset `t ⊂ s` in `c`.
      let c_sub := w₁.supportSimplex.filter (fun t ↦ t ⊂ s)
      have ha₀_ex : ∃ a₀ ∈ s, ∀ t ∈ w₁.supportSimplex, t ⊂ s → a₀ ∉ t := by
        by_cases hemp : c_sub.Nonempty
        · obtain ⟨t₀, ht₀m, ht₀max⟩ := Finset.exists_max_image c_sub Finset.card hemp
          obtain ⟨a₀, ha₀s, ha₀nt⟩ := Finset.exists_of_ssubset (Finset.mem_filter.1 ht₀m).2
          refine ⟨a₀, ha₀s, fun t htc htss ha₀t ↦ ha₀nt ?_⟩
          rcases w₁.supportSimplex_mem.2.2 t htc t₀ (Finset.mem_filter.1 ht₀m).1 with h1 | h2
          · exact h1 ha₀t
          · exact (Finset.eq_of_subset_of_card_le h2 (ht₀max t (Finset.mem_filter.2 ⟨htc, htss⟩))).symm.subset ha₀t
        · rw [Finset.not_nonempty_iff_eq_empty] at hemp
          obtain ⟨a₀, ha₀s⟩ := hsne
          exact ⟨a₀, ha₀s, fun t htc htss _ ↦ by
            have : t ∈ c_sub := Finset.mem_filter.2 ⟨htc, htss⟩
            rw [hemp] at this; exact Finset.notMem_empty t this⟩
      obtain ⟨a₀, ha₀s, ha₀_only⟩ := ha₀_ex
      have hfEq : w₁.supportSimplex.filter (fun t ↦ a₀ ∈ t) =
          w₁.supportSimplex.filter (fun t ↦ s ⊆ t) := by
        ext t; simp only [Finset.mem_filter, and_congr_right_iff]
        intro htc
        refine ⟨fun ha₀t ↦ ?_, fun hst ↦ hst ha₀s⟩
        rcases w₁.supportSimplex_mem.2.2 s hsc t htc with hst | hts
        · exact hst
        · by_cases heq' : t = s
          · exact heq'.symm.subset
          · exact absurd ha₀t (ha₀_only t htc (Finset.ssubset_iff_subset_ne.2 ⟨hts, heq'⟩))
      have h1 := hlevel w₁ a₀
      have h2 := hlevel w₂ a₀
      rw [heq] at h1
      rw [← hsupp_eq, hfEq] at h2
      rw [hfEq] at h1
      exact h1.symm.trans h2
    -- Prove `w₁ s = w₂ s` for all `s ∈ w₁.supportSimplex` by strong induction on
    -- `|(w₁.supportSimplex.filter (fun t ↦ s ⊆ t))|`.
    have hpt : ∀ n (s : Finset A), s ∈ w₁.supportSimplex →
        (w₁.supportSimplex.filter (fun t ↦ s ⊆ t)).card = n → w₁.1 s = w₂.1 s := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro s hsc hcard
        have hs_mem : s ∈ w₁.supportSimplex.filter (fun t ↦ s ⊆ t) :=
          Finset.mem_filter.2 ⟨hsc, Subset.rfl⟩
        have hsum := hsum_eq s hsc
        rw [← Finset.add_sum_erase _ _ hs_mem, ← Finset.add_sum_erase _ _ hs_mem] at hsum
        have hrest : ∑ t ∈ (w₁.supportSimplex.filter (fun t ↦ s ⊆ t)).erase s, w₁.1 t / (t.card : ℝ) =
            ∑ t ∈ (w₁.supportSimplex.filter (fun t ↦ s ⊆ t)).erase s, w₂.1 t / (t.card : ℝ) := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          obtain ⟨htne, htm⟩ := Finset.mem_erase.1 ht
          obtain ⟨htc, hst⟩ := Finset.mem_filter.1 htm
          have hsub : w₁.supportSimplex.filter (fun u ↦ t ⊆ u) ⊂
              w₁.supportSimplex.filter (fun u ↦ s ⊆ u) := by
            refine Finset.ssubset_iff_of_subset (fun u hu ↦ ?_) |>.2 ⟨s, hs_mem, ?_⟩
            · obtain ⟨huc, htu⟩ := Finset.mem_filter.1 hu
              exact Finset.mem_filter.2 ⟨huc, hst.trans htu⟩
            · intro hs_in
              exact htne (Finset.Subset.antisymm (Finset.mem_filter.1 hs_in).2 hst)
          have hlt : (w₁.supportSimplex.filter (fun u ↦ t ⊆ u)).card < n :=
            hcard ▸ Finset.card_lt_card hsub
          rw [ih _ hlt t htc rfl]
        have hdiv : w₁.1 s / (s.card : ℝ) = w₂.1 s / (s.card : ℝ) := by linarith
        have hcp : (s.card : ℝ) ≠ 0 := by
          exact_mod_cast (Finset.card_pos.2 (K.nonempty_of_mem (w₁.supportSimplex_mem.2.1 s hsc))).ne'
        exact (div_left_inj₀ hcp).1 hdiv
    apply ext; intro s
    by_cases hs : s ∈ w₁.supportSimplex
    · exact hpt _ s hs rfl
    · rw [w₁.eq_zero_of_notMem_supportSimplex hs,
          w₂.eq_zero_of_notMem_supportSimplex (hsupp_eq ▸ hs)]
  · -- Surjectivity: decompose `u ∈ |K|` into its decreasing chain of upper level sets.
    intro u
    let s₀ := u.supportSimplex
    let vals : Finset ℝ := s₀.image (fun a ↦ u.1 a)
    have hvals_ne : vals.Nonempty := u.supportSimplex_nonempty.image _
    -- For each `r ∈ vals`, define `level r := s₀.filter (fun a ↦ r ≤ u a)` and
    -- `prev r := (vals.filter (· < r)).max' ...` (or `0` if empty).
    let level (r : ℝ) : Finset A := s₀.filter (fun a ↦ r ≤ u.1 a)
    let prev (r : ℝ) : ℝ :=
      if h : (vals.filter (· < r)).Nonempty then (vals.filter (· < r)).max' h else 0
    have hprev_lt : ∀ r ∈ vals, prev r < r := fun r hr ↦ by
      dsimp only [prev]; split_ifs with h
      · exact (Finset.mem_filter.1 (Finset.max'_mem _ h)).2
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hr
        exact (u.supportSimplex_pos_iff a).1 ha
    have hprev_nonneg : ∀ r ∈ vals, 0 ≤ prev r := fun r _ ↦ by
      dsimp only [prev]; split_ifs with h
      · obtain ⟨a, ha, hval⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (Finset.max'_mem _ h)).1
        exact hval ▸ u.nonneg a
      · exact le_rfl
    have hlevel_ne : ∀ r ∈ vals, (level r).Nonempty := fun r hr ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hr
      exact ⟨a, Finset.mem_filter.2 ⟨ha, le_rfl⟩⟩
    have hlevel_mem : ∀ r ∈ vals, level r ∈ K.simplices := fun r hr ↦
      K.down_closed u.supportSimplex_mem (Finset.filter_subset _ _) (hlevel_ne r hr)
    have hlevel_inj : Set.InjOn level (vals : Set ℝ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.1 hr₁
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.1 hr₂
      have h1 : a₁ ∈ level (u.1 a₂) := heq ▸ Finset.mem_filter.2 ⟨ha₁, le_rfl⟩
      have h2 : a₂ ∈ level (u.1 a₁) := heq.symm ▸ Finset.mem_filter.2 ⟨ha₂, le_rfl⟩
      exact le_antisymm (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    let c : Finset (Finset A) := vals.image level
    have hc_mem : c ∈ (barycentricSubdivision K).simplices := by
      refine ⟨hvals_ne.image _, fun s hs ↦ ?_, fun s hs t ht ↦ ?_⟩
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hs
        exact hlevel_mem r hr
      · obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.1 hs
        obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.1 ht
        rcases le_total r₁ r₂ with h | h
        · right; intro a ha; exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha).1, h.trans (Finset.mem_filter.1 ha).2⟩
        · left; intro a ha; exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha).1, h.trans (Finset.mem_filter.1 ha).2⟩
    -- Telescoping sum lemma: for any `v ∈ vals`, `∑ r ∈ vals.filter (· ≤ v), (r - prev r) = v`.
    have htelescope : ∀ (n : ℕ) (v : ℝ), v ∈ vals → (vals.filter (· ≤ v)).card = n →
        ∑ r ∈ vals.filter (· ≤ v), (r - prev r) = v := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro v hv hcard
        have hv_mem : v ∈ vals.filter (· ≤ v) := Finset.mem_filter.2 ⟨hv, le_rfl⟩
        rw [← Finset.add_sum_erase _ _ hv_mem]
        have herase : (vals.filter (· ≤ v)).erase v = vals.filter (· < v) := by
          ext r; simp only [Finset.mem_erase, Finset.mem_filter]
          constructor
          · rintro ⟨hne, hr, hle⟩; exact ⟨hr, lt_of_le_of_ne hle hne⟩
          · rintro ⟨hr, hlt⟩; exact ⟨hlt.ne, hr, hlt.le⟩
        rw [herase]
        by_cases hlt_ne : (vals.filter (· < v)).Nonempty
        · let p := (vals.filter (· < v)).max' hlt_ne
          have hp_prev : prev v = p := by dsimp only [prev]; split_ifs; rfl
          have hp_mem : p ∈ vals := (Finset.mem_filter.1 (Finset.max'_mem _ hlt_ne)).1
          have hp_lt : p < v := (Finset.mem_filter.1 (Finset.max'_mem _ hlt_ne)).2
          have hfilter_eq : vals.filter (· < v) = vals.filter (· ≤ p) := by
            ext r; simp only [Finset.mem_filter, and_congr_right_iff]
            intro hr
            exact ⟨fun hlt ↦ Finset.le_max' _ r (Finset.mem_filter.2 ⟨hr, hlt⟩),
              fun hle ↦ lt_of_le_of_lt hle hp_lt⟩
          have hcard_lt : (vals.filter (· ≤ p)).card < n := by
            rw [← hfilter_eq, ← herase, ← hcard]
            exact Finset.card_erase_lt_of_mem hv_mem
          rw [hfilter_eq, ih _ hcard_lt p hp_mem rfl, hp_prev]; ring
        · rw [Finset.not_nonempty_iff_eq_empty] at hlt_ne
          have hp0 : prev v = 0 := by simp [prev, hlt_ne]
          rw [hlt_ne, Finset.sum_empty, hp0]; ring
    let w_fun : Finset A → ℝ := fun s ↦
      if h : ∃ r ∈ vals, level r = s then
        let r := Classical.choose h
        (s.card : ℝ) * (r - prev r)
      else 0
    have hw_val : ∀ r ∈ vals, w_fun (level r) = ((level r).card : ℝ) * (r - prev r) := by
      intro r hr
      have hex : ∃ r' ∈ vals, level r' = level r := ⟨r, hr, rfl⟩
      dsimp only [w_fun]; split_ifs
      have hr' := Classical.choose_spec hex
      have heq' : Classical.choose hex = r := hlevel_inj hr'.1 hr hr'.2
      rw [heq']
    have hw_nonneg : ∀ s, 0 ≤ w_fun s := fun s ↦ by
      dsimp only [w_fun]; split_ifs with h
      · have hr := Classical.choose_spec h
        exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (hprev_lt _ hr.1).le)
      · exact le_rfl
    have hw_zero : ∀ s ∉ c, w_fun s = 0 := fun s hs ↦ by
      dsimp only [w_fun]; split_ifs with h
      · obtain ⟨r, hr, rfl⟩ := h
        exact absurd (Finset.mem_image.2 ⟨r, hr, rfl⟩) hs
      · rfl
    have hsum_a : ∀ a : A, ∑ s ∈ c, w_fun s * barycenterWeight s a = u.1 a := by
      intro a
      rw [Finset.sum_image (fun r₁ hr₁ r₂ hr₂ h ↦ hlevel_inj hr₁ hr₂ h)]
      have hterm : ∀ r ∈ vals, w_fun (level r) * barycenterWeight (level r) a =
          if a ∈ level r then r - prev r else 0 := by
        intro r hr
        rw [hw_val r hr]
        dsimp only [barycenterWeight]
        have hcp : ((level r).card : ℝ) ≠ 0 := by
          exact_mod_cast (Finset.card_pos.2 (hlevel_ne r hr)).ne'
        split_ifs
        · field_simp [hcp]
        · ring
      rw [Finset.sum_congr rfl hterm]
      by_cases ha : a ∈ s₀
      · have hva : u.1 a ∈ vals := Finset.mem_image.2 ⟨a, ha, rfl⟩
        rw [← Finset.sum_filter]
        have hfilt : vals.filter (fun r ↦ a ∈ level r) = vals.filter (· ≤ u.1 a) := by
          ext r; simp [level, ha]
        rw [hfilt]
        exact htelescope _ (u.1 a) hva rfl
      · have hz : ∀ r ∈ vals, a ∉ level r := fun r _ hmem ↦ ha (Finset.mem_filter.1 hmem).1
        rw [Finset.sum_eq_zero fun r hr ↦ by simp [hz r hr]]
        exact (u.eq_zero_of_notMem_supportSimplex ha).symm
    have hw_sum : ∑ s ∈ c, w_fun s = 1 := by
      have h1 : ∑ s ∈ c, w_fun s = ∑ s ∈ c, ∑ a ∈ s₀, w_fun s * barycenterWeight s a := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hs
        rw [← Finset.mul_sum]
        have hsub : level r ⊆ s₀ := Finset.filter_subset _ _
        have hsum_eq : ∑ a ∈ s₀, barycenterWeight (level r) a =
            ∑ a ∈ level r, barycenterWeight (level r) a := by
          symm
          exact Finset.sum_subset hsub fun a _ ha ↦ by simp [barycenterWeight, ha]
        rw [hsum_eq, sum_barycenterWeight (hlevel_ne r hr), mul_one]
      rw [h1, Finset.sum_comm]
      simp_rw [hsum_a]
      exact u.sum_supportSimplex_eq_one
    let w : Realization (barycentricSubdivision K) :=
      ⟨w_fun, hw_nonneg, ⟨c, hc_mem, hw_zero, hw_sum⟩⟩
    refine ⟨w, ext fun a ↦ ?_⟩
    rw [sdMap_apply_eq_sum w (fun s hs ↦ hw_zero s hs) a]
    exact hsum_a a

/-- For a finite simplicial complex `K`, `sdMap K` is a homeomorphism `|sd K| ≃ₜ |K|`. -/
def sdHomeo {K : SimplicialComplex A} (hK : K.IsFinite) :
    Realization (barycentricSubdivision K) ≃ₜ Realization K :=
  haveI : CompactSpace (Realization (barycentricSubdivision K)) :=
    compactSpace_of_isFinite (barycentricSubdivision_isFinite hK)
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (sdMap K) (sdMap_bijective K))
    (continuous_sdMap K (barycentricSubdivision_isFinite hK).isLocallyFinite)

theorem sdMap_mem_subcomplexSet_iff {K K₀ : SimplicialComplex A}
    (w : Realization (barycentricSubdivision K)) :
    sdMap K w ∈ subcomplexSet K K₀ ↔ w ∈ subcomplexSet (barycentricSubdivision K) (barycentricSubdivision K₀) := by
  simp only [subcomplexSet, Set.mem_ofPred_eq, sdMap_supportSimplex]
  have hc := w.supportSimplex_mem
  constructor
  · intro hmax
    refine ⟨w.supportSimplex_nonempty, fun s hs ↦ ?_, hc.2.2⟩
    exact K₀.down_closed hmax (subset_chainMax hc hs) (K.nonempty_of_mem (hc.2.1 s hs))
  · intro hK₀
    exact hK₀.2.1 (chainMax hc) (chainMax_mem hc)

/-- Affine extension of a vertex map `f : A → M` to `|K|`. -/
def affineExt {M : Type*} [AddCommGroup M] [Module ℝ M] (K : SimplicialComplex A) (f : A → M)
    (w : Realization K) : M :=
  ∑ a ∈ w.supportSimplex, w.1 a • f a

theorem affineExt_eq_sum {M : Type*} [AddCommGroup M] [Module ℝ M] {K : SimplicialComplex A}
    (f : A → M) {w : Realization K} {s : Finset A} (hw : w ∈ closedSimplex K s) :
    affineExt K f w = ∑ a ∈ s, w.1 a • f a := by
  dsimp only [affineExt]
  refine Finset.sum_subset (mem_closedSimplex_iff_supportSimplex_subset.1 hw) fun a _ ha ↦ ?_
  rw [w.eq_zero_of_notMem_supportSimplex ha, zero_smul]

theorem affineExt_sdMap {M : Type*} [AddCommGroup M] [Module ℝ M] (K : SimplicialComplex A)
    (f : A → M) (w : Realization (barycentricSubdivision K)) :
    affineExt K f (sdMap K w) =
      affineExt (barycentricSubdivision K) (fun s ↦ (1 / (s.card : ℝ)) • ∑ a ∈ s, f a) w := by
  classical
  have hc := w.supportSimplex_mem
  have hmax_mem : sdMap K w ∈ closedSimplex K (chainMax hc) := by
    rw [mem_closedSimplex_iff_supportSimplex_subset, sdMap_supportSimplex]
  rw [affineExt_eq_sum f hmax_mem]
  dsimp only [affineExt]
  have h1 : ∀ a ∈ chainMax hc, (sdMap K w).1 a • f a =
      ∑ s ∈ w.supportSimplex, (w.1 s * barycenterWeight s a) • f a := fun a _ ↦ by
    rw [sdMap_apply_eq_sum w (mem_closedSimplex_iff_supportSimplex_subset.2 Subset.rfl) a,
      finset_sum_smul]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsub : s ⊆ chainMax hc := subset_chainMax hc hs
  rw [← Finset.sum_subset hsub (fun a _ ha ↦ by simp [barycenterWeight, ha])]
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  simp only [barycenterWeight, ha, ↓reduceIte, mul_smul]

/-- Key metric contraction of one barycentric subdivision: for any affine vertex map `f : A → M`
into a normed space `M` with simplex-vertex diameter `≤ R` on a complex of dimension `≤ d`,
the barycenter vertex map on `sd K` has simplex-vertex diameter `≤ (d / (d + 1)) * R`. -/
theorem barycenter_dist_le {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {K : SimplicialComplex A} {d : ℕ} (hdim : ∀ s ∈ K.simplices, s.card ≤ d + 1)
    (f : A → M) {R : ℝ} (hR : 0 ≤ R)
    (hmesh : ∀ s ∈ K.simplices, ∀ a ∈ s, ∀ b ∈ s, dist (f a) (f b) ≤ R) :
    ∀ c ∈ (barycentricSubdivision K).simplices, ∀ s ∈ c, ∀ t ∈ c,
      dist ((1 / (s.card : ℝ)) • ∑ a ∈ s, f a) ((1 / (t.card : ℝ)) • ∑ a ∈ t, f a) ≤
        ((d : ℝ) / ((d : ℝ) + 1)) * R := by
  classical
  have hstep : ∀ {s t : Finset A}, t ∈ K.simplices → s ⊆ t → s.Nonempty →
      dist ((1 / (s.card : ℝ)) • ∑ a ∈ s, f a) ((1 / (t.card : ℝ)) • ∑ a ∈ t, f a) ≤
        ((d : ℝ) / ((d : ℝ) + 1)) * R := by
    intro s t ht hst hsne
    have htne : t.Nonempty := hsne.mono hst
    have hs_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hsne
    have ht_pos : (0 : ℝ) < (t.card : ℝ) := by exact_mod_cast Finset.card_pos.2 htne
    let bs : M := (1 / (s.card : ℝ)) • ∑ a ∈ s, f a
    let bt : M := (1 / (t.card : ℝ)) • ∑ a ∈ t, f a
    have hdiff : bt - bs = (1 / (t.card : ℝ)) • ∑ a ∈ t \ s, (f a - bs) := by
      have h1 : ∑ a ∈ t, (f a - bs) = (∑ a ∈ t, f a) - (t.card : ℝ) • bs := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_real_smul]
      have h2 : ∑ a ∈ s, (f a - bs) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_real_smul]
        dsimp only [bs]
        rw [smul_smul, mul_one_div_cancel hs_pos.ne', one_smul, sub_self]
      have hsplit : ∑ a ∈ t, (f a - bs) = (∑ a ∈ s, (f a - bs)) + ∑ a ∈ t \ s, (f a - bs) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hst]
      rw [h2, zero_add] at hsplit
      rw [← hsplit, h1, smul_sub, smul_smul, one_div_mul_cancel ht_pos.ne', one_smul]
    have hpt : ∀ a ∈ t, ‖f a - bs‖ ≤ R := by
      intro a ha
      have hfa : f a - bs = (1 / (s.card : ℝ)) • ∑ b ∈ s, (f a - f b) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_real_smul, smul_sub,
          smul_smul, one_div_mul_cancel hs_pos.ne', one_smul]
      rw [hfa, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (1 / (s.card : ℝ)) * ‖∑ b ∈ s, (f a - f b)‖
          ≤ (1 / (s.card : ℝ)) * ∑ b ∈ s, ‖f a - f b‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (1 / (s.card : ℝ)) * ∑ _b ∈ s, R := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b hb ↦ ?_) (by positivity)
            rw [← dist_eq_norm]
            exact hmesh t ht a ha b (hst hb)
        _ = R := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hs_pos.ne', one_mul]
    rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hcard_le : (t.card : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdim t ht
    have hs_ge1 : (1 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hsne
    have hfrac : ((t \ s).card : ℝ) / (t.card : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 1) := by
      have hts_card : ((t \ s).card : ℝ) = (t.card : ℝ) - (s.card : ℝ) := by
        have hnat := Finset.card_sdiff_of_subset hst
        have hle : s.card ≤ t.card := Finset.card_le_card hst
        rw [hnat, Nat.cast_sub hle]
      rw [hts_card, sub_div, div_self ht_pos.ne']
      have h1 : (1 : ℝ) / ((d : ℝ) + 1) ≤ (s.card : ℝ) / (t.card : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) ht_pos]; nlinarith
      have h2 : (d : ℝ) / ((d : ℝ) + 1) = 1 - 1 / ((d : ℝ) + 1) := by
        field_simp [(by positivity : (d : ℝ) + 1 ≠ 0)]; ring
      linarith
    calc (1 / (t.card : ℝ)) * ‖∑ a ∈ t \ s, (f a - bs)‖
        ≤ (1 / (t.card : ℝ)) * ∑ a ∈ t \ s, ‖f a - bs‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (t.card : ℝ)) * ∑ _a ∈ t \ s, R :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha ↦ hpt a (Finset.mem_sdiff.1 ha).1)
            (by positivity)
      _ = (((t \ s).card : ℝ) / (t.card : ℝ)) * R := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((d : ℝ) / ((d : ℝ) + 1)) * R := mul_le_mul_of_nonneg_right hfrac hR
  intro c hc s hs t ht
  rcases hc.2.2 s hs t ht with hst | hts
  · exact hstep (hc.2.1 t ht) hst (K.nonempty_of_mem (hc.2.1 s hs))
  · rw [dist_comm]
    exact hstep (hc.2.1 s hs) hts (K.nonempty_of_mem (hc.2.1 t ht))

/-- Points inside a closed simplex of an affine map lie within the vertex diameter of each other. -/
theorem dist_affineExt_le_of_mesh {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {K : SimplicialComplex A} (f : A → M) {R : ℝ}
    {s : Finset A} (hmesh : ∀ a ∈ s, ∀ b ∈ s, dist (f a) (f b) ≤ R)
    {w₁ w₂ : Realization K} (hw₁ : w₁ ∈ closedSimplex K s) (hw₂ : w₂ ∈ closedSimplex K s) :
    dist (affineExt K f w₁) (affineExt K f w₂) ≤ R := by
  rw [affineExt_eq_sum f hw₁, affineExt_eq_sum f hw₂, dist_eq_norm]
  have hsum1 : ∑ a ∈ s, w₁.1 a = 1 :=
    w₁.sum_eq_one_of_supportSimplex_subset (mem_closedSimplex_iff_supportSimplex_subset.1 hw₁)
  have hsum2 : ∑ b ∈ s, w₂.1 b = 1 :=
    w₂.sum_eq_one_of_supportSimplex_subset (mem_closedSimplex_iff_supportSimplex_subset.1 hw₂)
  have hdiff : (∑ a ∈ s, w₁.1 a • f a) - (∑ b ∈ s, w₂.1 b • f b) =
      ∑ a ∈ s, ∑ b ∈ s, (w₁.1 a * w₂.1 b) • (f a - f b) := by
    have hL : ∑ a ∈ s, w₁.1 a • f a = ∑ a ∈ s, ∑ b ∈ s, (w₁.1 a * w₂.1 b) • f a := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← finset_sum_smul, ← Finset.mul_sum, hsum2, mul_one]
    have hR' : ∑ b ∈ s, w₂.1 b • f b = ∑ a ∈ s, ∑ b ∈ s, (w₁.1 a * w₂.1 b) • f b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← finset_sum_smul, ← Finset.sum_mul, hsum1, one_mul]
    rw [hL, hR', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ (smul_sub _ _ _).symm
  rw [hdiff]
  calc ‖∑ a ∈ s, ∑ b ∈ s, (w₁.1 a * w₂.1 b) • (f a - f b)‖
      ≤ ∑ a ∈ s, ‖∑ b ∈ s, (w₁.1 a * w₂.1 b) • (f a - f b)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ s, ∑ b ∈ s, ‖(w₁.1 a * w₂.1 b) • (f a - f b)‖ :=
        Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _
    _ ≤ ∑ a ∈ s, ∑ b ∈ s, (w₁.1 a * w₂.1 b) * R := by
        refine Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (w₁.nonneg a) (w₂.nonneg b)), ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (hmesh a ha b hb) (mul_nonneg (w₁.nonneg a) (w₂.nonneg b))
    _ = R := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hsum2, mul_one]
        rw [hsum1, one_mul]

/-- **Iterated barycentric subdivision with arbitrarily small coordinate mesh.**
Given a finite simplicial complex `K` of dimension `≤ d`, a subcomplex `K₀ ≤ K`, and `ε > 0`,
there exist a finite simplicial complex `K'` on a type `B : Type u` of dimension `≤ d`, a
subcomplex `K₀' ≤ K'`, and a homeomorphism `e : |K'| ≃ₜ |K|` preserving `K₀` such that any two
points in the same closed simplex of `K'` differ by `< ε` in every coordinate of `A`. -/
theorem exists_subdivision_with_small_mesh {K K₀ : SimplicialComplex A}
    (hK : K.IsFinite) (hsub : K₀.simplices ⊆ K.simplices) {d : ℕ}
    (hdim : ∀ s ∈ K.simplices, s.card ≤ d + 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : Type u) (K' K₀' : SimplicialComplex B) (e : Realization K' ≃ₜ Realization K),
      K'.IsFinite ∧ K₀'.simplices ⊆ K'.simplices ∧
      (∀ s ∈ K'.simplices, s.card ≤ d + 1) ∧
      (∀ w, e w ∈ subcomplexSet K K₀ ↔ w ∈ subcomplexSet K' K₀') ∧
      (∀ tau ∈ K'.simplices, ∀ w₁ ∈ closedSimplex K' tau, ∀ w₂ ∈ closedSimplex K' tau,
        ∀ a : A, |(e w₁).1 a - (e w₂).1 a| < ε) := by
  classical
  let V : Finset A := (K.vertices_finite_of_isFinite hK).toFinset
  let f₀ : A → (V → ℝ) := fun a v ↦ if v.1 = a then 1 else 0
  have haff₀ : ∀ (w : Realization K) (v : V), (affineExt K f₀ w) v = w.1 v.1 := by
    intro w v
    dsimp only [affineExt]
    rw [Finset.sum_apply]
    by_cases hv : v.1 ∈ w.supportSimplex
    · rw [Finset.sum_eq_single v.1]
      · simp [f₀]
      · intro a _ hne; simp [f₀, hne.symm]
      · intro hnot; exact absurd hv hnot
    · rw [w.eq_zero_of_notMem_supportSimplex hv]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hne : v.1 ≠ a := fun h ↦ hv (h ▸ ha)
      simp [f₀, hne]
  have hiter : ∀ m : ℕ, ∃ (B : Type u) (K' K₀' : SimplicialComplex B)
      (e : Realization K' ≃ₜ Realization K) (f' : B → (V → ℝ)),
      K'.IsFinite ∧ K₀'.simplices ⊆ K'.simplices ∧
      (∀ s ∈ K'.simplices, s.card ≤ d + 1) ∧
      (∀ w, e w ∈ subcomplexSet K K₀ ↔ w ∈ subcomplexSet K' K₀') ∧
      (∀ w v, (e w).1 v.1 = (affineExt K' f' w) v) ∧
      (∀ tau ∈ K'.simplices, ∀ b₁ ∈ tau, ∀ b₂ ∈ tau,
        dist (f' b₁) (f' b₂) ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ m * 1) := by
    intro m
    induction m with
    | zero =>
      refine ⟨A, K, K₀, Homeomorph.refl _, f₀, hK, hsub, hdim, fun _ ↦ Iff.rfl,
        fun w v ↦ (haff₀ w v).symm, fun tau _ a _ b _ ↦ ?_⟩
      simp only [pow_zero, one_mul, dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun v ↦ ?_
      simp only [Pi.sub_apply, Real.norm_eq_abs, f₀]
      split_ifs <;> norm_num
    | succ m ih =>
      obtain ⟨B, K', K₀', e, f', hK'fin, hsub', hdim', hK₀', haff', hmesh'⟩ := ih
      let f'' : Finset B → (V → ℝ) := fun s ↦ (1 / (s.card : ℝ)) • ∑ b ∈ s, f' b
      refine ⟨Finset B, barycentricSubdivision K', barycentricSubdivision K₀',
        (sdHomeo hK'fin).trans e, f'', barycentricSubdivision_isFinite hK'fin,
        fun c hc ↦ ⟨hc.1, fun s hs ↦ hsub' (hc.2.1 s hs), hc.2.2⟩,
        barycentricSubdivision_dim_le hdim',
        fun w ↦ (hK₀' (sdMap K' w)).trans (sdMap_mem_subcomplexSet_iff w),
        fun w v ↦ ?_, fun c hc s hs t ht ↦ ?_⟩
      · change (e (sdMap K' w)).1 v.1 = _
        rw [haff' (sdMap K' w) v, affineExt_sdMap]
      · have hR : 0 ≤ ((d : ℝ) / ((d : ℝ) + 1)) ^ m * 1 := by positivity
        have hcon := barycenter_dist_le hdim' f' hR hmesh' c hc s hs t ht
        calc dist (f'' s) (f'' t)
            ≤ ((d : ℝ) / ((d : ℝ) + 1)) * (((d : ℝ) / ((d : ℝ) + 1)) ^ m * 1) := hcon
          _ = ((d : ℝ) / ((d : ℝ) + 1)) ^ (m + 1) * 1 := by ring
  have hratio_lt : ((d : ℝ) / ((d : ℝ) + 1)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hratio_lt
  obtain ⟨B, K', K₀', e, f', hK'fin, hsub', hdim', hK₀', haff', hmesh'⟩ := hiter m
  refine ⟨B, K', K₀', e, hK'fin, hsub', hdim', hK₀', fun tau htau w₁ hw₁ w₂ hw₂ a ↦ ?_⟩
  by_cases ha : a ∈ V
  · have hdist := dist_affineExt_le_of_mesh f' (hmesh' tau htau) hw₁ hw₂
    have hcoord : |(e w₁).1 a - (e w₂).1 a| ≤
        dist (affineExt K' f' w₁) (affineExt K' f' w₂) := by
      rw [haff' w₁ ⟨a, ha⟩, haff' w₂ ⟨a, ha⟩, dist_eq_norm]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (affineExt K' f' w₁ - affineExt K' f' w₂) ⟨a, ha⟩
    linarith [mul_one (((d : ℝ) / ((d : ℝ) + 1)) ^ m)]
  · have hnotV : a ∉ K.vertices := fun hv ↦ ha ((K.vertices_finite_of_isFinite hK).mem_toFinset.2 hv)
    have hz1 : (e w₁).1 a = 0 := (e w₁).eq_zero_of_notMem_supportSimplex
      fun h ↦ hnotV (K.mem_vertices_of_mem (e w₁).supportSimplex_mem h)
    have hz2 : (e w₂).1 a = 0 := (e w₂).eq_zero_of_notMem_supportSimplex
      fun h ↦ hnotV (K.mem_vertices_of_mem (e w₂).supportSimplex_mem h)
    rw [hz1, hz2, sub_self, abs_zero]; exact hε

/-! ### Section 5: Prism triangulation of `|L| × I` -/

section PrismComplex

variable {B : Type u} [LinearOrder B]

/-- The product partial order on `B × Bool` where `(b₁, c₁) ≤ (b₂, c₂)` iff `b₁ ≤ b₂` and
`c₁ = false ∨ c₂ = true`. -/
@[expose] def prismLe (p q : B × Bool) : Prop :=
  p.1 ≤ q.1 ∧ (p.2 = false ∨ q.2 = true)

/-- The prism triangulation of `|L| × I` for a simplicial complex `L` on a linearly ordered vertex
set `B`. Simplices are nonempty chains in `B × Bool` whose `B`-projection is a simplex of `L`. -/
@[expose] def prismComplex (L : SimplicialComplex B) : SimplicialComplex (B × Bool) where
  simplices := { s : Finset (B × Bool) |
    s.Nonempty ∧ s.image Prod.fst ∈ L.simplices ∧
    ∀ p ∈ s, ∀ q ∈ s, prismLe p q ∨ prismLe q p }
  nonempty_of_mem hs := hs.1
  down_closed hs hts ht :=
    ⟨ht, L.down_closed hs.2.1 (Finset.image_subset_image hts) (ht.image Prod.fst),
      fun p hp q hq ↦ hs.2.2 p (hts hp) q (hts hq)⟩

theorem prismComplex_isLocallyFinite {L : SimplicialComplex B} (hLF : L.IsLocallyFinite) :
    (prismComplex L).IsLocallyFinite := by
  classical
  intro v
  let S_B : Finset (Finset B) := (hLF v.1).toFinset
  let allSubs : Finset (Finset (B × Bool)) :=
    S_B.biUnion fun τ ↦ (τ ×ˢ ({false, true} : Finset Bool)).powerset
  refine allSubs.finite_toSet.subset fun s ⟨hs, hvs⟩ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_biUnion]
  refine ⟨s.image Prod.fst, (hLF v.1).mem_toFinset.2
    ⟨hs.2.1, Finset.mem_image.2 ⟨v, hvs, rfl⟩⟩, ?_⟩
  rw [Finset.mem_powerset]
  intro p hp
  refine Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨p, hp, rfl⟩, ?_⟩
  cases p.2 <;> simp

/-- The boundary subcomplex `(L × {0}) ∪ (L × {1})` of `prismComplex L`. -/
@[expose] def prismBoundary (L : SimplicialComplex B) : SimplicialComplex (B × Bool) where
  simplices := { s ∈ (prismComplex L).simplices |
    (∀ p ∈ s, p.2 = false) ∨ (∀ p ∈ s, p.2 = true) }
  nonempty_of_mem hs := (prismComplex L).nonempty_of_mem hs.1
  down_closed hs hts ht :=
    ⟨(prismComplex L).down_closed hs.1 hts ht,
      hs.2.imp (fun h p hp ↦ h p (hts hp)) (fun h p hp ↦ h p (hts hp))⟩

theorem prismBoundary_sub (L : SimplicialComplex B) :
    (prismBoundary L).simplices ⊆ (prismComplex L).simplices :=
  fun _ hs ↦ hs.1

/-- Canonical projection `|prism L| → |L| × I`. -/
def prismToProd (L : SimplicialComplex B) (hLF : L.IsLocallyFinite) :
    C(Realization (prismComplex L), Realization L × I) := by
  classical
  let toL (w : Realization (prismComplex L)) : Realization L :=
    ⟨fun b ↦ w.1 (b, false) + w.1 (b, true),
      fun b ↦ add_nonneg (w.nonneg _) (w.nonneg _),
      ⟨w.supportSimplex.image Prod.fst, w.supportSimplex_mem.2.1,
        fun b hb ↦ by
          have h0 : (b, false) ∉ w.supportSimplex := fun h ↦ hb (Finset.mem_image.2 ⟨_, h, rfl⟩)
          have h1 : (b, true) ∉ w.supportSimplex := fun h ↦ hb (Finset.mem_image.2 ⟨_, h, rfl⟩)
          change w.1 (b, false) + w.1 (b, true) = 0
          rw [w.eq_zero_of_notMem_supportSimplex h0, w.eq_zero_of_notMem_supportSimplex h1, add_zero],
        by
          let τ := w.supportSimplex.image Prod.fst
          have hsub : w.supportSimplex ⊆ τ ×ˢ ({false, true} : Finset Bool) := fun p hp ↦
            Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨p, hp, rfl⟩, by cases p.2 <;> simp⟩
          calc ∑ b ∈ τ, (w.1 (b, false) + w.1 (b, true))
              = ∑ p ∈ τ ×ˢ ({false, true} : Finset Bool), w.1 p := by
                rw [Finset.sum_product]
                refine Finset.sum_congr rfl fun b _ ↦ by simp
            _ = 1 := w.sum_eq_one_of_supportSimplex_subset hsub⟩⟩
  let toI (w : Realization (prismComplex L)) : I :=
    ⟨∑ p ∈ w.supportSimplex.filter (fun p ↦ p.2 = true), w.1 p,
      Finset.sum_nonneg fun p _ ↦ w.nonneg p,
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun p _ _ ↦ w.nonneg p).trans w.sum_supportSimplex_eq_one.le⟩
  refine ⟨fun w ↦ (toL w, toI w), Continuous.prodMk ?_ ?_⟩
  · refine Continuous.subtype_mk (continuous_pi fun b ↦ ?_) _
    exact (continuous_apply (b, false)).add (continuous_apply (b, true))
  · refine continuous_of_continuousOn_closedSimplex (prismComplex_isLocallyFinite hLF) toI
      fun s _ ↦ ?_
    have hcont : Continuous (fun w : Realization (prismComplex L) ↦
        ∑ p ∈ s.filter (fun p ↦ p.2 = true), w.1 p) :=
      continuous_finset_sum _ fun p _ ↦ continuous_apply p
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    have heq2 : (fun w : closedSimplex (prismComplex L) s ↦ (toI w.1 : ℝ)) =
        (fun w : Realization (prismComplex L) ↦
          ∑ p ∈ s.filter (fun p ↦ p.2 = true), w.1 p) ∘ Subtype.val := by
      funext w
      change ∑ p ∈ w.1.supportSimplex.filter (fun p ↦ p.2 = true), w.1.1 p =
        ∑ p ∈ s.filter (fun p ↦ p.2 = true), w.1.1 p
      refine Finset.sum_subset
        (Finset.filter_subset_filter _ (mem_closedSimplex_iff_supportSimplex_subset.1 w.2))
        fun p hp hnot ↦ ?_
      have htrue := (Finset.mem_filter.1 hp).2
      have hns : p ∉ w.1.supportSimplex := fun h ↦ hnot (Finset.mem_filter.2 ⟨h, htrue⟩)
      exact w.1.eq_zero_of_notMem_supportSimplex hns
    change Continuous (fun w : closedSimplex (prismComplex L) s ↦ (toI w.1 : ℝ))
    rw [heq2]
    exact hcont.comp continuous_subtype_val

theorem prismToProd_fst_apply {L : SimplicialComplex B} (hLF : L.IsLocallyFinite)
    (w : Realization (prismComplex L)) (b : B) :
    ((prismToProd L hLF w).1).1 b = w.1 (b, false) + w.1 (b, true) := by
  rfl

theorem prismToProd_snd {L : SimplicialComplex B} (hLF : L.IsLocallyFinite)
    (w : Realization (prismComplex L)) :
    ((prismToProd L hLF w).2 : ℝ) = ∑ p ∈ w.supportSimplex.filter (fun p ↦ p.2 = true), w.1 p := by
  rfl

/-- Helper identity for partitioning `[0, 1]` by a finite list of nonnegative weights summing to `1`:
cutting `[0, 1]` at `t ∈ [0, 1]` gives block overlaps summing to `t`. -/
private theorem sum_cut_interval {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (u : ι → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ ∑ i ∈ s, u i) :
    ∑ i ∈ s, max 0 (min (u i) (t - ∑ j ∈ s.filter (fun j ↦ i < j), u j)) = t := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hs : s.Nonempty
    · let a := s.min' hs
      have ha : a ∈ s := Finset.min'_mem s hs
      let s' := s.erase a
      have hsum_split : ∑ i ∈ s, u i = u a + ∑ i ∈ s', u i := (Finset.add_sum_erase s u ha).symm
      have hfilt_a : s.filter (fun j ↦ a < j) = s' := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, s']
        refine ⟨fun ⟨hj, hlt⟩ ↦ ⟨hlt.ne', hj⟩, fun ⟨hne, hj⟩ ↦
          ⟨hj, lt_of_le_of_ne (Finset.min'_le s j hj) hne.symm⟩⟩
      have hfilt_other : ∀ i ∈ s', s.filter (fun j ↦ i < j) = s'.filter (fun j ↦ i < j) := by
        intro i hi; ext j; simp only [Finset.mem_filter, Finset.mem_erase, s']
        refine ⟨fun ⟨hj, hlt⟩ ↦ ⟨⟨?_, hj⟩, hlt⟩, fun ⟨⟨_, hj⟩, hlt⟩ ↦ ⟨hj, hlt⟩⟩
        intro hja; subst hja
        exact not_lt_of_ge (Finset.min'_le s i (Finset.mem_of_mem_erase hi)) hlt
      let S' : ℝ := ∑ j ∈ s', u j
      have hS'_nn : 0 ≤ S' := Finset.sum_nonneg fun j hj ↦ hu j (Finset.mem_of_mem_erase hj)
      rw [← Finset.add_sum_erase _ _ ha, hfilt_a]
      have hrest : ∑ i ∈ s', max 0 (min (u i) (t - ∑ j ∈ s.filter (fun j ↦ i < j), u j)) =
          ∑ i ∈ s', max 0 (min (u i) (t - ∑ j ∈ s'.filter (fun j ↦ i < j), u j)) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hfilt_other i hi]
      rw [hrest]
      by_cases hle : t ≤ S'
      · have ha0 : max 0 (min (u a) (t - S')) = 0 :=
          max_eq_left (le_trans (min_le_right _ _) (by linarith))
        rw [ha0, zero_add]
        exact ih s' (Finset.erase_ssubset ha) (fun i hi ↦ hu i (Finset.mem_of_mem_erase hi)) hle
      · push Not at hle
        have ha_val : max 0 (min (u a) (t - S')) = t - S' := by
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        have hrest_full : ∑ i ∈ s', max 0 (min (u i) (t - ∑ j ∈ s'.filter (fun j ↦ i < j), u j)) =
            ∑ i ∈ s', u i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hsub : s'.filter (fun j ↦ i < j) ⊆ s'.erase i := fun j hj ↦
            Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hj).2.ne', (Finset.mem_filter.1 hj).1⟩
          have hle_sum : u i + ∑ j ∈ s'.filter (fun j ↦ i < j), u j ≤ S' := by
            have := Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun j hj _ ↦ hu j (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
            linarith [Finset.add_sum_erase s' u hi]
          rw [min_eq_left (by linarith), max_eq_right (hu i (Finset.mem_of_mem_erase hi))]
        rw [ha_val, hrest_full]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs; simp at ht1 ⊢; linarith

/-- Explicit piecewise-linear inverse `|L| × I → |prism L|` to `prismToProd L`. -/
def prodToPrism (L : SimplicialComplex B) (hLF : L.IsLocallyFinite) :
    C(Realization L × I, Realization (prismComplex L)) := by
  classical
  let tailSum (u : Realization L) (b : B) : ℝ :=
    ∑ b' ∈ u.supportSimplex.filter (fun b' ↦ b < b'), u.1 b'
  let topW (u : Realization L) (t : I) (b : B) : ℝ :=
    max 0 (min (u.1 b) ((t : ℝ) - tailSum u b))
  let botW (u : Realization L) (t : I) (b : B) : ℝ :=
    u.1 b - topW u t b
  have htop_nn (u : Realization L) (t : I) (b : B) : 0 ≤ topW u t b := le_max_left _ _
  have htop_le (u : Realization L) (t : I) (b : B) : topW u t b ≤ u.1 b :=
    max_le (u.nonneg b) (min_le_left _ _)
  have hbot_nn (u : Realization L) (t : I) (b : B) : 0 ≤ botW u t b :=
    sub_nonneg.2 (htop_le u t b)
  let mkFun (q : Realization L × I) : B × Bool → ℝ :=
    fun p ↦ if p.2 then topW q.1 q.2 p.1 else botW q.1 q.2 p.1
  have hmk_nn (q : Realization L × I) (p : B × Bool) : 0 ≤ mkFun q p := by
    dsimp only [mkFun]; split_ifs
    · exact htop_nn q.1 q.2 p.1
    · exact hbot_nn q.1 q.2 p.1
  have hmk_mem (q : Realization L × I) :
      ∃ s ∈ (prismComplex L).simplices, (∀ p ∉ s, mkFun q p = 0) ∧ ∑ p ∈ s, mkFun q p = 1 := by
    let τ := q.1.supportSimplex
    let s := (τ ×ˢ ({false, true} : Finset Bool)).filter (fun p ↦ mkFun q p ≠ 0)
    have hzero : ∀ p ∉ s, mkFun q p = 0 := by
      intro p hp
      by_contra hne
      apply hp; refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, hne⟩
      · by_contra hnot
        have hu0 : q.1.1 p.1 = 0 := q.1.eq_zero_of_notMem_supportSimplex hnot
        have ht0 : topW q.1 q.2 p.1 = 0 := le_antisymm (hu0 ▸ htop_le q.1 q.2 p.1) (htop_nn _ _ _)
        have hb0 : botW q.1 q.2 p.1 = 0 := by simp [botW, hu0, ht0]
        dsimp only [mkFun] at hne; split_ifs at hne <;> exact hne (by assumption)
      · cases p.2 <;> simp
    have hsum : ∑ p ∈ s, mkFun q p = 1 := by
      have h1 : ∑ p ∈ τ ×ˢ ({false, true} : Finset Bool), mkFun q p =
          ∑ p ∈ s, mkFun q p := by
        symm
        exact Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ hzero p hp
      rw [← h1, Finset.sum_product]
      trans ∑ b ∈ τ, q.1.1 b
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp [mkFun, botW]
      · exact q.1.sum_supportSimplex_eq_one
    have hsne : s.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hsum; exact zero_ne_one hsum
    have himg : s.image Prod.fst ∈ L.simplices := by
      refine L.down_closed q.1.supportSimplex_mem (fun b hb ↦ ?_) (hsne.image Prod.fst)
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hb
      exact (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1
    have hchain : ∀ p ∈ s, ∀ r ∈ s, prismLe p r ∨ prismLe r p := by
      intro p hp r hr
      have hp_pos : 0 < mkFun q p := lt_of_le_of_ne (hmk_nn q p) (Finset.mem_filter.1 hp).2.symm
      have hr_pos : 0 < mkFun q r := lt_of_le_of_ne (hmk_nn q r) (Finset.mem_filter.1 hr).2.symm
      have hkey : ∀ {b₁ b₂ : B}, b₁ ∈ τ → b₂ ∈ τ → 0 < botW q.1 q.2 b₁ → 0 < topW q.1 q.2 b₂ →
          b₁ ≤ b₂ := by
        intro b₁ b₂ hb₁ hb₂ hbot htop
        by_contra hlt; push Not at hlt
        -- Since `b₂ < b₁`, `b₁ ∈ τ.filter (b₂ < ·)` AND `τ.filter (b₁ < ·) ⊆ (τ.filter (b₂ < ·)).erase b₁`.
        have hsub : τ.filter (fun b' ↦ b₁ < b') ⊆ (τ.filter (fun b' ↦ b₂ < b')).erase b₁ := by
          intro b' hb'
          obtain ⟨hb'τ, hlt'⟩ := Finset.mem_filter.1 hb'
          exact Finset.mem_erase.2 ⟨hlt'.ne', Finset.mem_filter.2 ⟨hb'τ, hlt.trans hlt'⟩⟩
        have hb₁_mem : b₁ ∈ τ.filter (fun b' ↦ b₂ < b') := Finset.mem_filter.2 ⟨hb₁, hlt⟩
        have hle : tailSum q.1 b₁ + q.1.1 b₁ ≤ tailSum q.1 b₂ := by
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun b' _ _ ↦ q.1.nonneg b'
          have h2 := Finset.add_sum_erase (τ.filter (fun b' ↦ b₂ < b')) q.1.1 hb₁_mem
          dsimp only [tailSum]; linarith
        have h1 : (q.2 : ℝ) < tailSum q.1 b₁ + q.1.1 b₁ := by
          dsimp only [botW, topW] at hbot
          have : min (q.1.1 b₁) ((q.2 : ℝ) - tailSum q.1 b₁) < q.1.1 b₁ := by
            by_contra hge; push Not at hge
            have : max 0 (min (q.1.1 b₁) ((q.2 : ℝ) - tailSum q.1 b₁)) = q.1.1 b₁ :=
              le_antisymm (max_le (q.1.nonneg b₁) (min_le_left _ _)) (le_trans hge (le_max_right _ _))
            linarith
          have : (q.2 : ℝ) - tailSum q.1 b₁ < q.1.1 b₁ := by
            by_contra hge; push Not at hge; rw [min_eq_left hge] at this; exact lt_irrefl _ this
          linarith
        have h2 : tailSum q.1 b₂ < (q.2 : ℝ) := by
          dsimp only [topW] at htop
          have : 0 < min (q.1.1 b₂) ((q.2 : ℝ) - tailSum q.1 b₂) := by
            by_contra hle'; push Not at hle'
            rw [max_eq_left hle'] at htop; exact lt_irrefl 0 htop
          linarith [(lt_min_iff.1 this).2]
        linarith
      cases hp2 : p.2 <;> cases hr2 : r.2
      · rcases le_total p.1 r.1 with h | h
        · exact Or.inl ⟨h, Or.inl hp2⟩
        · exact Or.inr ⟨h, Or.inl hr2⟩
      · refine Or.inl ⟨hkey (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1
            (Finset.mem_product.1 (Finset.mem_filter.1 hr).1).1 ?_ ?_, Or.inl hp2⟩
        · simpa [mkFun, hp2] using hp_pos
        · simpa [mkFun, hr2] using hr_pos
      · refine Or.inr ⟨hkey (Finset.mem_product.1 (Finset.mem_filter.1 hr).1).1
            (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1 ?_ ?_, Or.inl hr2⟩
        · simpa [mkFun, hr2] using hr_pos
        · simpa [mkFun, hp2] using hp_pos
      · rcases le_total p.1 r.1 with h | h
        · exact Or.inl ⟨h, Or.inr hr2⟩
        · exact Or.inr ⟨h, Or.inr hp2⟩
    exact ⟨s, ⟨hsne, himg, hchain⟩, hzero, hsum⟩
  let f : Realization L × I → Realization (prismComplex L) :=
    fun q ↦ ⟨mkFun q, hmk_nn q, hmk_mem q⟩
  refine ⟨f, continuous_prod_of_continuousOn_closedSimplex hLF f fun tau _ ↦ ?_⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.subtype_mk (continuous_pi fun p ↦ ?_) _
  have htail : ∀ (q : closedSimplex L tau ×ˢ (Set.univ : Set I)),
      tailSum q.1.1 p.1 = ∑ b' ∈ tau.filter (fun b' ↦ p.1 < b'), q.1.1.1 b' := fun q ↦ by
    dsimp only [tailSum]
    refine Finset.sum_subset
      (Finset.filter_subset_filter _ (mem_closedSimplex_iff_supportSimplex_subset.1 q.2.1))
      fun b' hb' hnot ↦ ?_
    have hlt := (Finset.mem_filter.1 hb').2
    exact q.1.1.eq_zero_of_notMem_supportSimplex fun h ↦ hnot (Finset.mem_filter.2 ⟨h, hlt⟩)
  have htop_cont : Continuous (fun q : closedSimplex L tau ×ˢ (Set.univ : Set I) ↦
      topW q.1.1 q.1.2 p.1) := by
    have heq : (fun q : closedSimplex L tau ×ˢ (Set.univ : Set I) ↦ topW q.1.1 q.1.2 p.1) =
        fun q ↦ max 0 (min (q.1.1.1 p.1)
          ((q.1.2 : ℝ) - ∑ b' ∈ tau.filter (fun b' ↦ p.1 < b'), q.1.1.1 b')) := by
      funext q; dsimp only [topW]; rw [htail q]
    rw [heq]
    exact continuous_const.max
      (((continuous_apply p.1).comp (continuous_fst.comp continuous_subtype_val)).min
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).sub
          (continuous_finset_sum _ fun b' _ ↦
            (continuous_apply b').comp (continuous_fst.comp continuous_subtype_val))))
  cases hp2 : p.2
  · have hEqBot : (fun q : closedSimplex L tau ×ˢ (Set.univ : Set I) ↦ (f q.1).1 p) =
        fun q ↦ q.1.1.1 p.1 - topW q.1.1 q.1.2 p.1 := by
      funext q; simp [f, mkFun, hp2, botW]
    change Continuous (fun q : closedSimplex L tau ×ˢ (Set.univ : Set I) ↦ (f q.1).1 p)
    rw [hEqBot]
    exact ((continuous_apply p.1).comp (continuous_fst.comp continuous_subtype_val)).sub htop_cont
  · have hEqTop : (fun q : closedSimplex L tau ×ˢ (Set.univ : Set I) ↦ (f q.1).1 p) =
        fun q ↦ topW q.1.1 q.1.2 p.1 := by
      funext q; simp [f, mkFun, hp2]
    change Continuous (fun q : closedSimplex L tau ×ˢ (Set.univ : Set I) ↦ (f q.1).1 p)
    rw [hEqTop]
    exact htop_cont

theorem prismToProd_prodToPrism {L : SimplicialComplex B} (hLF : L.IsLocallyFinite)
    (q : Realization L × I) :
    prismToProd L hLF (prodToPrism L hLF q) = q := by
  classical
  rcases q with ⟨u, t⟩
  apply Prod.ext
  · apply ext; intro b
    change (u.1 b - max 0 (min (u.1 b) ((t : ℝ) - _))) + max 0 (min (u.1 b) ((t : ℝ) - _)) = u.1 b
    ring
  · apply Subtype.ext
    let w := prodToPrism L hLF (u, t)
    have hsub : w.supportSimplex.filter (fun p ↦ p.2 = true) ⊆
        u.supportSimplex.image (fun b ↦ (b, true)) := by
      intro p hp
      obtain ⟨hps, hpt⟩ := Finset.mem_filter.1 hp
      have hne : w.1 p ≠ 0 := (w.mem_supportSimplex_iff p).1 hps
      refine Finset.mem_image.2 ⟨p.1, ?_, Prod.ext rfl hpt.symm⟩
      by_contra hnot
      have hu0 : u.1 p.1 = 0 := u.eq_zero_of_notMem_supportSimplex hnot
      apply hne
      change (if p.2 then max 0 (min (u.1 p.1) _) else _) = 0
      simp only [hpt, ↓reduceIte, hu0]
      exact le_antisymm (max_le le_rfl (min_le_left _ _)) (le_max_left _ _)
    have hsum_eq : ∑ p ∈ w.supportSimplex.filter (fun p ↦ p.2 = true), w.1 p =
        ∑ p ∈ u.supportSimplex.image (fun b ↦ (b, true)), w.1 p := by
      refine Finset.sum_subset hsub fun p hp hnot ↦ ?_
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hp
      have hns : (b, true) ∉ w.supportSimplex := fun h ↦ hnot (Finset.mem_filter.2 ⟨h, rfl⟩)
      exact w.eq_zero_of_notMem_supportSimplex hns
    change ∑ p ∈ w.supportSimplex.filter (fun p ↦ p.2 = true), w.1 p = (t : ℝ)
    rw [hsum_eq, Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.fst h)]
    exact sum_cut_interval u.supportSimplex u.1 (fun b _ ↦ u.nonneg b) (t : ℝ) t.2.1
      (by rw [u.sum_supportSimplex_eq_one]; exact t.2.2)

theorem prodToPrism_zero_apply {L : SimplicialComplex B} (hLF : L.IsLocallyFinite)
    (u : Realization L) (p : B × Bool) :
    (prodToPrism L hLF (u, 0)).1 p = if p.2 then 0 else u.1 p.1 := by
  have htop : max 0 (min (u.1 p.1) (((0 : I) : ℝ) -
      ∑ b' ∈ u.supportSimplex.filter (fun b' ↦ p.1 < b'), u.1 b')) = 0 := by
    have hsum_nn : 0 ≤ ∑ b' ∈ u.supportSimplex.filter (fun b' ↦ p.1 < b'), u.1 b' :=
      Finset.sum_nonneg fun b' _ ↦ u.nonneg b'
    exact max_eq_left (le_trans (min_le_right _ _) (by simp; linarith))
  change (if p.2 then max 0 (min (u.1 p.1) _) else u.1 p.1 - max 0 (min (u.1 p.1) _)) = _
  rw [htop, sub_zero]

theorem prodToPrism_one_apply {L : SimplicialComplex B} (hLF : L.IsLocallyFinite)
    (u : Realization L) (p : B × Bool) :
    (prodToPrism L hLF (u, 1)).1 p = if p.2 then u.1 p.1 else 0 := by
  have htop : max 0 (min (u.1 p.1) (((1 : I) : ℝ) -
      ∑ b' ∈ u.supportSimplex.filter (fun b' ↦ p.1 < b'), u.1 b')) = u.1 p.1 := by
    by_cases hp : p.1 ∈ u.supportSimplex
    · have hsub : u.supportSimplex.filter (fun b' ↦ p.1 < b') ⊆ u.supportSimplex.erase p.1 :=
        fun b' hb' ↦ Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hb').2.ne',
          (Finset.mem_filter.1 hb').1⟩
      have hle : u.1 p.1 + ∑ b' ∈ u.supportSimplex.filter (fun b' ↦ p.1 < b'), u.1 b' ≤ 1 := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun b' _ _ ↦ u.nonneg b'
        have h2 := Finset.add_sum_erase u.supportSimplex u.1 hp
        linarith [u.sum_supportSimplex_eq_one]
      rw [Set.Icc.coe_one, min_eq_left (by linarith), max_eq_right (u.nonneg p.1)]
    · rw [u.eq_zero_of_notMem_supportSimplex hp]
      exact le_antisymm (max_le le_rfl (min_le_left _ _)) (le_max_left _ _)
  change (if p.2 then max 0 (min (u.1 p.1) _) else u.1 p.1 - max 0 (min (u.1 p.1) _)) = _
  rw [htop, sub_self]

theorem prodToPrism_zero_mem_boundary {L : SimplicialComplex B} (hLF : L.IsLocallyFinite)
    (u : Realization L) :
    prodToPrism L hLF (u, 0) ∈ subcomplexSet (prismComplex L) (prismBoundary L) := by
  refine ⟨(prodToPrism L hLF (u, 0)).supportSimplex_mem, Or.inl fun p hp ↦ ?_⟩
  have hne := ((prodToPrism L hLF (u, 0)).mem_supportSimplex_iff p).1 hp
  rw [prodToPrism_zero_apply] at hne
  cases hp2 : p.2
  · rfl
  · simp [hp2] at hne

theorem prodToPrism_one_mem_boundary {L : SimplicialComplex B} (hLF : L.IsLocallyFinite)
    (u : Realization L) :
    prodToPrism L hLF (u, 1) ∈ subcomplexSet (prismComplex L) (prismBoundary L) := by
  refine ⟨(prodToPrism L hLF (u, 1)).supportSimplex_mem, Or.inr fun p hp ↦ ?_⟩
  have hne := ((prodToPrism L hLF (u, 1)).mem_supportSimplex_iff p).1 hp
  rw [prodToPrism_one_apply] at hne
  cases hp2 : p.2
  · simp [hp2] at hne
  · rfl

end PrismComplex

/-! ### Section 6: Connected components and distance-shell decomposition -/

section DistanceShells

variable {A : Type u}

/-- Vertex adjacency in a simplicial complex `N`: two vertices are adjacent if they lie in a common
simplex of `N`. -/
@[expose] def SimplexAdj (N : SimplicialComplex A) (a b : A) : Prop :=
  ∃ s ∈ N.simplices, a ∈ s ∧ b ∈ s

theorem simplexAdj_symm {N : SimplicialComplex A} {a b : A} (h : SimplexAdj N a b) :
    SimplexAdj N b a :=
  let ⟨s, hs, ha, hb⟩ := h; ⟨s, hs, hb, ha⟩

/-- Reachability in at most `n` edges in the 1-skeleton of `N`. -/
def WalkLe (N : SimplicialComplex A) : ℕ → A → A → Prop
  | 0, a, b => a = b
  | n + 1, a, b => WalkLe N n a b ∨ ∃ c, WalkLe N n a c ∧ SimplexAdj N c b

theorem walkLe_refl (N : SimplicialComplex A) (n : ℕ) (a : A) : WalkLe N n a a := by
  induction n with
  | zero => rfl
  | succ n ih => exact Or.inl ih

theorem walkLe_mono {N : SimplicialComplex A} {m n : ℕ} (hmn : m ≤ n) {a b : A}
    (h : WalkLe N m a b) : WalkLe N n a b := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem walkLe_step {N : SimplicialComplex A} {n : ℕ} {a b c : A}
    (h : WalkLe N n a b) (hadj : SimplexAdj N b c) : WalkLe N (n + 1) a c :=
  Or.inr ⟨b, h, hadj⟩

theorem walkLe_trans {N : SimplicialComplex A} {m n : ℕ} {a b c : A}
    (h₁ : WalkLe N m a b) (h₂ : WalkLe N n b c) : WalkLe N (m + n) a c := by
  induction n generalizing c with
  | zero => rw [add_zero]; exact (show b = c from h₂) ▸ h₁
  | succ n ih =>
    rcases h₂ with h | ⟨d, hd, hdc⟩
    · exact walkLe_mono (Nat.le_succ _) (ih h)
    · exact Or.inr ⟨d, ih hd, hdc⟩

theorem walkLe_symm {N : SimplicialComplex A} {n : ℕ} {a b : A}
    (h : WalkLe N n a b) : WalkLe N n b a := by
  induction n generalizing b with
  | zero => exact h.symm
  | succ n ih =>
    rcases h with h' | ⟨c, hc, hcb⟩
    · exact Or.inl (ih h')
    · have h1 : WalkLe N 1 b c := Or.inr ⟨b, rfl, simplexAdj_symm hcb⟩
      simpa [Nat.add_comm] using walkLe_trans h1 (ih hc)

/-- Equivalence relation of lying in the same connected component of `N`. -/
def SameComponent (N : SimplicialComplex A) (a b : A) : Prop :=
  ∃ n : ℕ, WalkLe N n a b

theorem sameComponent_refl (N : SimplicialComplex A) (a : A) : SameComponent N a a :=
  ⟨0, rfl⟩

theorem sameComponent_symm {N : SimplicialComplex A} {a b : A} (h : SameComponent N a b) :
    SameComponent N b a :=
  let ⟨n, hn⟩ := h; ⟨n, walkLe_symm hn⟩

theorem sameComponent_trans {N : SimplicialComplex A} {a b c : A}
    (h₁ : SameComponent N a b) (h₂ : SameComponent N b c) : SameComponent N a c :=
  let ⟨m, hm⟩ := h₁; let ⟨n, hn⟩ := h₂; ⟨m + n, walkLe_trans hm hn⟩

/-- Graph distance from a basepoint `v₀` to any vertex `a` in its connected component (and `0`
outside the component). -/
def graphDist (N : SimplicialComplex A) (v₀ a : A) : ℕ :=
  if h : SameComponent N v₀ a then Nat.find h else 0

theorem walkLe_graphDist {N : SimplicialComplex A} {v₀ a : A} (h : SameComponent N v₀ a) :
    WalkLe N (graphDist N v₀ a) v₀ a := by
  dsimp only [graphDist]
  split_ifs
  exact Nat.find_spec h

theorem graphDist_le_of_walkLe {N : SimplicialComplex A} {v₀ a : A} {n : ℕ}
    (h : WalkLe N n v₀ a) : graphDist N v₀ a ≤ n := by
  have hsc : SameComponent N v₀ a := ⟨n, h⟩
  dsimp only [graphDist]
  split_ifs
  exact Nat.find_min' hsc h

theorem graphDist_le_succ_of_adj {N : SimplicialComplex A} {v₀ a b : A}
    (ha : SameComponent N v₀ a) (hadj : SimplexAdj N a b) :
    graphDist N v₀ b ≤ graphDist N v₀ a + 1 :=
  graphDist_le_of_walkLe (walkLe_step (walkLe_graphDist ha) hadj)

/-- The `n`-th distance shell of the connected component of `v₀` in `N`. -/
@[expose] def shellVertices (N : SimplicialComplex A) (v₀ : A) (n : ℕ) : Set A :=
  { a : A | SameComponent N v₀ a ∧ graphDist N v₀ a = n }

theorem shellVertices_disjoint {N : SimplicialComplex A} {v₀ : A} {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (shellVertices N v₀ m) (shellVertices N v₀ n) :=
  Set.disjoint_left.2 fun _ hm hn ↦ hmn (hm.2.symm.trans hn.2)

theorem walkLe_finite {N : SimplicialComplex A} (hLF : N.IsLocallyFinite) (v₀ : A) (n : ℕ) :
    { a : A | WalkLe N n v₀ a }.Finite := by
  induction n with
  | zero =>
    have hEq : { a : A | WalkLe N 0 v₀ a } = {v₀} := by ext a; simp [WalkLe, eq_comm]
    rw [hEq]; exact Set.finite_singleton v₀
  | succ n ih =>
    have hneighbors : ∀ c : A, { b : A | SimplexAdj N c b }.Finite := fun c ↦ by
      refine ((hLF c).biUnion fun s _ ↦ (s : Set A).toFinite).subset fun b ⟨s, hs, hcs, hbs⟩ ↦ ?_
      exact Set.mem_iUnion₂.2 ⟨s, ⟨hs, hcs⟩, hbs⟩
    have hEq : { a : A | WalkLe N (n + 1) v₀ a } =
        { a : A | WalkLe N n v₀ a } ∪ ⋃ c ∈ { a : A | WalkLe N n v₀ a }, { b : A | SimplexAdj N c b } := by
      ext a; simp [WalkLe]
    rw [hEq]
    exact ih.union (ih.biUnion fun c _ ↦ hneighbors c)

theorem shellVertices_finite {N : SimplicialComplex A} (hLF : N.IsLocallyFinite) (v₀ : A) (n : ℕ) :
    (shellVertices N v₀ n).Finite :=
  (walkLe_finite hLF v₀ n).subset fun _ ha ↦ ha.2 ▸ walkLe_graphDist ha.1

/-- The finite subcomplex of `N` induced on the `n`-th distance shell of `v₀`. -/
@[expose] def shellComplex (N : SimplicialComplex A) (v₀ : A) (n : ℕ) : SimplicialComplex A :=
  N.induced (shellVertices N v₀ n)

/-- The finite bridge subcomplex of `N` induced on shells `n` and `n + 1` of `v₀`. -/
@[expose] def bridgeComplex (N : SimplicialComplex A) (v₀ : A) (n : ℕ) : SimplicialComplex A :=
  N.induced (shellVertices N v₀ n ∪ shellVertices N v₀ (n + 1))

theorem shellComplex_isFinite {N : SimplicialComplex A} (hLF : N.IsLocallyFinite) (v₀ : A) (n : ℕ) :
    (shellComplex N v₀ n).IsFinite :=
  SimplicialComplex.induced_isFinite (shellVertices_finite hLF v₀ n)

theorem bridgeComplex_isFinite {N : SimplicialComplex A} (hLF : N.IsLocallyFinite) (v₀ : A) (n : ℕ) :
    (bridgeComplex N v₀ n).IsFinite :=
  SimplicialComplex.induced_isFinite
    ((shellVertices_finite hLF v₀ n).union (shellVertices_finite hLF v₀ (n + 1)))

/-- Every simplex of `N` in the connected component of `v₀` lies in `bridgeComplex N v₀ n` for
`n = min_{a ∈ s} graphDist N v₀ a`. -/
theorem mem_bridgeComplex_of_sameComponent {N : SimplicialComplex A} {v₀ : A} {s : Finset A}
    (hs : s ∈ N.simplices) {a₀ : A} (ha₀ : a₀ ∈ s) (hcomp : SameComponent N v₀ a₀) :
    ∃ n : ℕ, s ∈ (bridgeComplex N v₀ n).simplices := by
  classical
  have hsne : s.Nonempty := N.nonempty_of_mem hs
  obtain ⟨a_min, ha_min_s, ha_min_le⟩ := Finset.exists_min_image s (graphDist N v₀) hsne
  refine ⟨graphDist N v₀ a_min, hs, fun b hb ↦ ?_⟩
  have hcomp_min : SameComponent N v₀ a_min :=
    sameComponent_trans hcomp ⟨1, Or.inr ⟨a₀, rfl, ⟨s, hs, ha₀, ha_min_s⟩⟩⟩
  have hcomp_b : SameComponent N v₀ b :=
    sameComponent_trans hcomp_min ⟨1, Or.inr ⟨a_min, rfl, ⟨s, hs, ha_min_s, hb⟩⟩⟩
  have hge : graphDist N v₀ a_min ≤ graphDist N v₀ b := ha_min_le b hb
  have hle : graphDist N v₀ b ≤ graphDist N v₀ a_min + 1 :=
    graphDist_le_succ_of_adj hcomp_min ⟨s, hs, ha_min_s, hb⟩
  rcases Nat.le_succ_iff.1 hle with hle' | heq
  · exact Or.inl ⟨hcomp_b, le_antisymm hle' hge⟩
  · exact Or.inr ⟨hcomp_b, heq⟩

/-- Every simplex of `N` has all its vertices in the same connected component. -/
theorem sameComponent_of_mem_simplex {N : SimplicialComplex A} {s : Finset A}
    (hs : s ∈ N.simplices) {a b : A} (ha : a ∈ s) (hb : b ∈ s) :
    SameComponent N a b :=
  ⟨1, Or.inr ⟨a, rfl, ⟨s, hs, ha, hb⟩⟩⟩

/-- Canonical choice of component representative for a vertex `a : A`. -/
def componentRep (N : SimplicialComplex A) (a : A) : A :=
  Quotient.out (Quotient.mk ⟨SameComponent N,
    ⟨sameComponent_refl N, sameComponent_symm, sameComponent_trans⟩⟩ a)

theorem sameComponent_componentRep (N : SimplicialComplex A) (a : A) :
    SameComponent N (componentRep N a) a := by
  let r : Setoid A := ⟨SameComponent N, ⟨sameComponent_refl N, sameComponent_symm, sameComponent_trans⟩⟩
  exact Quotient.exact (Quotient.out_eq (Quotient.mk r a))

theorem componentRep_eq_of_sameComponent {N : SimplicialComplex A} {a b : A}
    (h : SameComponent N a b) : componentRep N a = componentRep N b := by
  let r : Setoid A := ⟨SameComponent N, ⟨sameComponent_refl N, sameComponent_symm, sameComponent_trans⟩⟩
  exact congrArg Quotient.out (Quotient.sound (s := r) h)

end DistanceShells

end Realization

end

end HigherToposTheory.LocallyFiniteSimplicialComplexes
