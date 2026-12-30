module

public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Dimension-bounded splitting filtrations

If a closed locus contains an open piece meeting every irreducible component,
then each finite strict chain of irreducible closed sets in its closed
remainder extends by one strict inclusion in the original locus. Iterating
this chain-length argument gives a closed filtration of length at most
`d + 1` when the topological Krull dimension is at most `d`.

For finitely many components, relative open pieces with continuous sections
can be made pairwise disjoint and the sections glued on their union. This
gives the topological prerequisite for the splitting sequence used in
[HTT Remark 7.2.4.22](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=767),
April 9, 2017, printed p. 749. The hypotheses supply continuous sections,
and the conclusion concerns the underlying topological spaces. Scheme
morphisms, scheme-theoretic spreading and the Nisnevich ∞-topos remain
separate results.

Adapted from @Yonoha's
[reviewable source handoff on Hub #3742](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3742#issuecomment-7975532299),
replayed here using the canonical pinned Mathlib imports.
-/

@[expose] public section

open Set TopologicalSpace Topology

namespace HigherToposTheory.NisnevichSplittingFiltration

variable {X : Type*} [TopologicalSpace X]

/-- Every component of the given closed locus meets the layer being removed. -/
def HitsComponents (Z W : Set X) : Prop :=
  ∀ C ∈ irreducibleComponents Z, ∃ z ∈ C, (z : X) ∉ W

/-- An irreducible closed set in the remainder is strictly contained in an
irreducible closed set of the parent locus. Its containing component meets
the removed layer, which witnesses the strict inclusion. -/
theorem extend_in_closed {Z W : Set X} (cZ : IsClosed Z) (WZ : W ⊆ Z)
    (hits : HitsComponents Z W) (K : IrreducibleCloseds X) (KW : (K : Set X) ⊆ W) :
    ∃ L : IrreducibleCloseds X, K < L ∧ (L : Set X) ⊆ Z := by
  let i : ↥(K : Set X) → Z := fun x ↦ ⟨x.val, WZ (KW x.property)⟩
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  let _ : IrreducibleSpace (K : Set X) := Subtype.irreducibleSpace K.isIrreducible'
  have hi : IsIrreducible (range i) := by
    simpa only [image_univ] using (IrreducibleSpace.isIrreducible_univ ↥(K : Set X)).image i ci.continuousOn
  obtain ⟨C, hC, sub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hi
  let L : IrreducibleCloseds X := ⟨Subtype.val '' C, hC.1.image _ continuous_subtype_val.continuousOn,
    cZ.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ hC)⟩
  have KL : K ≤ L := fun x hx => ⟨i ⟨x, hx⟩, sub ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  obtain ⟨z, hz, out⟩ := hits C hC
  refine ⟨L, lt_of_le_not_ge KL (fun LK => out (KW (LK ?_))), ?_⟩
  · exact ⟨z, hz, rfl⟩
  · rintro x ⟨z, _, rfl⟩
    exact z.property

/-- Every strict chain of irreducible closed sets ending in `Z` has length
at most `d - k`, expressed without subtraction by `p.length + k ≤ d`. -/
def ChainLengthBound (Z : Set X) (k d : ℕ) : Prop :=
  ∀ p : LTSeries (IrreducibleCloseds X), (p.last : Set X) ⊆ Z → p.length + k ≤ d

/-- The ambient Krull-dimension bound controls every original chain. -/
theorem chainLengthBound_univ {d : ℕ} (h : topologicalKrullDim X ≤ ((d : ℕ∞) : WithBot ℕ∞)) :
    ChainLengthBound (univ : Set X) 0 d := by
  intro p _
  have hp : ((p.length : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim X := by
    exact le_iSup (fun q : LTSeries (IrreducibleCloseds X) => (q.length : WithBot ℕ∞)) p
  exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp (hp.trans h))

/-- Removing an open layer meeting every component consumes one strict
inclusion in the ambient irreducible-closed-set chains. -/
theorem chainLengthBound_succ {Z W : Set X} {k d : ℕ} (cZ : IsClosed Z) (WZ : W ⊆ Z)
    (hits : HitsComponents Z W) (h : ChainLengthBound Z k d) : ChainLengthBound W (k + 1) d := by
  intro p hp
  obtain ⟨L, lt, KZ⟩ := extend_in_closed cZ WZ hits p.last hp
  have b := h (p.snoc L lt) (by simpa only [RelSeries.last_snoc] using KZ)
  change p.length + 0 + 1 + k ≤ d at b
  omega

/-- A nonempty closed locus has a singleton chain, so the remaining
locus must be empty once the number of removals exceeds the dimension. -/
theorem eq_empty_of_chainLengthBound {Z : Set X} (cZ : IsClosed Z) {k d : ℕ} (h : ChainLengthBound Z k d)
    (lt : d < k) : Z = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  let K : IrreducibleCloseds X := ⟨closure ({x} : Set X), isIrreducible_singleton.closure, isClosed_closure⟩
  have KZ : (K : Set X) ⊆ Z := cZ.closure_subset_iff.mpr (singleton_subset_iff.mpr hx)
  let p : LTSeries (IrreducibleCloseds X) := RelSeries.singleton _ K
  have b := h p KZ
  exact (not_le.mpr lt) (by simpa [p, RelSeries.singleton] using b)

/-- Iterate the given closed-locus step. The filtration records the original
closed remainders, the specified layer property, the chain bounds, and
the fact that every removed layer meets every component of its parent. -/
theorem exists_bounded_filtration {d : ℕ}
    (h : topologicalKrullDim X ≤ ((d : ℕ∞) : WithBot ℕ∞))
    (P : Set X → Prop) (empty_ok : P ∅)
    (local_sections : ∀ Z : Set X, IsClosed Z → Z.Nonempty →
      ∃ W : Set X, IsClosed W ∧ W ⊆ Z ∧ HitsComponents Z W ∧ P (Z \ W)) :
    ∃ Z : ℕ → Set X, Z 0 = univ ∧ (∀ i, IsClosed (Z i)) ∧ Antitone Z ∧
      Z (d + 1) = ∅ ∧ (∀ i, P (Z i \ Z (i + 1))) ∧
      (∀ i, ChainLengthBound (Z i) i d) ∧
      (∀ i, HitsComponents (Z i) (Z (i + 1))) := by
  classical
  have step (Z : Set X) (c : IsClosed Z) :
      ∃ W : Set X, IsClosed W ∧ W ⊆ Z ∧ HitsComponents Z W ∧ P (Z \ W) := by
    rcases Z.eq_empty_or_nonempty with rfl | ne
    · refine ⟨∅, isClosed_empty, Subset.rfl, ?_, by simpa using empty_ok⟩
      intro C hC
      obtain ⟨z, _⟩ := hC.1.nonempty
      exact False.elim z.property
    · exact local_sections Z c ne
  let next (Z : {s : Set X // IsClosed s}) : {s : Set X // IsClosed s} :=
    ⟨(step Z.val Z.property).choose, (step Z.val Z.property).choose_spec.1⟩
  let z : ℕ → {s : Set X // IsClosed s} := Nat.rec ⟨univ, isClosed_univ⟩ (fun _ v => next v)
  have props (i : ℕ) := (step (z i).val (z i).property).choose_spec
  have sub (i : ℕ) : (z (i + 1)).val ⊆ (z i).val := (props i).2.1
  have chainBound (i : ℕ) : ChainLengthBound (z i).val i d := by
    induction i with
    | zero => exact chainLengthBound_univ h
    | succ i ih => exact chainLengthBound_succ (z i).property (sub i) (props i).2.2.1 ih
  exact ⟨fun i => (z i).val, rfl, fun i => (z i).property, antitone_nat_of_succ_le sub,
    eq_empty_of_chainLengthBound (z (d + 1)).property (chainBound (d + 1)) (Nat.lt_succ_self d),
    fun i ↦ (props i).2.2.2, chainBound, fun i ↦ (props i).2.2.1⟩

section Components

variable {A : Type*} [TopologicalSpace A]

/-- Points belonging to the given irreducible component and to no other
component, when the set of components is finite (see `core_subset`). -/
def core (C : irreducibleComponents A) : Set A := (⋃₀ (irreducibleComponents A \ {C.val}))ᶜ

theorem core_open (finite : (irreducibleComponents A).Finite) (C : irreducibleComponents A) :
    IsOpen (core C) := by
  rw [core, Set.sUnion_eq_biUnion, isOpen_compl_iff]
  exact finite.sdiff.isClosed_biUnion fun D hD => isClosed_of_mem_irreducibleComponents D hD.1

theorem core_subset (finite : (irreducibleComponents A).Finite) (C : irreducibleComponents A) :
    core C ⊆ C.val :=
  subset_closure.trans (closure_sUnion_irreducibleComponents_sdiff_singleton finite C.val C.property).le

theorem cores_disjoint (finite : (irreducibleComponents A).Finite)
    {C D : irreducibleComponents A} (ne : C ≠ D) : Disjoint (core C) (core D) := by
  apply Set.disjoint_left.mpr
  intro z hC hD
  apply hC
  exact Set.mem_sUnion_of_mem (core_subset finite D hD)
    ⟨D.property, fun e => ne (Subtype.ext (Set.mem_singleton_iff.mp e).symm)⟩

/-- Within each specified relative open piece, choose a nonempty ambient
open subset avoiding all other components. The chosen pieces are disjoint. -/
theorem exists_disjoint_component_pieces (finite : (irreducibleComponents A).Finite)
    (U : irreducibleComponents A → Set A) (op : ∀ i, IsOpen (U i))
    (hit : ∀ i, (i.val ∩ U i).Nonempty) :
    ∃ V : irreducibleComponents A → Set A, (∀ i, IsOpen (V i)) ∧
      (∀ i, V i ⊆ i.val ∩ U i) ∧ (∀ i, (V i).Nonempty) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) := by
  let V (i : irreducibleComponents A) := core i ∩ U i
  refine ⟨V, fun i => (core_open finite i).inter (op i), fun i => inter_subset_inter_left _
    (core_subset finite i), ?_, ?_⟩
  · intro i
    obtain ⟨x, cx, ux⟩ := hit i
    have cl : x ∈ closure (core i) := by
      rw [core, closure_sUnion_irreducibleComponents_sdiff_singleton finite i.val i.property]
      exact cx
    obtain ⟨y, uy, cy⟩ := (mem_closure_iff.mp cl) (U i) (op i) ux
    exact ⟨y, cy, uy⟩
  · intro i j ne
    exact (cores_disjoint finite ne).mono inter_subset_left inter_subset_left
end Components

section Splitting

variable {Y : Type*} [TopologicalSpace Y] (p : C(Y, X))

/-- A continuous section of `p` over the subspace `S`, with the specified
equation to the ambient inclusion. -/
def HasSectionOn (S : Set X) : Prop := ∃ f : C(S, Y), ∀ x, p (f x) = x.val

/-- Given actual sections near the generic loci of the finitely many components of a
closed Z, carve out disjoint relatively open pieces and glue actual continuous maps. -/
theorem component_section_step {Z : Set X} (cZ : IsClosed Z)
    (finite : (irreducibleComponents Z).Finite)
    (local_s : ∀ C : irreducibleComponents Z, ∃ U : Set Z, IsOpen U ∧ (C.val ∩ U).Nonempty ∧
      ∃ f : C(↥(C.val ∩ U), Y), ∀ x, p (f x) = x.val.val) :
    ∃ W : Set X, IsClosed W ∧ W ⊆ Z ∧ HitsComponents Z W ∧ HasSectionOn p (Z \ W) := by
  classical
  choose U oU hit f hf using local_s
  obtain ⟨V, op, sub, ne, dis⟩ := exists_disjoint_component_pieces finite U oU hit
  let O := ⋃ i, V i
  let W : Set X := Subtype.val '' Oᶜ
  have cw : IsClosed W := cZ.isClosedEmbedding_subtypeVal.isClosedMap _ (isOpen_iUnion op).isClosed_compl
  have wo (x : Z) : x.val ∉ W ↔ x ∈ O := by simp [W]
  refine ⟨W, cw, ?_, ?_, ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact z.property
  · intro C hC
    let i : irreducibleComponents Z := ⟨C, hC⟩
    obtain ⟨x, hx⟩ := ne i
    exact ⟨x, (sub i hx).1, (wo x).mpr (mem_iUnion.mpr ⟨i, hx⟩)⟩
  · let D := Z \ W
    let a (z : D) : Z := ⟨z.val, z.property.1⟩
    have ca : Continuous a := continuous_subtype_val.subtype_mk _
    let S (i : irreducibleComponents Z) : Set D := a ⁻¹' V i
    have near (z : D) : ∃ i, S i ∈ 𝓝 z := by
      obtain ⟨i, hi⟩ := mem_iUnion.mp ((wo (a z)).mp z.property.2)
      exact ⟨i, ((op i).preimage ca).mem_nhds hi⟩
    let phi (i : irreducibleComponents Z) : C(S i, Y) := (f i).comp
      ⟨fun z => ⟨a z.val, sub i z.property⟩, (ca.comp continuous_subtype_val).subtype_mk _⟩
    have agrees (i j : irreducibleComponents Z) (z : D) (zi : z ∈ S i) (zj : z ∈ S j) :
        phi i ⟨z, zi⟩ = phi j ⟨z, zj⟩ := by
      by_cases h : i = j
      · subst j; rfl
      · exact False.elim (Set.disjoint_left.mp (dis h) zi zj)
    refine ⟨ContinuousMap.liftCover S phi agrees near, ?_⟩
    intro z
    obtain ⟨i, hi⟩ := near z
    let zi : S i := ⟨z, mem_of_mem_nhds hi⟩
    have he := ContinuousMap.liftCover_coe (hφ := agrees) (hS := near) zi
    exact (congrArg (fun y => p y) he).trans (hf i _)

/-- Continuous local sections on nonempty relatively open pieces of every
irreducible component give a dimension-bounded closed filtration with
continuous sections on each stratum. -/
theorem finite_component_splitting_filtration {d : ℕ}
    (dim : topologicalKrullDim X ≤ ((d : ℕ∞) : WithBot ℕ∞))
    (finite : ∀ Z : Set X, IsClosed Z → (irreducibleComponents Z).Finite)
    (sections : ∀ Z : Set X, IsClosed Z → Z.Nonempty →
      ∀ C : irreducibleComponents Z, ∃ U : Set Z, IsOpen U ∧ (C.val ∩ U).Nonempty ∧
        ∃ f : C(↥(C.val ∩ U), Y), ∀ x, p (f x) = x.val.val) :
    ∃ Z : ℕ → Set X, Z 0 = univ ∧ (∀ i, IsClosed (Z i)) ∧ Antitone Z ∧
      Z (d + 1) = ∅ ∧ (∀ i, HasSectionOn p (Z i \ Z (i + 1))) ∧
      (∀ i, ChainLengthBound (Z i) i d) ∧
      (∀ i, HitsComponents (Z i) (Z (i + 1))) := by
  apply exists_bounded_filtration dim (HasSectionOn p)
  · exact ⟨⟨fun x => False.elim x.property, continuous_of_discreteTopology⟩, fun x => False.elim x.property⟩
  · intro Z c ne
    exact component_section_step p c (finite Z c) (sections Z c ne)

/-- In a Noetherian space every closed subspace has finitely many irreducible
components, so the same filtration follows from the given component sections. -/
theorem noetherian_component_splitting_filtration [NoetherianSpace X] {d : ℕ}
    (dim : topologicalKrullDim X ≤ ((d : ℕ∞) : WithBot ℕ∞))
    (sections : ∀ Z : Set X, IsClosed Z → Z.Nonempty →
      ∀ C : irreducibleComponents Z, ∃ U : Set Z, IsOpen U ∧ (C.val ∩ U).Nonempty ∧
        ∃ f : C(↥(C.val ∩ U), Y), ∀ x, p (f x) = x.val.val) :
    ∃ Z : ℕ → Set X, Z 0 = univ ∧ (∀ i, IsClosed (Z i)) ∧ Antitone Z ∧
      Z (d + 1) = ∅ ∧ (∀ i, HasSectionOn p (Z i \ Z (i + 1))) ∧
      (∀ i, ChainLengthBound (Z i) i d) ∧
      (∀ i, HitsComponents (Z i) (Z (i + 1))) :=
  finite_component_splitting_filtration p dim
    (fun _ _ ↦ NoetherianSpace.finite_irreducibleComponents) sections

end Splitting

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A proper closed remainder alone is not the component-hitting hypothesis:
in a Hausdorff space every point is a separate irreducible component. -/
theorem remainder_empty_of_hits_t2 {Z W : Set X} (inc : W ⊆ Z)
    (hits : HitsComponents Z W) : W = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  let z : Z := ⟨x, inc hx⟩
  have hc := irreducibleComponent_mem_irreducibleComponents z
  obtain ⟨w, hw, hout⟩ := hits (irreducibleComponent z) hc
  have he : w = z := hc.1.2.subsingleton hw (mem_irreducibleComponent)
  exact hout (by simpa only [he] using hx)

theorem not_hits_proper_singleton {x y : X} (ne : y ≠ x) :
    IsClosed ({x} : Set X) ∧ ({x} : Set X) ⊂ univ ∧ ¬ HitsComponents univ ({x} : Set X) := by
  refine ⟨isClosed_singleton, ?_, ?_⟩
  · apply ssubset_univ_iff.mpr
    intro he
    have hy : y ∈ ({x} : Set X) := he ▸ mem_univ y
    exact ne hy
  · intro h
    have he := remainder_empty_of_hits_t2 (subset_univ ({x} : Set X)) h
    exact (Set.singleton_nonempty x).ne_empty he
end HigherToposTheory.NisnevichSplittingFiltration
