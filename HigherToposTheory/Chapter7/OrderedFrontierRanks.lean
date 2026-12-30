module

public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Frontier ranks for ordered definable sets (HTT Example 7.2.4.21, partial)

The univariate model-side rank is zero on the empty set, one on finite nonempty
sets and two on infinite sets. On a product of two ordered lines we also
construct a rank for cuts described by vertical fibers and an arrangement of
globally continuous graphs with unary-tame pairwise comparisons. All drops
are proved for the actual image of the frontier in the original subspace.
No o-minimal cell decomposition, identification with every definable planar
set, all-arity dimension theorem, or semialgebraic comparison is asserted.

Source: Lurie, Higher Topos Theory (IAS April 2017), Example 7.2.4.21,
printed pp. 748–749. The finite-chart and rank constructions below are a
bounded implementation of prerequisites, not additional statements of HTT.
Source handoff: [Hub #3678](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3678#issuecomment-7973807704).
-/

@[expose] public section

open Set Topology

namespace HigherToposTheory.OrderedFrontierRank

/-- Finite Boolean combinations of the two closed rays (endpoints in M). -/
inductive UnaryCells {M : Type*} [LinearOrder M] : Set M → Prop
  | empty : UnaryCells ∅
  | left (a : M) : UnaryCells (Iic a)
  | right (a : M) : UnaryCells (Ici a)
  | compl {s : Set M} : UnaryCells s → UnaryCells sᶜ
  | union {s t : Set M} : UnaryCells s → UnaryCells t → UnaryCells (s ∪ t)

theorem UnaryCells.inter {M : Type*} [LinearOrder M] {s t : Set M} (hs : UnaryCells s)
    (ht : UnaryCells t) : UnaryCells (s ∩ t) := by
  simpa only [compl_union, compl_compl] using (hs.compl.union ht.compl).compl

theorem UnaryCells.singleton {M : Type*} [LinearOrder M] (a : M) :
    UnaryCells ({a} : Set M) := by
  have h : Ici a ∩ Iic a = ({a} : Set M) := by ext x; simp [le_antisymm_iff, and_comm]
  rw [← h]
  exact (UnaryCells.right a).inter (UnaryCells.left a)

theorem UnaryCells.Ioo {M : Type*} [LinearOrder M] (a b : M) : UnaryCells (Set.Ioo a b) := by
  have h : (Iic a)ᶜ ∩ (Ici b)ᶜ = Set.Ioo a b := by ext; simp
  rw [← h]
  exact (UnaryCells.left a).compl.inter (UnaryCells.right b).compl

theorem UnaryCells.biUnion_finset {M ι : Type*} [LinearOrder M] (t : Finset ι)
    (p : ι → Set M) (hp : ∀ i ∈ t, UnaryCells (p i)) : UnaryCells (⋃ i ∈ t, p i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (UnaryCells.empty : UnaryCells (∅ : Set M))
  | insert a t _ ih =>
    simpa using (hp a (by simp)).union (ih (fun i hi => hp i (by simp [hi])))

theorem UnaryCells.frontier_finite {M : Type*} [LinearOrder M] [TopologicalSpace M]
    [OrderTopology M] {s : Set M} (hs : UnaryCells s) : (frontier s).Finite := by
  induction hs with
  | empty => simp
  | left a => exact (finite_singleton a).subset (frontier_Iic_subset a)
  | right a => exact (finite_singleton a).subset (frontier_Ici_subset a)
  | compl _ ih => simpa only [frontier_compl] using ih
  | @union s t _ _ ih jh =>
    apply (ih.union jh).subset
    intro x hx
    rcases frontier_union_subset s t hx with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2

/-- Shifted unary dimension: empty 0, finite nonempty 1, infinite 2. -/
noncomputable def unaryRank {X : Type*} (s : Set X) : Nat := by
  classical exact if s = ∅ then 0 else if s.Finite then 1 else 2

theorem unaryRank_zero_iff {X : Type*} (s : Set X) : unaryRank s = 0 ↔ s = ∅ := by
  classical
  by_cases h : s = ∅ <;> simp [unaryRank, h]
  split <;> decide

theorem unaryRank_le_two {X : Type*} (s : Set X) : unaryRank s ≤ 2 := by
  classical
  unfold unaryRank
  split
  · decide
  · split <;> decide

theorem unaryRank_relative_drop {X : Type*} [TopologicalSpace X] [T1Space X]
    {k w : Set X} (hw : (frontier w).Finite) (hk : unaryRank k ≠ 0) :
    unaryRank (Subtype.val '' frontier ((Subtype.val : k → X) ⁻¹' w)) < unaryRank k := by
  classical
  have hn : k ≠ ∅ := fun h => hk ((unaryRank_zero_iff k).mpr h)
  by_cases hf : k.Finite
  · let : Finite k := hf.to_subtype
    have h := (isClopen_discrete ((Subtype.val : k → X) ⁻¹' w)).frontier_eq
    rw [h, image_empty]
    simp [unaryRank, hn, hf]
  · have hfin : (Subtype.val '' frontier ((Subtype.val : k → X) ⁻¹' w)).Finite := by
      apply hw.subset
      rintro _ ⟨x,hx,rfl⟩
      exact continuous_subtype_val.frontier_preimage_subset w hx
    simp only [unaryRank, hn, ite_false, hf, hfin, ite_true]
    split <;> decide

/-- Precise one-coordinate input to the modelwise transfer. No dimension-drop axiom. -/
theorem unaryRank_relative_drop_of_cells {M : Type*} [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M] {ι : Type*} [Unique ι]
    (k w : Set (ι → M)) (hcell : UnaryCells ((Homeomorph.funUnique ι M) '' w))
    (hk : unaryRank k ≠ 0) :
    unaryRank (Subtype.val '' frontier ((Subtype.val : k → (ι → M)) ⁻¹' w)) < unaryRank k := by
  let e := Homeomorph.funUnique ι M
  apply unaryRank_relative_drop _ hk
  have hfin := hcell.frontier_finite
  rw [← e.image_frontier] at hfin
  exact hfin.of_finite_image e.injective.injOn

/-- Frontier test in a finite open atlas; points not covered form a finite exceptional set.
Only the open-map implication is needed here; continuity is used for the unary chart
restriction in the next result. -/
theorem finite_frontier_of_atlas {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    {D : ι → Type*} [∀ i, TopologicalSpace (D i)] (p : (i : ι) → D i → X)
    (ho : ∀ i, IsOpenMap (p i)) (E : Set X) (hE : E.Finite)
    (cover : ∀ x, x ∈ E ∨ ∃ i, x ∈ range (p i))
    (w : Set X) (ht : ∀ i, (frontier ((p i) ⁻¹' w)).Finite) : (frontier w).Finite := by
  apply (hE.union (finite_iUnion (fun i => (ht i).image (p i)))).subset
  intro x hx
  rcases cover x with he | ⟨i,y,rfl⟩
  · exact Or.inl he
  · exact Or.inr (mem_iUnion.mpr ⟨i, y,
      (ho i).preimage_frontier_subset_frontier_preimage hx, rfl⟩)

/-- Each chart may have an arbitrary subset of an ordered line as domain (e.g. an open
interval). The trace must be the restriction of an actual unary tame set. -/
theorem finite_frontier_of_unary_atlas {M X : Type*} [LinearOrder M] [TopologicalSpace M]
    [OrderTopology M] [TopologicalSpace X] {ι : Type*} [Finite ι]
    (d : ι → Set M) (p : (i : ι) → d i → X)
    (ho : ∀ i, IsOpenMap (p i)) (E : Set X) (hE : E.Finite)
    (cover : ∀ x, x ∈ E ∨ ∃ i, x ∈ range (p i))
    (w : Set X) (hcuts : ∀ i, ∃ s : Set M, UnaryCells s ∧
      (p i) ⁻¹' w = (Subtype.val : d i → M) ⁻¹' s) : (frontier w).Finite := by
  apply finite_frontier_of_atlas p ho E hE cover w
  intro i
  obtain ⟨s,hs,heq⟩ := hcuts i
  rw [heq]
  exact (hs.frontier_finite.preimage Subtype.val_injective.injOn).subset
    (continuous_subtype_val.frontier_preimage_subset s)

/-- For a subset k of an embedded line in an arbitrary ambient X, it suffices for w
to have tame trace on that line. The ambient frontier of w can be infinite. -/
theorem finite_frontier_trace_on_embedded_line {M X : Type*} [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M] [TopologicalSpace X]
    {g : M → X} (hg : Topology.IsEmbedding g) {k w : Set X}
    (hk : k ⊆ range g) (hw : UnaryCells (g ⁻¹' w)) :
    (Subtype.val '' frontier ((Subtype.val : k → X) ⁻¹' w)).Finite := by
  let e := hg.homeomorphOfSubsetRange hk
  have key : (e ⁻¹' frontier ((Subtype.val : k → X) ⁻¹' w)).Finite := by
    rw [e.preimage_frontier]
    have eq : e ⁻¹' ((Subtype.val : k → X) ⁻¹' w) =
        (Subtype.val : g ⁻¹' k → M) ⁻¹' (g ⁻¹' w) := rfl
    rw [eq]
    exact (hw.frontier_finite.preimage Subtype.val_injective.injOn).subset
      (continuous_subtype_val.frontier_preimage_subset _)
  have hf := key.image e
  rw [image_preimage_eq _ e.surjective] at hf
  exact hf.image Subtype.val

/-- A non-coordinate example: a graph in a product. No ambient frontier-finiteness
assumption and no requirement that k be closed, open, or itself a graph. -/
theorem finite_frontier_trace_on_graph {M Y : Type*} [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M] [TopologicalSpace Y] {f : M → Y}
    (hf : Continuous f) {k w : Set (M × Y)}
    (hk : k ⊆ range (fun t ↦ (t, f t))) (hw : UnaryCells {t | (t, f t) ∈ w}) :
    (Subtype.val '' frontier ((Subtype.val : k → M × Y) ⁻¹' w)).Finite :=
  finite_frontier_trace_on_embedded_line (isEmbedding_graph hf) hk hw

/-- A finite jointly surjective family of continuous closed maps detects frontiers.
This includes finite closed covers by subtype inclusions, with no openness, transversality
or disjointness of the closed pieces. -/
theorem frontier_subset_images_closed_cover {X : Type*} [TopologicalSpace X]
    {ι : Type*} [Finite ι] {D : ι → Type*} [∀ i, TopologicalSpace (D i)]
    (p : (i : ι) → D i → X) (hclosed : ∀ i, IsClosedMap (p i))
    (hc : ∀ i, Continuous (p i)) (cover : ∀ x, ∃ i, x ∈ range (p i)) (w : Set X) :
    frontier w ⊆ ⋃ i, (p i) '' frontier ((p i) ⁻¹' w) := by
  classical
  have lift (s : Set X) {x : X} (hx : x ∈ closure s) :
      ∃ i, ∃ y ∈ closure ((p i) ⁻¹' s), p i y = x := by
    have he : s = ⋃ i, (p i) '' ((p i) ⁻¹' s) := by
      ext z
      constructor
      · intro hz
        obtain ⟨i, y, rfl⟩ := cover z
        exact mem_iUnion.mpr ⟨i, y, hz, rfl⟩
      · intro hz
        obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hz
        exact hy
    have h := hx
    rw [he, closure_iUnion_of_finite] at h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    rw [(hclosed i).closure_image_eq_of_continuous (hc i)] at hi
    exact ⟨i, hi⟩
  intro x hx
  rw [frontier_eq_closure_inter_closure] at hx
  by_cases hw : x ∈ w
  · obtain ⟨i,y,hy,rfl⟩ := lift wᶜ hx.2
    apply mem_iUnion.mpr
    refine ⟨i, y, ?_, rfl⟩
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure hw, hy⟩
  · obtain ⟨i,y,hy,rfl⟩ := lift w hx.1
    apply mem_iUnion.mpr
    refine ⟨i, y, ?_, rfl⟩
    rw [frontier_eq_closure_inter_closure]
    exact ⟨hy, subset_closure hw⟩

/-- In particular a finite closed cover of k by lower-dimensional pieces reduces the
relative frontier test to those pieces, even when the pieces meet along whole sets. -/
theorem finite_frontier_of_finite_closed_cover {X : Type*} [TopologicalSpace X]
    {ι : Type*} [Finite ι] (s : ι → Set X) (hs : ∀ i, IsClosed (s i))
    (hc : ∀ x, ∃ i, x ∈ s i) (w : Set X)
    (ht : ∀ i, (frontier ((Subtype.val : s i → X) ⁻¹' w)).Finite) :
    (frontier w).Finite := by
  apply (finite_iUnion (fun i => (ht i).image Subtype.val)).subset
  apply frontier_subset_images_closed_cover (fun i => (Subtype.val : s i → X))
    (fun i => (hs i).isClosedEmbedding_subtypeVal.isClosedMap) (fun _ => continuous_subtype_val)
  intro x
  obtain ⟨i,hi⟩ := hc x
  exact ⟨i, ⟨x,hi⟩, rfl⟩

/-- The model need not come with a dimension function. A finite union of ranges of
chosen curves is a witness of one-dimensional support. -/
def CurveCovered {M X I : Type*} (g : I → M → X) (s : Set X) : Prop :=
  ∃ t : Finset I, ∀ x ∈ s, ∃ i ∈ t, x ∈ range (g i)

theorem CurveCovered.mono {M X I : Type*} {g : I → M → X} {s t : Set X}
    (ht : CurveCovered g t) (hs : s ⊆ t) : CurveCovered g s := by
  obtain ⟨F,hF⟩ := ht
  exact ⟨F, fun x hx => hF x (hs hx)⟩

theorem finite_relative_frontier_on_curve_cover {M X I : Type*}
    [LinearOrder M] [TopologicalSpace M] [OrderTopology M] [TopologicalSpace X]
    (g : I → M → X) (hg : ∀ i, Topology.IsClosedEmbedding (g i)) {k w : Set X}
    (hK : CurveCovered g k) (hW : ∀ i, UnaryCells ((g i) ⁻¹' w)) :
    (Subtype.val '' frontier ((Subtype.val : k → X) ⁻¹' w)).Finite := by
  obtain ⟨t, ht⟩ := hK
  let q := (Subtype.val : k → X) ⁻¹' w
  let p (i : t) := k.restrictPreimage (g i.val)
  have H := frontier_subset_images_closed_cover p
    (fun i s hs => by
      obtain ⟨t,ht,rfl⟩ := isClosed_induced_iff.mp hs
      have h₁ := ((hg i.val).isClosedMap t ht).preimage (continuous_subtype_val (p := (· ∈ k)))
      simpa [p, image_restrictPreimage] using h₁)
    (fun i => ((hg i.val).continuous.comp continuous_subtype_val).subtype_mk _) (fun x => by
      obtain ⟨i,hi,y,hy⟩ := ht x.val x.property
      let z : (g i) ⁻¹' k := ⟨y, by change g i y ∈ k; rw [hy]; exact x.property⟩
      exact ⟨⟨i,hi⟩,z,Subtype.ext hy⟩) q
  have cuts (i : t) : (frontier ((p i) ⁻¹' q)).Finite := by
    change (frontier ((Subtype.val : (g i.val) ⁻¹' k → M) ⁻¹' ((g i.val) ⁻¹' w))).Finite
    exact ((hW i.val).frontier_finite.preimage Subtype.val_injective.injOn).subset
      (continuous_subtype_val.frontier_preimage_subset _)
  exact ((finite_iUnion (fun i => (cuts i).image (p i))).subset H).image Subtype.val

/-- Shifted planar rank relative to a chosen family of closed parameterized curves. -/
noncomputable def planarRank {M X I : Type*} (g : I → M → X) (s : Set X) : Nat := by
  classical exact if s = ∅ then 0 else if s.Finite then 1 else if CurveCovered g s then 2 else 3

theorem planarRank_zero_iff {M X I : Type*} (g : I → M → X) (s : Set X) :
    planarRank g s = 0 ↔ s = ∅ := by
  classical
  by_cases he : s = ∅ <;> simp [planarRank, he]
  split
  · decide
  · split <;> decide

theorem planarRank_le_three {M X I : Type*} (g : I → M → X) (s : Set X) :
    planarRank g s ≤ 3 := by
  classical
  unfold planarRank
  repeat' first | split | decide

theorem planarRank_relative_drop {M X I : Type*}
    [LinearOrder M] [TopologicalSpace M] [OrderTopology M] [TopologicalSpace X] [T1Space X]
    (g : I → M → X) (hg : ∀ i, Topology.IsClosedEmbedding (g i)) {k w : Set X}
    (hK : planarRank g k ≠ 0) (hW : ∀ i, UnaryCells ((g i) ⁻¹' w))
    (hb : CurveCovered g (frontier w)) :
    planarRank g (Subtype.val '' frontier ((Subtype.val : k → X) ⁻¹' w)) < planarRank g k := by
  classical
  have hn : k ≠ ∅ := fun he => hK ((planarRank_zero_iff g k).mpr he)
  let R := Subtype.val '' frontier ((Subtype.val : k → X) ⁻¹' w)
  change planarRank g R < planarRank g k
  by_cases hf : k.Finite
  · let : Finite k := hf.to_subtype
    have he : R = ∅ := by simp [R]
    rw [(planarRank_zero_iff g R).mpr he]
    simp [planarRank, hn, hf]
  · by_cases hc : CurveCovered g k
    · have hfin : R.Finite := finite_relative_frontier_on_curve_cover g hg hc hW
      simp only [planarRank, hn, ite_false, hf, hc, hfin, ite_true]
      split <;> decide
    · have hcov : CurveCovered g R := hb.mono (by
        rintro _ ⟨x,hx,rfl⟩
        exact continuous_subtype_val.frontier_preimage_subset w hx)
      simp only [planarRank, hn, ite_false, hf, hc, hcov, ite_true]
      repeat' first | split | decide

/-- A closed curve atlas for horizontal graph/subgraph descriptions, including vertical
endpoint fibers. It is not asserted that every definable planar region admits this atlas. -/
def arrangementCurve {M I : Type*} (f : I → M → M) : M ⊕ I → M → M × M
  | .inl a, x => (a,x)
  | .inr i, x => (x,f i x)

theorem arrangementCurve_closed {M I : Type*} [TopologicalSpace M] [T2Space M]
    (f : I → M → M) (hf : ∀ i, Continuous (f i)) (j : M ⊕ I) :
    Topology.IsClosedEmbedding (arrangementCurve f j) := by
  cases j with
  | inl a =>
    refine ⟨isEmbedding_prodMkRight a, ?_⟩
    have he : range (arrangementCurve f (.inl a)) = {x | x.1 = a} := by
      ext x; constructor
      · rintro ⟨z,rfl⟩; rfl
      · exact fun h => ⟨x.2, Prod.ext h.symm rfl⟩
    rw [he]; exact isClosed_eq continuous_fst continuous_const
  | inr i =>
    refine ⟨isEmbedding_graph (hf i), ?_⟩
    have he : range (arrangementCurve f (.inr i)) = {x | x.2 = f i x.1} := by
      ext x; constructor
      · rintro ⟨z,rfl⟩; rfl
      · exact fun h => ⟨x.1, Prod.ext rfl h.symm⟩
    rw [he]; exact isClosed_eq continuous_snd ((hf i).comp continuous_fst)

theorem CurveCovered.single {M X I : Type*} (g : I → M → X) (i : I) :
    CurveCovered g (range (g i)) := ⟨{i}, fun _ hy => ⟨i, by simp, hy⟩⟩

theorem CurveCovered.union {M X I : Type*} {g : I → M → X} {s t : Set X}
    (hs : CurveCovered g s) (ht : CurveCovered g t) : CurveCovered g (s ∪ t) := by
  classical
  obtain ⟨F,hF⟩ := hs
  obtain ⟨G,hG⟩ := ht
  refine ⟨F ∪ G, ?_⟩
  intro x hx
  rcases hx with h | h
  · obtain ⟨i,hi,hy⟩ := hF x h
    exact ⟨i, Finset.mem_union_left _ hi, hy⟩
  · obtain ⟨i,hi,hy⟩ := hG x h
    exact ⟨i, Finset.mem_union_right _ hi, hy⟩

inductive ArrangementCut {M I : Type*} [LinearOrder M] (f : I → M → M) : Set (M × M) → Prop
  | empty : ArrangementCut f ∅
  | left (a : M) : ArrangementCut f {p | p.1 < a}
  | right (a : M) : ArrangementCut f {p | a < p.1}
  | subgraph (i : I) : ArrangementCut f {p | p.2 < f i p.1}
  | supergraph (i : I) : ArrangementCut f {p | f i p.1 < p.2}
  | compl {s} : ArrangementCut f s → ArrangementCut f sᶜ
  | union {s t} : ArrangementCut f s → ArrangementCut f t → ArrangementCut f (s ∪ t)

theorem ArrangementCut.covered_frontier {M I : Type*} [LinearOrder M] [TopologicalSpace M]
    [OrderTopology M] {f : I → M → M} (hf : ∀ i, Continuous (f i)) {s : Set (M × M)}
    (hs : ArrangementCut f s) : CurveCovered (arrangementCurve f) (frontier s) := by
  induction hs with
  | empty => exact ⟨∅, by simp⟩
  | left a =>
    apply (CurveCovered.single _ (Sum.inl a)).mono
    intro x hx
    exact ⟨x.2, Prod.ext (frontier_lt_subset_eq continuous_fst continuous_const hx).symm rfl⟩
  | right a =>
    apply (CurveCovered.single _ (Sum.inl a)).mono
    intro x hx
    exact ⟨x.2, Prod.ext (frontier_lt_subset_eq continuous_const continuous_fst hx) rfl⟩
  | subgraph i =>
    apply (CurveCovered.single _ (Sum.inr i)).mono
    intro x hx
    exact ⟨x.1, Prod.ext rfl (frontier_lt_subset_eq continuous_snd ((hf i).comp continuous_fst) hx).symm⟩
  | supergraph i =>
    apply (CurveCovered.single _ (Sum.inr i)).mono
    intro x hx
    exact ⟨x.1, Prod.ext rfl (frontier_lt_subset_eq ((hf i).comp continuous_fst) continuous_snd hx)⟩
  | compl _ ih => simpa only [frontier_compl] using ih
  | @union s t _ _ ih jh =>
    apply (ih.union jh).mono
    intro x hx
    rcases frontier_union_subset s t hx with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2

theorem UnaryCells.univ {M : Type*} [LinearOrder M] : UnaryCells (Set.univ : Set M) := by
  simpa using (UnaryCells.empty (M := M)).compl

theorem UnaryCells.Iio {M : Type*} [LinearOrder M] (a : M) : UnaryCells (Set.Iio a) := by
  simpa using (UnaryCells.right a).compl

theorem UnaryCells.Ioi {M : Type*} [LinearOrder M] (a : M) : UnaryCells (Set.Ioi a) := by
  simpa using (UnaryCells.left a).compl

theorem ArrangementCut.unaryTrace {M I : Type*} [LinearOrder M] {f : I → M → M}
    (ht : ∀ i j, UnaryCells {x | f i x < f j x}) {s : Set (M × M)}
    (hs : ArrangementCut f s) (k : M ⊕ I) : UnaryCells ((arrangementCurve f k) ⁻¹' s) := by
  induction hs with
  | empty => exact UnaryCells.empty
  | left a =>
    cases k with
    | inl b =>
      by_cases H : b < a
      · simpa [arrangementCurve, preimage, H] using (UnaryCells.univ (M := M))
      · simpa [arrangementCurve, preimage, H] using (UnaryCells.empty (M := M))
    | inr i => exact UnaryCells.Iio a
  | right a =>
    cases k with
    | inl b =>
      by_cases H : a < b
      · simpa [arrangementCurve, preimage, H] using (UnaryCells.univ (M := M))
      · simpa [arrangementCurve, preimage, H] using (UnaryCells.empty (M := M))
    | inr i => exact UnaryCells.Ioi a
  | subgraph i =>
    cases k with
    | inl a => exact UnaryCells.Iio (f i a)
    | inr j => exact ht j i
  | supergraph i =>
    cases k with
    | inl a => exact UnaryCells.Ioi (f i a)
    | inr j => exact ht i j
  | compl _ ih => exact ih.compl
  | union _ _ ih jh => exact ih.union jh

theorem arrangement_rank_strict_drop {M I : Type*} [LinearOrder M] [TopologicalSpace M]
    [OrderTopology M] {f : I → M → M} (hf : ∀ i, Continuous (f i))
    (ht : ∀ i j, UnaryCells {x | f i x < f j x})
    {k w : Set (M × M)} (hw : ArrangementCut f w) (hk : planarRank (arrangementCurve f) k ≠ 0) :
    planarRank (arrangementCurve f) (Subtype.val '' frontier ((Subtype.val : k → M × M) ⁻¹' w)) <
      planarRank (arrangementCurve f) k :=
  planarRank_relative_drop _ (arrangementCurve_closed f hf) hk (hw.unaryTrace ht)
    (hw.covered_frontier hf)

/-- The proposed planar rank is not a disguised unary bound: no finite selection of
vertical fibers and single-valued graphs covers the plane over an infinite set. -/
theorem not_curveCovered_univ {M I : Type*} [Infinite M] (f : I → M → M) :
    ¬ CurveCovered (arrangementCurve f) Set.univ := by
  classical
  rintro ⟨t, ht⟩
  let z : M := Classical.ofNonempty
  let v : M ⊕ I → M := Sum.elim id (fun _ => z)
  obtain ⟨a, ha⟩ := (t.image v).exists_notMem
  let eval : M ⊕ I → M := Sum.elim (fun _ => z) (fun i => f i a)
  obtain ⟨b, hb⟩ := (t.image eval).exists_notMem
  obtain ⟨j, hj, y, he⟩ := ht (a,b) (mem_univ _)
  cases j with
  | inl c =>
    have e : c = a := congrArg Prod.fst he
    exact ha (Finset.mem_image.mpr ⟨Sum.inl c, hj, e⟩)
  | inr i =>
    have e : y = a := congrArg Prod.fst he
    have e' : f i y = b := congrArg Prod.snd he
    exact hb (Finset.mem_image.mpr ⟨Sum.inr i, hj, by change f i a = b; simpa only [← e] using e'⟩)

theorem planarRank_univ {M I : Type*} [Infinite M] (f : I → M → M) :
    planarRank (arrangementCurve f) Set.univ = 3 := by
  classical
  simp [planarRank, not_curveCovered_univ, infinite_univ]

end HigherToposTheory.OrderedFrontierRank
