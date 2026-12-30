module

public import HigherToposTheory.Chapter7.InductiveAndInverseLimitDim
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Compactness.Lindelof

/-!
# Dimension-one comparison for separable metrizable spaces

For the first positive-dimensional case of [HTT Remark 7.2.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=756),
the bounds `ind ≤ 1` and `Ind ≤ 1` coincide. Countably many closed zero-dimensional
pieces can be handled by successive clopen separation; a countable two-colored open
cover controls the frontier in the positive-dimensional case. This does not assert
a converse from covering dimension or the comparison in all dimensions.
Adapted from the Lean proof supplied on Hub work unit #3730.
-/

public section
open Set TopologicalSpace
universe u

namespace HigherToposTheory.InductiveDimension
variable {X : Type u} [TopologicalSpace X]

/-- Every disjoint closed pair admits a separating clopen neighborhood. -/
@[expose]
def Sep0 (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
    ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ B ⊆ Uᶜ

private structure Pair (X : Type u) [TopologicalSpace X] where
  a : Set X
  b : Set X
  ca : IsClosed a
  cb : IsClosed b
  dis : Disjoint a b

private theorem enlarge [NormalSpace X] (s : Pair X) (C : Set X)
    (hC : IsClosed C) (h0 : Sep0 C) :
    ∃ t : Pair X, s.a ⊆ interior t.a ∧ s.b ⊆ interior t.b ∧ C ⊆ t.a ∪ t.b := by
  let f : C → X := Subtype.val
  have cf : Continuous f := continuous_subtype_val
  obtain ⟨P, hP, hA, hB⟩ := h0 (f ⁻¹' s.a) (f ⁻¹' s.b)
    (s.ca.preimage cf) (s.cb.preimage cf) (s.dis.preimage f)
  let A := s.a ∪ f '' P
  let B := s.b ∪ f '' Pᶜ
  have cA : IsClosed A := s.ca.union (hC.isClosedMap_subtype_val _ hP.isClosed)
  have cB : IsClosed B := s.cb.union (hC.isClosedMap_subtype_val _ hP.isOpen.isClosed_compl)
  have d : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hx hy
    rcases hx with ha | ⟨p,hp,rfl⟩ <;> rcases hy with hb | ⟨q,hq,e⟩
    · exact Set.disjoint_left.mp s.dis ha hb
    · exact hq (hA (show f q ∈ s.a by rwa [e]))
    · exact hB hb hp
    · exact hq ((Subtype.val_injective e) ▸ hp)
  obtain ⟨U, uo, au, cub⟩ := normal_exists_closure_subset cA cB.isOpen_compl
    (fun _ ha hb => Set.disjoint_left.mp d ha hb)
  obtain ⟨V, vo, bv, cvu⟩ := normal_exists_closure_subset cB isClosed_closure.isOpen_compl
    (fun _ hb hu => cub hu hb)
  refine ⟨⟨closure U, closure V, isClosed_closure, isClosed_closure,
    Set.disjoint_left.mpr (fun _ hu hv => cvu hv hu)⟩, ?_, ?_, ?_⟩
  · exact fun x hx => interior_mono (subset_closure : U ⊆ closure U)
      (show x ∈ interior U by rw [uo.interior_eq]; exact au (Or.inl hx))
  · exact fun x hx => interior_mono (subset_closure : V ⊆ closure V)
      (show x ∈ interior V by rw [vo.interior_eq]; exact bv (Or.inl hx))
  · intro x hx
    let p : C := ⟨x,hx⟩
    by_cases h : p ∈ P
    · exact Or.inl (subset_closure (au (Or.inr ⟨p,h,rfl⟩)))
    · exact Or.inr (subset_closure (bv (Or.inr ⟨p,h,rfl⟩)))

/-- A normal space covered by countably many closed clopen-separating subspaces
is itself clopen-separating. -/
theorem sep0_closed_iUnion [NormalSpace X] (C : ℕ → Set X)
    (hc : ∀ i, IsClosed (C i)) (cov : ∀ x, ∃ i, x ∈ C i) (h0 : ∀ i, Sep0 (C i)) : Sep0 X := by
  classical
  intro A B hA hB d
  let st : ℕ → Pair X := Nat.rec ⟨A,B,hA,hB,d⟩
    (fun n p => (enlarge p (C n) (hc n) (h0 n)).choose)
  have step (n : ℕ) : (st n).a ⊆ interior (st (n+1)).a ∧
      (st n).b ⊆ interior (st (n+1)).b ∧ C n ⊆ (st (n+1)).a ∪ (st (n+1)).b :=
    (enlarge (st n) (C n) (hc n) (h0 n)).choose_spec
  have ma : Monotone (fun n => (st n).a) :=
    monotone_nat_of_le_succ fun n => (step n).1.trans interior_subset
  have mb : Monotone (fun n => (st n).b) :=
    monotone_nat_of_le_succ fun n => (step n).2.1.trans interior_subset
  let U := ⋃ n, (st n).a
  let V := ⋃ n, (st n).b
  have op (v : ℕ → Set X) (hv : ∀ n, v n ⊆ interior (v (n+1))) : IsOpen (⋃ n, v n) := by
    have e : (⋃ n, v n) = ⋃ n, interior (v n) := by
      apply Set.Subset.antisymm
      · exact iUnion_subset fun n => (hv n).trans (subset_iUnion (fun i => interior (v i)) (n+1))
      · exact iUnion_subset fun n => interior_subset.trans (subset_iUnion _ n)
    exact e ▸ isOpen_iUnion (fun _ => isOpen_interior)
  have dis : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact Set.disjoint_left.mp (st (max i j)).dis (ma (le_max_left i j) hi)
      (mb (le_max_right i j) hj)
  have union : Uᶜ = V := by
    ext x
    refine ⟨fun hx => ?_, fun hv hu => Set.disjoint_left.mp dis hu hv⟩
    obtain ⟨n, hn⟩ := cov x
    rcases (step n).2.2 hn with ha | hb
    · exact False.elim (hx (mem_iUnion.mpr ⟨n+1, ha⟩))
    · exact mem_iUnion.mpr ⟨n+1, hb⟩
  refine ⟨U, ⟨isOpen_compl_iff.mp ?_, op _ (fun n => (step n).1)⟩,
    subset_iUnion (fun n => (st n).a) 0, ?_⟩
  · rw [union]
    exact op _ (fun n => (step n).2.1)
  · rw [union]
    exact subset_iUnion (fun n => (st n).b) 0

/-- Separate the two closed sides of a two-colour countable open cover; every
new boundary point already belongs to the boundary of some cover element. -/
theorem controlled_separator {A B : Set X} (v : ℕ → Set X) (b : ℕ → Bool)
    (op : ∀ i, IsOpen (v i)) (cover : ∀ x, ∃ i, x ∈ v i)
    (protectA : ∀ i, b i = false → Disjoint (closure (v i)) A)
    (protectB : ∀ i, b i = true → Disjoint (closure (v i)) B) :
    ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧ B ⊆ Uᶜ ∧ frontier U ⊆ ⋃ i, frontier (v i) := by
  classical
  let E (n : ℕ) (i : Fin n) : Set X := if b i ≠ b n then closure (v i) else ∅
  let T (n : ℕ) := v n \ ⋃ i : Fin n, E n i
  have hT (n) : IsOpen (T n) := by
    apply (op n).sdiff
    apply isClosed_iUnion_of_finite
    intro i
    dsimp only [E]
    split <;> first | exact isClosed_closure | exact isClosed_empty
  have trim {n : ℕ} {x : X} (hx : x ∈ v n)
      (s : ∀ i < n, b i ≠ b n → x ∉ closure (v i)) : x ∈ T n := by
    refine ⟨hx, fun he => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp he
    by_cases h : b i ≠ b n
    · exact s i i.isLt h (by simpa [E,h] using hi)
    · change _ ∈ (if b i ≠ b n then _ else (∅ : Set X)) at hi
      rw [ite_eq_right h] at hi
      exact hi
  let W (c : Bool) := ⋃ n : {i : ℕ // b i = c}, T n.val
  have hW (c : Bool) : IsOpen (W c) := isOpen_iUnion (fun i => hT i.val)
  have incompat {i j : ℕ} (hlt : i < j) (h : b i ≠ b j) :
      Disjoint (T i) (T j) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    apply hy.2
    apply mem_iUnion.mpr
    exact ⟨⟨i,hlt⟩, by simpa [E,h] using (subset_closure hx.1 : x ∈ closure (v i))⟩
  have d : Disjoint (W true) (W false) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    have h : b i.val ≠ b j.val := by simp [i.property, j.property]
    rcases lt_trichotomy i.val j.val with hlt|he|hgt
    · exact Set.disjoint_left.mp (incompat hlt h) hi hj
    · exact h (congrArg b he)
    · exact Set.disjoint_left.mp (incompat hgt h.symm) hj hi
  have incl {D : Set X} {c : Bool} (hD : ∀ i, b i ≠ c → Disjoint (closure (v i)) D) :
      D ⊆ W c := by
    intro x hx
    obtain ⟨n, hn⟩ := cover x
    have hncol : b n = c := by
      by_contra h
      exact Set.disjoint_left.mp (hD n h) (subset_closure hn) hx
    apply mem_iUnion.mpr
    refine ⟨⟨n,hncol⟩, trim hn ?_⟩
    intro i _ h hc
    exact Set.disjoint_left.mp (hD i (by rwa [← hncol])) hc hx
  have hAc : A ⊆ W true := incl (fun i hi => protectA i (by cases e : b i <;> simp_all))
  have hBc : B ⊆ W false := incl (fun i hi => protectB i (by cases e : b i <;> simp_all))
  refine ⟨W true,hW true,hAc, fun _ hx hu => Set.disjoint_left.mp d hu (hBc hx), ?_⟩
  intro x hx
  by_contra h
  have hnf (i : ℕ) : x ∉ frontier (v i) := fun hi => h (mem_iUnion.mpr ⟨i,hi⟩)
  let n := Nat.find (cover x)
  have hxT : x ∈ T n := by
    apply trim (Nat.find_spec (cover x))
    intro i hi _ hc
    exact hnf i (by rw [(op i).frontier_eq]; exact ⟨hc,Nat.find_min (cover x) hi⟩)
  have hxW : x ∈ W (b n) := mem_iUnion.mpr ⟨⟨n,rfl⟩, hxT⟩
  cases e : b n with
  | false => exact Set.disjoint_left.mp (d.frontier_left (hW false)) hx (e ▸ hxW)
  | true =>
    rw [(hW true).frontier_eq] at hx
    exact hx.2 (e ▸ hxW)

/-- Produce the countable frontier cover from arbitrarily small open
neighbourhoods satisfying a property of their ambient frontier. -/
theorem frontier_cover_of_basis [RegularSpace X] [LindelofSpace X] [Nonempty X]
    (P : Set X → Prop)
    (basis : ∀ x (O : Set X), IsOpen O → x ∈ O →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ P (frontier V))
    {A B : Set X} (ca : IsClosed A) (cb : IsClosed B) (d : Disjoint A B) :
    ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧ B ⊆ Uᶜ ∧
      ∃ v : ℕ → Set X, (∀ i, P (frontier (v i))) ∧ frontier U ⊆ ⋃ i, frontier (v i) := by
  classical
  have shrink (x : X) (O : Set X) (ho : IsOpen O) (hx : x ∈ O) :
      ∃ V, IsOpen V ∧ x ∈ V ∧ closure V ⊆ O ∧ P (frontier V) := by
    obtain ⟨F, hf, cf, hfo⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hx)
    obtain ⟨V, hv, hVx, hVF, hp⟩ := basis x (interior F) isOpen_interior (mem_interior_iff_mem_nhds.mpr hf)
    exact ⟨V, hv, hVx,(closure_minimal (hVF.trans interior_subset) cf).trans hfo,hp⟩
  let side (x : X) : Bool := decide (x ∈ A)
  have colored (x : X) : ∃ V, IsOpen V ∧ x ∈ V ∧ P (frontier V) ∧
      (side x = false → Disjoint (closure V) A) ∧ (side x = true → Disjoint (closure V) B) := by
    by_cases h : x ∈ A
    · obtain ⟨V,ho,hx,hs,hp⟩ := shrink x Bᶜ cb.isOpen_compl (Set.disjoint_left.mp d h)
      exact ⟨V,ho,hx,hp,by simp [side,h],fun _ => Set.disjoint_left.mpr (fun _ hy => hs hy)⟩
    · obtain ⟨V,ho,hx,hs,hp⟩ := shrink x Aᶜ ca.isOpen_compl h
      exact ⟨V,ho,hx,hp,fun _ => Set.disjoint_left.mpr (fun _ hy => hs hy),by simp [side,h]⟩
  choose V Vo Vx VP VA VB using colored
  obtain ⟨f,hf⟩ := isLindelof_univ.indexed_countable_subcover V Vo
    (fun x _ => mem_iUnion.mpr ⟨x,Vx x⟩)
  obtain ⟨U,ho,ha,hb,hfront⟩ := controlled_separator (fun n => V (f n)) (fun n => side (f n))
    (fun n => Vo (f n)) (fun x => mem_iUnion.mp (hf (mem_univ x))) (fun n => VA (f n)) (fun n => VB (f n))
  exact ⟨U,ho,ha,hb,_,fun n => VP (f n),hfront⟩

/-- Clopen separation passes to a closed subspace. -/
theorem sep0_closedEmbedding {Y : Type u} [TopologicalSpace Y]
    {f : Y → X} (hf : Topology.IsClosedEmbedding f) (h : Sep0 X) : Sep0 Y := by
  intro A B ca cb d
  obtain ⟨V, hV, ha, hb⟩ := h (f '' A) (f '' B) (hf.isClosedMap _ ca)
    (hf.isClosedMap _ cb) ((disjoint_image_iff hf.injective).mpr d)
  exact ⟨f ⁻¹' V, hV.preimage hf.continuous, fun x hx => ha ⟨x,hx,rfl⟩,
    fun x hx => hb ⟨x,hx,rfl⟩⟩

/-- The clopen separation criterion is the Book's bound `Ind ≤ 0`. -/
theorem sep0_iff_large_zero : Sep0 X ↔ HasLargeInductiveDimLE X 0 := by
  constructor
  · intro h K V ck ov kv
    obtain ⟨U,hu,hk,hv⟩ := h K Vᶜ ck ov.isClosed_compl (Set.disjoint_left.mpr (fun _ hx h => h (kv hx)))
    exact ⟨U,hu.isOpen,hk,fun x hx => by by_contra hh; exact hv hh hx,hu.frontier_eq⟩
  · intro h A B ca cb d
    obtain ⟨V,vo,ha,hb,hf⟩ := h A Bᶜ ca cb.isOpen_compl (fun _ hx => Set.disjoint_left.mp d hx)
    exact ⟨V,isClopen_iff_frontier_eq_empty.mpr hf,ha,fun x hx hv => hb hv hx⟩

/-- First positive-dimensional small/large comparison; no claim of a covering
dimension converse and no induction in all dimensions. -/
theorem small_one_iff_large_one [MetrizableSpace X] [SeparableSpace X] :
    HasSmallInductiveDimLE X 1 ↔ HasLargeInductiveDimLE X 1 := by
  let : UniformSpace X := TopologicalSpace.pseudoMetrizableSpaceUniformity X
  have : (uniformity X).IsCountablyGenerated := pseudoMetrizableSpaceUniformity_countably_generated X
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  refine ⟨fun h => ?_, HasLargeInductiveDimLE.hasSmallInductiveDimLE⟩
  cases isEmpty_or_nonempty X with
  | inl hempty => exact HasLargeInductiveDimLE.of_isEmpty 1
  | inr hne =>
    intro K O ck oo incl
    obtain ⟨U,uo,ku,ou,v,h0,cover⟩ := frontier_cover_of_basis
      (fun F => HasSmallInductiveDimLE F 0) h ck oo.isClosed_compl
      (Set.disjoint_left.mpr (fun _ hx hc => hc (incl hx)))
    refine ⟨U,uo,ku,fun x hx => by by_contra ho; exact ou ho hx,sep0_iff_large_zero.mp ?_⟩
    let C (n : ℕ) : Set (frontier U) := Subtype.val ⁻¹' frontier (v n)
    have cC (n) : IsClosed (C n) := isClosed_frontier.preimage continuous_subtype_val
    apply sep0_closed_iUnion C cC
    · intro x
      obtain ⟨i, hi⟩ := mem_iUnion.mp (cover x.property)
      exact ⟨i,hi⟩
    intro n
    let f : C n → frontier (v n) := fun x => ⟨x.val.val, x.property⟩
    have emb : Topology.IsClosedEmbedding f := by
      apply (isClosed_frontier (s := v n)).isClosedEmbedding_subtypeVal.of_comp_iff.mp
      change Topology.IsClosedEmbedding ((Subtype.val : frontier U → X) ∘ (Subtype.val : C n → frontier U))
      exact isClosed_frontier.isClosedEmbedding_subtypeVal.comp (cC n).isClosedEmbedding_subtypeVal
    apply sep0_closedEmbedding emb
    exact sep0_iff_large_zero.mpr ((hasSmallInductiveDimLE_zero_iff_hasLargeInductiveDimLE_zero_of_lindelof _).mp (h0 n))

/-- Countable closed sum in the Book's own large inductive dimension predicate. -/
theorem large_zero_of_countable_closed_cover [NormalSpace X] (C : ℕ → Set X)
    (hc : ∀ n, IsClosed (C n)) (cov : Set.univ ⊆ ⋃ n, C n)
    (h : ∀ n, HasLargeInductiveDimLE (C n) 0) : HasLargeInductiveDimLE X 0 :=
  sep0_iff_large_zero.mp (sep0_closed_iUnion C hc
    (fun x => Set.mem_iUnion.mp (cov (Set.mem_univ x))) (fun n => sep0_iff_large_zero.mpr (h n)))

end HigherToposTheory.InductiveDimension
