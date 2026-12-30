module

public import HigherToposTheory.Chapter7.OrderedFrontierRanks

/-!
# Relative frontiers in the finite-arity order-comparison algebra

Model-side prerequisite for HTT Example 7.2.4.21 (IAS edition). For an arbitrary
subset of a finite power of a linear order with its order topology, measure its
size by finite covers by closed flats given by coordinate identifications and
parameter equalities. Pulling a Boolean combination of comparisons back to that
subset strictly lowers its shifted rank on the frontier. The empty set has rank
zero; the ambient space over an infinite order has rank `card I + 1`.

This file does not assume or prove quantifier elimination, o-minimal cell
decomposition, or the transfer to spaces of complete types.
-/

@[expose] public section

open Set Topology TopologicalSpace
namespace HigherToposTheory.OrderComparisonFrontiers

universe u v w
variable {I : Type u} {M : Type v}

abbrev Term (I : Type u) (M : Type v) := I ⊕ M

def valAt (t : Term I M) (x : I → M) : M := t.elim x id

structure Flat (I : Type u) (M : Type v) where
  free : Finset I
  expr : I → Term I M
  valid : ∀ j i, expr j = .inl i → i ∈ free
  fixed : ∀ i ∈ free, expr i = .inl i

def Flat.norm (P : Flat I M) (t : Term I M) : Term I M := t.elim P.expr Sum.inr

def Flat.carrier (P : Flat I M) : Set (I → M) := {x | ∀ j, x j = valAt (P.expr j) x}

theorem Flat.val_norm (P : Flat I M) {x : I → M} (h : x ∈ P.carrier) (q : Term I M) :
    valAt (P.norm q) x = valAt q x := by
  cases q with
  | inl j => exact (h j).symm
  | inr a => rfl

theorem Flat.norm_valid (P : Flat I M) (q : Term I M) {i : I}
    (hi : P.norm q = .inl i) : i ∈ P.free := by
  cases q with
  | inl j => exact P.valid j i hi
  | inr a => contradiction

theorem valAt_continuous [TopologicalSpace M] (q : Term I M) : Continuous (valAt q) := by
  cases q with
  | inl i => exact continuous_apply i
  | inr a => exact continuous_const

theorem Flat.isClosed [TopologicalSpace M] [T2Space M] (P : Flat I M) :
    IsClosed P.carrier := by
  change IsClosed {x : I → M | ∀ j, x j = valAt (P.expr j) x}
  rw [show {x : I → M | ∀ j, x j = valAt (P.expr j) x} =
    ⋂ j, {x | x j = valAt (P.expr j) x} by ext; simp]
  exact isClosed_iInter fun j => isClosed_eq (continuous_apply j) (valAt_continuous _)

def subst [DecidableEq I] (z : I) (v : Term I M) (t : Term I M) : Term I M :=
  match t with
  | .inl i => if i = z then v else .inl i
  | .inr a => .inr a

theorem val_subst [DecidableEq I] {z : I} {v : Term I M} {x : I → M} (hx : x z = valAt v x)
    (t : Term I M) : valAt (subst z v t) x = valAt t x := by
  cases t with
  | inl i =>
    by_cases hi : i = z
    · subst i; simpa [subst, valAt] using hx.symm
    · simp [subst, hi]
  | inr a => rfl

/-- Merge the free variable z with another normalized variable, or fix it to a constant. -/
def Flat.impose [DecidableEq I] (P : Flat I M) (z : I) (v : Term I M)
    (hv : ∀ i, v = .inl i → i ∈ P.free ∧ i ≠ z) : Flat I M where
  free := P.free.erase z
  expr j := subst z v (P.expr j)
  valid j i h := by
    cases he : P.expr j with
    | inr a => simp [he, subst] at h
    | inl k =>
      by_cases hz : k = z
      · rw [he] at h
        have hi : v = .inl i := by simpa [subst, hz] using h
        exact Finset.mem_erase.mpr ⟨(hv i hi).2, (hv i hi).1⟩
      · rw [he] at h
        have hi : k = i := by simpa [subst, hz] using h
        subst i
        exact Finset.mem_erase.mpr ⟨hz, P.valid j k he⟩
  fixed i hi := by
    obtain ⟨hz, hm⟩ := Finset.mem_erase.mp hi
    rw [P.fixed i hm]
    simp [subst, hz]

theorem Flat.mem_impose_iff [DecidableEq I] (P : Flat I M) (z : I) (hz : z ∈ P.free)
    (v : Term I M) (hv : ∀ i, v = .inl i → i ∈ P.free ∧ i ≠ z) (x : I → M) :
    x ∈ (P.impose z v hv).carrier ↔ x ∈ P.carrier ∧ x z = valAt v x := by
  constructor
  · intro h
    have f := h z
    change x z = valAt (subst z v (P.expr z)) x at f
    rw [P.fixed z hz] at f
    simp [subst] at f
    refine ⟨?_, f⟩
    intro j
    exact (h j).trans (val_subst f (P.expr j))
  · rintro ⟨h,f⟩ j
    exact (h j).trans (val_subst f _).symm

theorem Flat.impose_card_lt [DecidableEq I] (P : Flat I M) (z : I) (hz : z ∈ P.free)
    (v : Term I M) (hv : ∀ i, v = .inl i → i ∈ P.free ∧ i ≠ z) :
    (P.impose z v hv).free.card < P.free.card := Finset.card_erase_lt_of_mem hz

/-- A finite cover by closed flats of strictly smaller free-coordinate count. -/
def Lower (P : Flat I M) (s : Set (I → M)) : Prop :=
  ∃ F : Finset (Flat I M), (∀ Q ∈ F, Q.free.card < P.free.card) ∧
    ∀ x ∈ s, ∃ Q ∈ F, x ∈ Q.carrier

theorem Lower.empty (P : Flat I M) : Lower P ∅ := ⟨∅, by simp, by simp⟩

theorem Lower.mono {P : Flat I M} {s t : Set (I → M)} (h : Lower P t) (le : s ⊆ t) :
    Lower P s := by
  rcases h with ⟨F,hd,hF⟩
  exact ⟨F,hd,fun x hx ↦ hF x (le hx)⟩

theorem Lower.union {P : Flat I M} {s t : Set (I → M)} (hs : Lower P s) (ht : Lower P t) :
    Lower P (s ∪ t) := by
  classical
  rcases hs with ⟨F,hd,hF⟩
  rcases ht with ⟨G,he,hG⟩
  refine ⟨F ∪ G, fun Q hQ ↦ (Finset.mem_union.mp hQ).elim (hd Q) (he Q), ?_⟩
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨Q,hQ,hh⟩ := hF x hx
    exact ⟨Q, Finset.mem_union_left _ hQ, hh⟩
  · obtain ⟨Q,hQ,hh⟩ := hG x hx
    exact ⟨Q, Finset.mem_union_right _ hQ, hh⟩

theorem Lower.impose {P : Flat I M} (z : I) (hz : z ∈ P.free)
    (v : Term I M) (hv : ∀ i, v = .inl i → i ∈ P.free ∧ i ≠ z) {s : Set (I → M)}
    (hs : ∀ x ∈ s, x ∈ P.carrier ∧ x z = valAt v x) : Lower P s := by
  classical
  let Q := P.impose z v hv
  refine ⟨{Q}, ?_, fun x hx => ⟨Q, by simp, (P.mem_impose_iff z hz v hv x).2 (hs x hx)⟩⟩
  simpa [Q] using P.impose_card_lt z hz v hv

def cut [LT M] (l r : Term I M) : Set (I → M) := {x | valAt l x < valAt r x}

/-- Along any continuous map into one flat, the relative frontier of a strict
comparison lies in finitely many strictly lower-dimensional flats. If the two
terms agree on this chart the pulled-back cut is empty; if both are frozen
constants its pullback is empty or universal. -/
theorem atomic_drop {A : Type*} [TopologicalSpace A] [LinearOrder M] [TopologicalSpace M]
    [OrderTopology M] (P : Flat I M) (g : A → (I → M)) (hg : Continuous g)
    (hP : ∀ x, g x ∈ P.carrier) (l r : Term I M) :
    Lower P (g '' frontier (g ⁻¹' cut l r)) := by
  classical
  have orig (x : A) : x ∈ g ⁻¹' cut l r ↔ valAt (P.norm l) (g x) < valAt (P.norm r) (g x) := by
    rw [P.val_norm (hP x) l, P.val_norm (hP x) r]
    rfl
  by_cases hn : P.norm l = P.norm r
  · have hem : g ⁻¹' cut l r = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hh := (orig x).mp hx
      rw [hn] at hh
      exact (lt_irrefl _) hh
    simp only [hem, frontier_empty, image_empty]
    exact Lower.empty P
  have eqp (x : A) (hx : x ∈ frontier (g ⁻¹' cut l r)) :
      valAt (P.norm l) (g x) = valAt (P.norm r) (g x) := by
    rw [P.val_norm (hP x) l, P.val_norm (hP x) r]
    exact frontier_lt_subset_eq ((valAt_continuous l).comp hg) ((valAt_continuous r).comp hg) hx
  cases hl : P.norm l with
  | inl z =>
    refine Lower.impose z (P.norm_valid l hl) (P.norm r) (fun i hi ↦ ⟨P.norm_valid r hi, ?_⟩) ?_
    · rintro rfl
      exact hn (hl.trans hi.symm)
    · rintro _ ⟨x,hx,rfl⟩
      have hh := eqp x hx
      rw [hl] at hh
      exact ⟨hP x, hh⟩
  | inr a =>
    cases hr : P.norm r with
    | inl z =>
      refine Lower.impose z (P.norm_valid r hr) (.inr a) (fun i hi ↦ by contradiction) ?_
      rintro _ ⟨x,hx,rfl⟩
      have hh := eqp x hx
      rw [hl,hr] at hh
      exact ⟨hP x, hh.symm⟩
    | inr b =>
      by_cases hab : a < b
      · have huniv : g ⁻¹' cut l r = univ := by
          apply Set.eq_univ_iff_forall.mpr
          intro x
          apply (orig x).mpr
          rw [hl,hr]
          exact hab
        simp only [huniv, frontier_univ, image_empty]
        exact Lower.empty P
      · have hem : g ⁻¹' cut l r = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro x hx
          have hh := (orig x).mp hx
          rw [hl, hr] at hh
          exact hab hh
        simp only [hem, frontier_empty, image_empty]
        exact Lower.empty P


/-- Quantifier-free finite Boolean combinations of strict comparisons of any two
coordinates and parameters. Equality, weak inequalities and implications are thus
expressible without assuming any cell decomposition. -/
inductive OrderCut (I : Type u) (M : Type v) [LinearOrder M] : Set (I → M) → Prop
  | empty : OrderCut I M ∅
  | atom (l r : Term I M) : OrderCut I M (cut l r)
  | compl {s} : OrderCut I M s → OrderCut I M sᶜ
  | union {s t} : OrderCut I M s → OrderCut I M t → OrderCut I M (s ∪ t)

theorem OrderCut.chart_drop {A : Type*} [TopologicalSpace A] [LinearOrder M] [TopologicalSpace M]
    [OrderTopology M] {s : Set (I → M)} (hs : OrderCut I M s)
    (P : Flat I M) (g : A → (I → M)) (hg : Continuous g) (hP : ∀ x, g x ∈ P.carrier) :
    Lower P (g '' frontier (g ⁻¹' s)) := by
  induction hs with
  | empty => simpa using Lower.empty P
  | atom l r => exact atomic_drop P g hg hP l r
  | compl h ih => simpa only [preimage_compl, frontier_compl] using ih
  | @union s t h j ih jh =>
    apply (ih.union jh).mono
    rintro _ ⟨x,hx,rfl⟩
    rw [preimage_union] at hx
    rcases frontier_union_subset _ _ hx with hp | hp
    · exact Or.inl ⟨x,hp.1,rfl⟩
    · exact Or.inr ⟨x,hp.2,rfl⟩

/-- Rank bound shifted by one: a nonempty zero-free-coordinate flat has bound 1;
a bound of 0 forces the set to be empty. -/
def Bound (d : Nat) (S : Set (I → M)) : Prop :=
  ∃ F : Finset (Flat I M), (∀ Q ∈ F, Q.free.card < d) ∧ ∀ x ∈ S, ∃ Q ∈ F, x ∈ Q.carrier

theorem bound_zero_iff (S : Set (I → M)) : Bound 0 S ↔ S = ∅ := by
  constructor
  · rintro ⟨F,h,hF⟩
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨Q,hQ,_⟩ := hF x hx
    exact (Nat.not_lt_zero _) (h Q hQ)
  · rintro rfl
    exact ⟨∅, by simp, by simp⟩

theorem Bound.mono_set {d : Nat} {S V : Set (I → M)} (h : Bound d S) (le : V ⊆ S) : Bound d V := by
  obtain ⟨F,hF,hit⟩ := h
  exact ⟨F,hF,fun x hx ↦ hit x (le hx)⟩

theorem OrderCut.relative_drop [LinearOrder M] [TopologicalSpace M] [OrderTopology M]
    (k : Set (I → M)) {s : Set (I → M)} (hs : OrderCut I M s) {d : Nat}
    (hk : Bound (d+1) k) :
    Bound d (Subtype.val '' frontier ((Subtype.val : k → (I → M)) ⁻¹' s)) := by
  classical
  obtain ⟨F,hF,hk⟩ := hk
  let S (Q : F) : Set k := (Subtype.val : k → (I → M)) ⁻¹' Q.val.carrier
  let p (Q : F) := (Subtype.val : S Q → k)
  let g (Q : F) := (Subtype.val : k → (I → M)) ∘ p Q
  have cont (Q : F) : Continuous (g Q) := continuous_subtype_val.comp continuous_subtype_val
  have hin (Q : F) (x : S Q) : g Q x ∈ Q.val.carrier := x.property
  have lower (Q : F) := hs.chart_drop Q.val (g Q) (cont Q) (hin Q)
  choose G hd cover using lower
  refine ⟨F.attach.biUnion G, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨P,_,hm⟩ := Finset.mem_biUnion.mp hQ
    exact (hd P Q hm).trans_le (Nat.le_of_lt_succ (hF _ P.property))
  · rintro _ ⟨x,hx,rfl⟩
    have H := HigherToposTheory.OrderedFrontierRank.frontier_subset_images_closed_cover p
      (fun Q ↦ (Q.val.isClosed.preimage continuous_subtype_val).isClosedEmbedding_subtypeVal.isClosedMap)
      (fun _ => continuous_subtype_val) (fun x ↦ by
        obtain ⟨Q,hQ,hx⟩ := hk x.val x.property
        exact ⟨⟨Q,hQ⟩,⟨x,hx⟩,rfl⟩) ((Subtype.val : k → (I → M)) ⁻¹' s)
    obtain ⟨P, hp⟩ := mem_iUnion.mp (H hx)
    obtain ⟨y, hy, rfl⟩ := hp
    obtain ⟨Q, hQ, hxy⟩ := cover P (g P y) ⟨y, hy, rfl⟩
    exact ⟨Q, Finset.mem_biUnion.mpr ⟨P, Finset.mem_attach _ _, hQ⟩, hxy⟩


def Flat.total (I : Type u) (M : Type v) [Fintype I] : Flat I M where
  free := Finset.univ
  expr i := Sum.inl i
  valid := by simp
  fixed := by simp

theorem bound_card [Fintype I] (S : Set (I → M)) : Bound (Fintype.card I + 1) S := by
  classical
  let P := Flat.total I M
  refine ⟨{P}, ?_, fun x _ ↦ ⟨P, by simp, fun j ↦ rfl⟩⟩
  simp [P, Flat.total]

noncomputable def rank [Fintype I] (S : Set (I → M)) : Nat := by
  classical exact Nat.find (⟨_,bound_card S⟩ : ∃ d, Bound d S)

theorem bound_rank [Fintype I] (S : Set (I → M)) : Bound (rank S) S := by
  classical exact Nat.find_spec (p := fun d ↦ Bound d S) ⟨_,bound_card S⟩

theorem rank_le [Fintype I] {S : Set (I → M)} {d : Nat} (h : Bound d S) : rank S ≤ d := by
  classical exact Nat.find_min' (p := fun d ↦ Bound d S) ⟨_,bound_card S⟩ h

theorem rank_zero_iff [Fintype I] (S : Set (I → M)) : rank S = 0 ↔ S = ∅ := by
  constructor
  · intro he
    exact (bound_zero_iff S).mp (he ▸ bound_rank S)
  · intro he
    exact Nat.eq_zero_of_le_zero (rank_le ((bound_zero_iff S).mpr he))

theorem OrderCut.rank_strict_drop [Fintype I] [LinearOrder M] [TopologicalSpace M]
    [OrderTopology M] (k : Set (I → M)) {s : Set (I → M)} (hs : OrderCut I M s)
    (hk : rank k ≠ 0) :
    rank (Subtype.val '' frontier ((Subtype.val : k → (I → M)) ⁻¹' s)) < rank k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hbd : Bound (d+1) k := by simpa only [hd] using bound_rank k
  rw [hd]
  exact Nat.lt_succ_of_le (rank_le (hs.relative_drop k hbd))

theorem rank_univ_le [Fintype I] :
    rank (univ : Set (I → M)) ≤ Fintype.card I + 1 := rank_le (bound_card _)


private def termLiterals (t : Term I M) : Finset M :=
  t.elim (fun _ ↦ ∅) (fun a ↦ {a})

/-- A tuple of distinct fresh values escapes every finite family of proper flats. -/
theorem not_bound_univ_card [Fintype I] [Infinite M] :
    ¬ Bound (Fintype.card I) (univ : Set (I → M)) := by
  classical
  rintro ⟨F,small,cover⟩
  let C := F.biUnion fun P ↦ Finset.univ.biUnion fun i ↦ termLiterals (P.expr i)
  let V := (C : Set M)ᶜ
  have : Infinite V := C.finite_toSet.infinite_compl.to_subtype
  let e := Infinite.natEmbedding V
  let x : I → M := fun i ↦ (e (Fintype.equivFin I i).val).val
  have inj : Function.Injective x := Subtype.val_injective.comp
    (e.injective.comp (Fin.val_injective.comp (Fintype.equivFin I).injective))
  obtain ⟨P, hP, hx⟩ := cover x (mem_univ _)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := P.free) (t := Finset.univ)
    (by simpa using small P hP)
  have he := hx j
  cases h : P.expr j with
  | inl i =>
    rw [h] at he
    have eq : j = i := inj he
    exact hj (eq ▸ P.valid j i h)
  | inr a =>
    rw [h] at he
    have ha : a ∈ C := Finset.mem_biUnion.mpr ⟨P,hP,
      Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,by simp [h,termLiterals]⟩⟩
    have hm : x j ∈ C := by rw [show x j = a from he]; exact ha
    exact (e (Fintype.equivFin I j).val).property hm

/-- Over an infinite coefficient order the ambient bound is sharp, also in arity zero. -/
theorem rank_univ [Fintype I] [Infinite M] :
    rank (univ : Set (I → M)) = Fintype.card I + 1 := by
  apply Nat.le_antisymm rank_univ_le
  by_contra! h
  have hb := bound_rank (univ : Set (I → M))
  obtain ⟨F,hd,hit⟩ := hb
  exact not_bound_univ_card (I:=I) (M:=M)
    ⟨F,fun P hP ↦ (hd P hP).trans_le (Nat.le_of_lt_succ h),hit⟩

end HigherToposTheory.OrderComparisonFrontiers
