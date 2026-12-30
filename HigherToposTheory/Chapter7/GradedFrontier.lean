module
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Data.Finset.Lattice.Fold

/-! The relative frontier on the *original* subspace, not the ambient frontier of
the trace. The trace identity below is the finite-topology helper of Hub #3678.
The two interfaces in this file are independent of the model-theory imports. -/
@[expose] public section
open Set Topology
namespace HigherToposTheory.GradedFrontier
variable {X : Type*} [TopologicalSpace X]

def trace (K A : Set X) : Set X := Subtype.val '' frontier ((Subtype.val : K → X) ⁻¹' A)

theorem trace_eq (K A : Set X) : trace K A = K ∩ (closure (A ∩ K) ∩ closure (Aᶜ ∩ K)) := by
  have ei (Q : Set X) : (Subtype.val : K → X) '' (Subtype.val ⁻¹' Q) = Q ∩ K := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe]
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [frontier_eq_closure_inter_closure] at hp
    refine ⟨p.2, ?_, ?_⟩
    · simpa only [ei] using closure_subtype.mp hp.1
    · simpa only [← preimage_compl, ei] using closure_subtype.mp hp.2
  · rintro ⟨hK,h₁,h₂⟩
    refine ⟨⟨x,hK⟩,?_,rfl⟩
    rw [frontier_eq_closure_inter_closure]
    constructor
    · apply closure_subtype.mpr; simpa only [ei] using h₁
    · apply closure_subtype.mpr; simpa only [← preimage_compl, ei] using h₂

def outer (S : Set X) : Set X := closure S \ S

theorem trace_subset_outer_pair (K A : Set X) :
    trace K A ⊆ outer (A ∩ K) ∪ outer (Aᶜ ∩ K) := by
  intro x hx
  rw [trace_eq] at hx
  by_cases h : x ∈ A
  · exact Or.inr ⟨hx.2.2, fun z ↦ z.1 h⟩
  · exact Or.inl ⟨hx.2.1, fun z ↦ h z.1⟩

/-- Standard ambient inputs. Rank is shifted so that 0 is exactly the empty set;
only *definable* sets need to satisfy the rank axioms. No relative/subspace
frontier is an input, and a full ambient frontier is not required to drop. -/
structure DefinableRank (X : Type*) [TopologicalSpace X] where
  Def : Set X → Prop
  empty : Def ∅
  compl : ∀ {S}, Def S → Def Sᶜ
  inter : ∀ {S T}, Def S → Def T → Def (S ∩ T)
  union : ∀ {S T}, Def S → Def T → Def (S ∪ T)
  cl : ∀ {S}, Def S → Def (closure S)
  r : Set X → Nat
  zero_iff : ∀ S, Def S → (r S = 0 ↔ S = ∅)
  mono : ∀ {S T}, Def S → Def T → S ⊆ T → r S ≤ r T
  max_union : ∀ {S T}, Def S → Def T → r (S ∪ T) ≤ max (r S) (r T)

structure TameRank (X : Type*) [TopologicalSpace X] extends DefinableRank X where
  outer_lt : ∀ S, Def S → S.Nonempty → r (outer S) < r S

theorem TameRank.outer_def (D : TameRank X) {S : Set X} (h : D.Def S) : D.Def (outer S) :=
  D.inter (D.cl h) (D.compl h)

theorem TameRank.relative_drop (D : TameRank X) (K A : Set X) (hK : D.Def K) (hA : D.Def A)
    (hp : D.r K ≠ 0) : D.r (trace K A) < D.r K := by
  have hS := D.inter hA hK
  have hT := D.inter (D.compl hA) hK
  have extremum (S : Set X) (h : D.Def S) (sub : S ⊆ K) : D.r (outer S) < D.r K := by
    rcases S.eq_empty_or_nonempty with e | ne
    · have ez : outer S = ∅ := by simp [outer,e]
      rw [(D.zero_iff _ (D.outer_def h)).mpr ez]
      exact Nat.pos_of_ne_zero hp
    · exact (D.outer_lt S h ne).trans_le (D.mono h hK sub)
  have htrace : D.Def (trace K A) := by rw [trace_eq]; exact D.inter hK (D.inter (D.cl hS) (D.cl hT))
  exact (D.mono htrace (D.union (D.outer_def hS) (D.outer_def hT)) (trace_subset_outer_pair _ _)).trans_lt
    ((D.max_union (D.outer_def hS) (D.outer_def hT)).trans_lt
      (max_lt (extremum _ hS inter_subset_right) (extremum _ hT inter_subset_right)))

variable {J : Type*}

/-- Finite graded frontier incidence, required only for distinct strata actually
meeting the closure. No smoothness, definability or regular cell structure assumed. -/
structure Stratification (X J : Type*) [TopologicalSpace X] where
  tag : X → J
  weight : J → Nat
  lower : ∀ {x j}, x ∈ closure {y | tag y = j} → tag x ≠ j → weight (tag x) < weight j

noncomputable def Stratification.rank [Fintype J] (p : Stratification X J) (K : Set X) : Nat := by
  classical exact Finset.univ.sup fun j ↦ if ∃ x ∈ K, p.tag x = j then p.weight j + 1 else 0

theorem Stratification.rank_le_iff [Fintype J] (p : Stratification X J) (K : Set X) (d : Nat) :
    p.rank K ≤ d ↔ ∀ x ∈ K, p.weight (p.tag x) < d := by
  classical
  constructor
  · intro h x hx
    have hs := @Finset.le_sup _ _ _ _ (s := Finset.univ)
      (f := fun j ↦ if ∃ y ∈ K, p.tag y = j then p.weight j + 1 else 0) _ (Finset.mem_univ (p.tag x))
    apply Nat.lt_of_succ_le
    simpa [show ∃ y ∈ K, p.tag y = p.tag x from ⟨x,hx,rfl⟩] using hs.trans h
  · intro h
    apply Finset.sup_le
    intro j _
    split_ifs with hit
    · obtain ⟨x,hx,rfl⟩ := hit
      exact h x hx
    · exact Nat.zero_le _

theorem Stratification.rank_zero_iff [Fintype J] (p : Stratification X J) (K : Set X) :
    p.rank K = 0 ↔ K = ∅ := by
  rw [← Nat.le_zero, p.rank_le_iff]
  simp [Set.eq_empty_iff_forall_notMem]

private theorem closure_pick [Finite J] (p : Stratification X J) (D : Set X) {x : X}
    (hx : x ∈ closure D) :
    ∃ j, x ∈ closure {y | p.tag y = j} ∧ ∃ y ∈ D, p.tag y = j := by
  have de : D = ⋃ j, D ∩ {y | p.tag y = j} := by ext y; simp
  rw [de,closure_iUnion_of_finite] at hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  obtain ⟨y,hy⟩ := (Set.nonempty_of_mem hj).of_closure
  exact ⟨j,closure_mono inter_subset_right hj,y,hy.1,hy.2⟩

theorem Stratification.exists_higher_at_trace [Finite J] (p : Stratification X J) (K : Set X)
    (C : Set J) {x : X} (hx : x ∈ trace K (p.tag ⁻¹' C)) :
    ∃ y ∈ K, p.weight (p.tag x) < p.weight (p.tag y) := by
  rw [trace_eq] at hx
  have select (V : Set J) (hne : p.tag x ∉ V) (hcl : x ∈ closure ((p.tag ⁻¹' V) ∩ K)) :
      ∃ y ∈ K, p.weight (p.tag x) < p.weight (p.tag y) := by
    obtain ⟨j,hj,y,hy,he⟩ := closure_pick p _ hcl
    refine ⟨y,hy.2,?_⟩
    rw [he]
    exact p.lower hj (fun eq ↦ hne ((eq.trans he.symm) ▸ hy.1))
  by_cases hc : p.tag x ∈ C
  · exact select Cᶜ (by simpa using hc) hx.2.2
  · exact select C hc hx.2.1

/-- K need not be closed, definable or a union of strata. Only the cutting set is
required to be constant on each stratum. -/
theorem Stratification.relative_drop [Fintype J] (p : Stratification X J) (K : Set X) (C : Set J)
    (hn : p.rank K ≠ 0) : p.rank (trace K (p.tag ⁻¹' C)) < p.rank K := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h : ∀ y ∈ K, p.weight (p.tag y) < d+1 := (p.rank_le_iff _ _).mp hd.le
  rw [hd]
  apply Nat.lt_succ_of_le
  apply (p.rank_le_iff _ _).mpr
  intro x hx
  obtain ⟨y,hy,lt⟩ := p.exists_higher_at_trace K C hx
  exact lt.trans_le (Nat.le_of_lt_succ (h y hy))


/-- A common dimension function measures each nonempty stratum by its assigned
weight, shifted by one. This avoids assuming the ambient outer-boundary theorem. -/
structure Calibrated (D : DefinableRank X) (p : Stratification X J) : Prop where
  fiber : ∀ j, D.Def {y | p.tag y = j}
  measured : ∀ j, {y | p.tag y = j}.Nonempty → D.r {y | p.tag y = j} = p.weight j + 1

private theorem DefinableRank.bounded_finUnion (D : DefinableRank X) (F : Finset J) (V : J → Set X)
    (d : Nat) (good : ∀ j ∈ F, D.Def (V j) ∧ D.r (V j) ≤ d) :
    D.Def (⋃ j ∈ F, V j) ∧ D.r (⋃ j ∈ F, V j) ≤ d := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simpa using And.intro D.empty (((D.zero_iff _ D.empty).mpr rfl).le.trans (Nat.zero_le d))
  | insert j F hj ih =>
    obtain ⟨hd,hle⟩ := ih (fun i hi ↦ good i (Finset.mem_insert_of_mem hi))
    obtain ⟨hdj,hlej⟩ := good j (by simp)
    simpa using And.intro (D.union hdj hd) ((D.max_union hdj hd).trans (max_le hlej hle))

/-- Cover any definable set by *whole* incident strata. This need not give equality
if it cuts across a stratum. -/
theorem Calibrated.le_stratumRank [Fintype J] {D : DefinableRank X} {p : Stratification X J}
    (c : Calibrated D p) {S : Set X} (hs : D.Def S) : D.r S ≤ p.rank S := by
  classical
  let F := Finset.univ.filter fun j ↦ ∃ x ∈ S, p.tag x = j
  let V (j : J) : Set X := {y | p.tag y = j}
  have hlocal := (p.rank_le_iff S _).mp (le_refl _)
  have hu := D.bounded_finUnion F V (p.rank S) (fun j hj ↦ by
    obtain ⟨x,hx,rfl⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨c.fiber _,(c.measured _ ⟨x,rfl⟩).le.trans (hlocal x hx)⟩)
  apply (D.mono hs hu.1 _).trans hu.2
  intro x hx
  apply mem_iUnion.mpr ⟨p.tag x,?_⟩
  exact mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,rfl⟩,rfl⟩

theorem Calibrated.saturated_eq [Fintype J] {D : DefinableRank X} {p : Stratification X J}
    (c : Calibrated D p) (C : Set J) (hs : D.Def (p.tag ⁻¹' C)) :
    p.rank (p.tag ⁻¹' C) = D.r (p.tag ⁻¹' C) := by
  apply Nat.le_antisymm _ (c.le_stratumRank hs)
  apply (p.rank_le_iff _ _).mpr
  intro x hx
  have hsub : {y | p.tag y = p.tag x} ⊆ p.tag ⁻¹' C := by
    intro y hy
    change p.tag y ∈ C
    rwa [show p.tag y = p.tag x from hy]
  exact (c.measured _ ⟨x,rfl⟩).ge.trans (D.mono (c.fiber _) hs hsub)

/-- A single global definable rank drops even when the chosen compatible
stratification changes from one pair of formulas to the next. The *relative
frontier* need not be a union of entire strata. -/
theorem Calibrated.relative_drop [Fintype J] {D : DefinableRank X} {p : Stratification X J}
    (c : Calibrated D p) (C A : Set J) (hK : D.Def (p.tag ⁻¹' C)) (hA : D.Def (p.tag ⁻¹' A))
    (hn : D.r (p.tag ⁻¹' C) ≠ 0) :
    D.r (trace (p.tag ⁻¹' C) (p.tag ⁻¹' A)) < D.r (p.tag ⁻¹' C) := by
  have ht : D.Def (trace (p.tag ⁻¹' C) (p.tag ⁻¹' A)) := by
    rw [trace_eq]; exact D.inter hK (D.inter (D.cl (D.inter hA hK)) (D.cl (D.inter (D.compl hA) hK)))
  have he := c.saturated_eq C hK
  exact (c.le_stratumRank ht).trans_lt (he ▸ p.relative_drop (p.tag ⁻¹' C) A (he ▸ hn))

end HigherToposTheory.GradedFrontier
