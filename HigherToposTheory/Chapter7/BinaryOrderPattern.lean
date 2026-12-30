module
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
public import Mathlib.Algebra.Order.Field.Basic

/-! The topological quotient by parameter-free binary comparison on a dense
unbounded linear order. This is the coarse topology of order-product opens;
it is not the discrete Stone topology. -/
@[expose] public section
open Set Topology Filter
namespace HigherToposTheory.BinaryOrderPattern

inductive Pattern where
  | less | equal | greater
  deriving DecidableEq

instance : Fintype Pattern where
  elems := {.less,.equal,.greater}
  complete := by rintro (_|_|_) <;> simp

instance : TopologicalSpace Pattern where
  IsOpen U := Pattern.equal ∈ U → ∀ x, x ∈ U
  isOpen_univ := by simp
  isOpen_inter U V hu hv he x := ⟨hu he.1 x,hv he.2 x⟩
  isOpen_sUnion S hs := by
    rintro ⟨U,hU,he⟩ x
    exact ⟨U,hU,hs U hU he x⟩

theorem isOpen_iff (U : Set Pattern) : IsOpen U ↔ (Pattern.equal ∉ U ∨ U = univ) := by
  classical
  change (Pattern.equal ∈ U → ∀ x, x ∈ U) ↔ _
  constructor
  · intro h
    by_cases he : Pattern.equal ∈ U
    · exact Or.inr (Set.eq_univ_of_forall (h he))
    · exact Or.inl he
  · rintro (h|rfl) he <;> simp_all

variable {M : Type*} [LinearOrder M]
def cmp (p : M × M) : Pattern :=
  if p.1 < p.2 then .less else if p.2 < p.1 then .greater else .equal

@[simp] theorem cmp_less (x y : M) : cmp (x,y) = .less ↔ x < y := by
  simp only [cmp]; split_ifs <;> simp_all
@[simp] theorem cmp_greater (x y : M) : cmp (x,y) = .greater ↔ y < x := by
  simp only [cmp]; split_ifs <;> simp_all [asymm]
@[simp] theorem cmp_equal (x y : M) : cmp (x,y) = .equal ↔ x = y := by
  by_cases h : x = y
  · subst y; simp [cmp]
  · rcases lt_or_gt_of_ne h with hl|hg
    · simp [cmp,hl,h]
    · simp [cmp,hg,hg.not_gt,h]

variable [TopologicalSpace M] [OrderTopology M]

theorem continuous_cmp : Continuous (cmp (M:=M)) := by
  classical
  apply continuous_def.mpr
  intro U hU
  rcases (isOpen_iff U).mp hU with he|rfl
  · have h : cmp ⁻¹' U =
        ((if Pattern.less ∈ U then {p : M × M | p.1 < p.2} else ∅) ∪
         (if Pattern.greater ∈ U then {p : M × M | p.2 < p.1} else ∅)) := by
      ext ⟨x,y⟩
      rcases lt_trichotomy x y with hl|rfl|hg
      · by_cases l : Pattern.less ∈ U <;> by_cases g : Pattern.greater ∈ U <;> simp [cmp,hl,hl.not_gt,l,g]
      · by_cases l : Pattern.less ∈ U <;> by_cases g : Pattern.greater ∈ U <;> simp [cmp,he,l,g]
      · by_cases l : Pattern.less ∈ U <;> by_cases g : Pattern.greater ∈ U <;> simp [cmp,hg,hg.not_gt,l,g]
    rw [h]
    split_ifs <;> apply IsOpen.union <;> first | exact isOpen_empty | exact isOpen_lt continuous_fst continuous_snd | exact isOpen_lt continuous_snd continuous_fst
  · simp

variable [DenselyOrdered M] [NoMaxOrder M]

/-- An open neighborhood of an equal pair contains both strict comparison
patterns: the same two distinct nearby points can be put in either order. -/
theorem branches_at_diagonal {U : Set (M × M)} (hU : IsOpen U) (a : M) (ha : (a,a) ∈ U) :
    ∃ b > a, (a,b) ∈ U ∧ (b,a) ∈ U := by
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds ha)
  have hc : a ∈ closure (Ioi a) := by
    rw [closure_Ioi' (Set.nonempty_Ioi (a := a))]
    exact le_rfl
  obtain ⟨b,hb,hab⟩ := (mem_closure_iff_nhds.mp hc) (V ∩ W) (Filter.inter_mem hV hW)
  exact ⟨b,hab,hVW ⟨mem_of_mem_nhds hV,hb.2⟩,hVW ⟨hb.1,mem_of_mem_nhds hW⟩⟩

theorem isOpenMap_cmp : IsOpenMap (cmp (M:=M)) := by
  intro U hU
  change Pattern.equal ∈ cmp '' U → ∀ q, q ∈ cmp '' U
  rintro ⟨⟨a,b⟩,h,hc⟩ q
  obtain rfl := (cmp_equal a b).mp hc
  obtain ⟨c,hc,hac,hca⟩ := branches_at_diagonal hU a h
  cases q with
  | equal => exact ⟨(a,a),h,(cmp_equal a a).mpr rfl⟩
  | less => exact ⟨(a,c),hac,(cmp_less a c).mpr hc⟩
  | greater => exact ⟨(c,a),hca,(cmp_greater c a).mpr hc⟩

omit [TopologicalSpace M] [OrderTopology M] [DenselyOrdered M] in
theorem surjective_cmp [Nonempty M] : Function.Surjective (cmp (M:=M)) := by
  obtain ⟨a⟩ := ‹Nonempty M›
  obtain ⟨b,hab⟩ := exists_gt a
  rintro (_|_|_)
  · exact ⟨(a,b),(cmp_less _ _).mpr hab⟩
  · exact ⟨(a,a),(cmp_equal _ _).mpr rfl⟩
  · exact ⟨(b,a),(cmp_greater _ _).mpr hab⟩

theorem quotient_cmp [Nonempty M] : Topology.IsQuotientMap (cmp (M:=M)) :=
  isOpenMap_cmp.isQuotientMap continuous_cmp surjective_cmp


theorem singleton_open {x : Pattern} (hx : x ≠ .equal) : IsOpen ({x} : Set Pattern) :=
  (isOpen_iff _).mpr (.inl (by simpa using Ne.symm hx))

theorem mem_closure_pattern {A : Set Pattern} {x : Pattern} :
    x ∈ closure A ↔ x ∈ A ∨ (x = .equal ∧ A.Nonempty) := by
  classical
  by_cases hx : x = .equal
  · subst x
    constructor
    · intro hc
      obtain ⟨a,_,ha⟩ := mem_closure_iff.mp hc univ isOpen_univ (mem_univ _)
      exact Or.inr ⟨rfl,a,ha⟩
    · rintro (h|⟨_,a,ha⟩)
      · exact subset_closure h
      · exact mem_closure_iff.mpr fun U hU he ↦ ⟨a,(show Pattern.equal ∈ U → ∀ t, t ∈ U from hU) he a,ha⟩
  · constructor
    · intro hc
      obtain ⟨z,hz,ha⟩ := mem_closure_iff.mp hc {x} (singleton_open hx) (mem_singleton _)
      exact Or.inl ((mem_singleton_iff.mp hz) ▸ ha)
    · rintro (h|⟨e,_⟩)
      · exact subset_closure h
      · exact (hx e).elim

theorem frontier_open {A : Set Pattern} (hA : IsOpen A) (hn : A.Nonempty) (hp : A ≠ univ) :
    frontier A = {Pattern.equal} := by
  have he := (isOpen_iff A).mp hA |>.resolve_right hp
  ext x
  rw [hA.frontier_eq,Set.mem_sdiff,mem_closure_pattern,mem_singleton_iff]
  constructor
  · rintro ⟨h,hx⟩
    exact ((h.resolve_left hx).1)
  · rintro rfl
    exact ⟨Or.inr ⟨rfl,hn⟩,he⟩

theorem frontier_subsingleton {A : Set Pattern} (hA : IsOpen A) :
    (frontier A).Subsingleton := by
  rcases A.eq_empty_or_nonempty with rfl|hn
  · simp
  by_cases hp : A = univ
  · simp [hp]
  · rw [frontier_open hA hn hp]; exact subsingleton_singleton

theorem frontier_strict_predicate {x : Pattern} (hx : x ≠ .equal) :
    frontier (cmp (M:=M) ⁻¹' {x}) = {p : M × M | p.1 = p.2} := by
  rw [← isOpenMap_cmp.preimage_frontier_eq_frontier_preimage continuous_cmp,
    frontier_open (singleton_open hx) (singleton_nonempty x) (by
      intro he
      exact hx ((Set.mem_singleton_iff.mp (he ▸ (mem_univ Pattern.equal))).symm))]
  ext ⟨a,b⟩
  exact cmp_equal a b

theorem not_t2_pattern : ¬ T2Space Pattern := by
  intro h
  have hh : Pattern.equal ∈ closure ({Pattern.less} : Set Pattern) :=
    mem_closure_pattern.mpr (Or.inr ⟨rfl,singleton_nonempty _⟩)
  rw [(isClosed_singleton (X:=Pattern)).closure_eq] at hh
  exact (show Pattern.equal ≠ .less by decide) hh


instance : T0Space Pattern := by
  rw [t0Space_iff_or_notMem_closure]
  rintro (x|x|x) <;> rintro (y|y|y) <;> simp [mem_closure_pattern]

/-- A map into the comparison quotient is continuous exactly when its two
strict branches have open inverse images; equality need not be open. -/
theorem continuous_iff_branches {X : Type*} [TopologicalSpace X] (g : X → Pattern) :
    Continuous g ↔ IsOpen (g ⁻¹' {.less}) ∧ IsOpen (g ⁻¹' {.greater}) := by
  classical
  constructor
  · intro h
    exact ⟨(singleton_open (by decide : Pattern.less ≠ .equal)).preimage h,
      (singleton_open (by decide : Pattern.greater ≠ .equal)).preimage h⟩
  · rintro ⟨hl,hg⟩
    refine continuous_def.mpr fun U hU ↦ ?_
    rcases (isOpen_iff U).mp hU with he|rfl
    · have hU' : U = ((if Pattern.less ∈ U then {Pattern.less} else ∅) ∪
            (if Pattern.greater ∈ U then {Pattern.greater} else ∅)) := by
        ext x; cases x <;> split_ifs <;> simp_all
      rw [hU',preimage_union]
      split_ifs <;> apply IsOpen.union <;> first | exact hl | exact hg | exact isOpen_empty
    · simp

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
def sample : Pattern → K × K
  | .less => (0,1)
  | .equal => (0,0)
  | .greater => (1,0)

@[simp] theorem cmp_sample (s : Pattern) : cmp (sample (K:=K) s) = s := by
  cases s <;> norm_num [cmp,sample]

private def affine (a b : K) (h : a < b) : K ≃o K :=
  (OrderIso.mulLeft₀ (b-a) (sub_pos.mpr h)).trans (OrderIso.addLeft a)

/-- No homogeneity axiom: for each pair of an ordered field an explicit positive affine
order automorphism takes the canonical representative to that pair. -/
theorem exists_orderIso_sample (p : K × K) :
    ∃ e : K ≃o K, Prod.map e e (sample (cmp p)) = p := by
  obtain ⟨x,y⟩ := p
  rcases lt_trichotomy x y with hl|rfl|hg
  · refine ⟨affine x y hl, ?_⟩
    simp [cmp,hl,sample,affine,add_sub_cancel]
  · refine ⟨OrderIso.addLeft x, ?_⟩
    simp [cmp,sample]
  · refine ⟨affine y x hg, ?_⟩
    simp [cmp,hg,hg.not_gt,sample,affine,add_sub_cancel]

/-- Any continuous invariant map out of the ordered-field square descends
continuously to the three-point quotient, without choosing a section of M²
that is continuous for its usual Hausdorff topology. -/
theorem continuous_realized [TopologicalSpace K] [OrderTopology K]
    {T : Type*} [TopologicalSpace T] (R : K × K → T) (hcont : Continuous R)
    (hinv : ∀ (e : K ≃o K) p, R (Prod.map e e p) = R p) : Continuous (R ∘ sample) := by
  have he : (R ∘ sample) ∘ cmp = R := by
    funext p
    obtain ⟨e,he⟩ := exists_orderIso_sample p
    exact (hinv e _).symm.trans (congrArg R he)
  apply (quotient_cmp (M:=K)).continuous_iff.mpr
  rw [he]
  exact hcont

/-- To rule out Hausdorff separation it suffices to distinguish two realized
types, without a density, eliminability, or full classification assertion. -/
theorem not_t2_of_distinct_realized [TopologicalSpace K] [OrderTopology K]
    {T : Type*} [TopologicalSpace T] (R : K × K → T) (hcont : Continuous R)
    (hinv : ∀ (e : K ≃o K) p, R (Prod.map e e p) = R p)
    (hdist : R (sample .equal) ≠ R (sample .less)) : ¬ T2Space T := by
  intro ht
  have he : Pattern.equal ∈ closure ({Pattern.less} : Set Pattern) :=
    mem_closure_pattern.mpr (Or.inr ⟨rfl,singleton_nonempty _⟩)
  have hr := map_mem_closure (continuous_realized R hcont hinv) he
    (mapsTo_image (R ∘ sample) ({Pattern.less} : Set Pattern))
  apply hdist
  simpa only [image_singleton,IsClosed.closure_eq isClosed_singleton,mem_singleton_iff,
    Function.comp_apply] using hr

/-- Exact receiver for a semantic space. Realization is continuous when
all its generating tests have open realizations. Its invariance
only needs order automorphisms on K, not quantifier elimination.
A continuous comparison on all points gives a topological retract. -/
theorem realized_retract [TopologicalSpace K] [OrderTopology K] {T : Type*} [TopologicalSpace T] (R : K × K → T)
    (g : T → Pattern) (hcont : Continuous R)
    (hinv : ∀ (e : K ≃o K) p, R (Prod.map e e p) = R p)
    (hbranch : IsOpen (g ⁻¹' {.less}) ∧ IsOpen (g ⁻¹' {.greater}))
    (hcmp : ∀ p, g (R p) = cmp p) :
    Function.LeftInverse g (R ∘ sample) ∧ Continuous (R ∘ sample) ∧ IsEmbedding (R ∘ sample) := by
  have hleft : Function.LeftInverse g (R ∘ sample) := fun s ↦ (hcmp _).trans (cmp_sample s)
  have hc := continuous_realized R hcont hinv
  exact ⟨hleft,hc,hleft.isEmbedding ((continuous_iff_branches _).mpr hbranch) hc⟩

/-- Stone density in a finer Hausdorff presentation suffices once realization
has finite image. The subsequent non-Hausdorff presentation is *not* the one
used to conclude that a finite image is closed. -/
theorem surjective_sample_of_dense_fine {T : Type*} [TopologicalSpace T] [T1Space T]
    (R : K × K → T) (hd : DenseRange R)
    (hinv : ∀ (e : K ≃o K) p, R (Prod.map e e p) = R p) : Function.Surjective (R ∘ sample) := by
  intro x
  have hs : Set.range R ⊆ Set.range (R ∘ sample) := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨e,he⟩ := exists_orderIso_sample p
    exact ⟨cmp p,(hinv e _).symm.trans (congrArg R he)⟩
  have hc : IsClosed (Set.range (R ∘ sample)) := (Set.finite_range _).isClosed
  change x ∈ Set.range (R ∘ sample)
  rw [← hc.closure_eq]
  exact closure_mono hs (hd x)

/-- Once the fine-topology argument establishes surjectivity, switching to
the intended coarse topology gives an actual homeomorphism, not just an
embedded finite subspace. Neither the codomain nor the ordered square is
required to be discrete. -/
noncomputable def realizedHomeomorph [TopologicalSpace K] [OrderTopology K]
    {T : Type*} [TopologicalSpace T] (R : K × K → T) (g : T → Pattern)
    (hcont : Continuous R) (hinv : ∀ (e : K ≃o K) p, R (Prod.map e e p) = R p)
    (hbranch : IsOpen (g ⁻¹' {.less}) ∧ IsOpen (g ⁻¹' {.greater}))
    (hcmp : ∀ p, g (R p) = cmp p) (hsur : Function.Surjective (R ∘ sample)) :
    Pattern ≃ₜ T where
  toFun := R ∘ sample
  invFun := g
  left_inv := (realized_retract R g hcont hinv hbranch hcmp).1
  right_inv := by
    rintro x
    obtain ⟨s,rfl⟩ := hsur x
    rw [(realized_retract R g hcont hinv hbranch hcmp).1 s]
  continuous_toFun := continuous_realized R hcont hinv
  continuous_invFun := (continuous_iff_branches g).mpr hbranch

end HigherToposTheory.BinaryOrderPattern