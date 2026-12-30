module
public import HigherToposTheory.Chapter7.WeakOrderPatterns

/-! Back-and-forth for finite tuples in the pure order language. Typings of
the witnesses, including mixed old/new indices and the last de Bruijn binder,
are explicit. No saturation or countability is assumed.

Adapted from @Yonoha's released [Hub #3773 proof](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3773#issuecomment-7977263384).
-/
@[expose] public section
namespace HigherToposTheory.OrderPatternTypes
open Set Topology HigherToposTheory.WeakOrderPatterns

variable {I A B : Type*} [LinearOrder A] [LinearOrder B]

/-- Two tuples agree on all pairwise comparisons, including equality (ties). -/
def Agree (x : I → A) (y : I → B) := ∀ i j, cmp (x i) (x j) = cmp (y i) (y j)

theorem Agree.symm {x : I → A} {y : I → B} (h : Agree x y) : Agree y x :=
  fun i j ↦ (h i j).symm

theorem agree_iff_lt (x : I → A) (y : I → B) :
    Agree x y ↔ ∀ i j, x i < x j ↔ y i < y j := by
  refine ⟨fun h i j ↦ lt_iff_lt_of_cmp_eq_cmp (h i j),?_⟩
  intro h i j
  rcases lt_trichotomy (x i) (x j) with hil|he|hjl
  · exact ((cmp_eq_lt_iff _ _).mpr hil).trans ((cmp_eq_lt_iff _ _).mpr ((h i j).mp hil)).symm
  · have hy : y i = y j := le_antisymm (le_of_not_gt (fun hji ↦ (h j i).mpr hji |>.ne he.symm))
        (le_of_not_gt (fun hij ↦ (h i j).mpr hij |>.ne he))
    exact ((cmp_eq_eq_iff _ _).mpr he).trans ((cmp_eq_eq_iff _ _).mpr hy).symm
  · exact ((cmp_eq_gt_iff _ _).mpr hjl).trans ((cmp_eq_gt_iff _ _).mpr ((h j i).mp hjl)).symm

/-- Every finite tuple in *any* linear order has an order-pattern representative
in the fixed real model. The number of preceding *coordinates* works with ties. -/
theorem real_representative [Finite I] (x : I → A) : ∃ r : I → ℝ, Agree x r := by
  classical
  let _ := Fintype.ofFinite I
  let lo (i : I) := Finset.univ.filter fun j ↦ x j < x i
  have hlt {i j : I} (h : x i < x j) : (lo i).card < (lo j).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro z hz
      simp [lo] at hz ⊢
      exact hz.trans h
    · intro e
      have hi : i ∈ lo j := by simpa [lo] using h
      rw [← e] at hi
      simp [lo] at hi
  refine ⟨fun i ↦ ((lo i).card : ℝ),(agree_iff_lt _ _).mpr ?_⟩
  intro i j
  change x i < x j ↔ ((lo i).card : ℝ) < ((lo j).card : ℝ)
  rw [Nat.cast_lt]
  constructor
  · exact hlt
  · intro h
    rcases lt_trichotomy (x i) (x j) with hh|he|hh
    · exact hh
    · have ee : lo i = lo j := by simp [lo,he]
      exact (False.elim ((ee ▸ h).false))
    · exact False.elim (not_lt_of_gt (hlt hh) h)

/-- Finite back-and-forth extension hypothesis in the form supplied by the
Mathlib partial-order-isomorphism extension theorem for nonempty DLOs. -/
def Across (A B : Type*) [LinearOrder A] [LinearOrder B] : Prop :=
  ∀ {I : Type} [Fintype I] (x : I → A) (y : I → B), Agree x y → ∀ a : A,
    ∃ b : B, ∀ i, cmp (x i) a = cmp (y i) b


/-- Adapt Mathlib's finite partial-isomorphism extension without re-proving
interpolation. Repeated entries and the empty tuple are both allowed. -/
theorem across_of_extension
    (extend : ∀ (S : Finset (A × B)), (∀ p ∈ S, ∀ q ∈ S, cmp p.1 q.1 = cmp p.2 q.2) →
      ∀ z : A, ∃ w : B, ∀ p ∈ S, cmp p.1 z = cmp p.2 w) : Across A B := by
  classical
  intro I _ x y h z
  let S := Finset.univ.image fun i ↦ (x i,y i)
  have hv p (hp : p ∈ S) q (hq : q ∈ S) : cmp p.1 q.1 = cmp p.2 q.2 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    exact h i j
  obtain ⟨w,hw⟩ := extend S hv z
  exact ⟨w,fun i ↦ hw (x i,y i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩

/-- A coarse receiver that classifies full types by equality on models can
distinguish the strict comparisons and realize all patterns. -/
theorem agree_iff_pattern_eq {J : Type*} (x y : J → ℝ) :
    Agree x y ↔ pattern x = pattern y := by
  constructor
  · intro h
    apply Pattern.ext
    ext ⟨i,j⟩
    exact (agree_iff_lt x y).mp h i j
  · intro h
    refine (agree_iff_lt x y).mpr fun i j ↦ ?_
    exact Set.ext_iff.mp (congrArg Pattern.rel h) (i,j)

variable {J : Type} {m : ℕ}

/-- Joint valuation on the free-variable indices and the final bound-variable slots. -/
def joint (a : J → A) (u : Fin m → A) : J ⊕ Fin m → A := Sum.elim a u


/-- Finite-coordinate induction consumes no model or elementarity assumptions
other than preservation of the explicitly supplied atomic and binder steps. -/
theorem joint_zero {J : Type} (a : J → A) (b : J → B)
    (u : Fin 0 → A) (v : Fin 0 → B) (h : Agree a b) :
    Agree (joint a u) (joint b v) := by
  rintro (i|i) (j|j)
  · exact h i j
  · exact j.elim0
  · exact i.elim0
  · exact i.elim0

private def old : J ⊕ Fin (m+1) → Option (J ⊕ Fin m) :=
  Sum.elim (fun j ↦ some (.inl j)) (Fin.lastCases none (fun i ↦ some (.inr i)))

private theorem ev {D : Type*} (a : J → D) (v : Fin m → D) (z : D) (i : J ⊕ Fin (m+1)) :
    joint a (Fin.snoc v z) i = (old i).elim z (joint a v) := by
  rcases i with i|i
  · rfl
  · refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp [joint,old]

theorem agree_snoc {a : J → A} {u : Fin m → A} {b : J → B} {v : Fin m → B}
    (h : Agree (joint a u) (joint b v)) (z : A) (w : B)
    (hw : ∀ i, cmp (joint a u i) z = cmp (joint b v i) w) :
    Agree (joint a (Fin.snoc u z)) (joint b (Fin.snoc v w)) := by
  intro i j
  rw [ev a u z i,ev a u z j,ev b v w i,ev b v w j]
  cases e : old i <;> cases d : old j <;> simp only [Option.elim_none,Option.elim_some]
  · simp
  · exact cmp_eq_cmp_symm.mp (hw _)
  · exact hw _
  · exact h _ _

/-- Induction step for actual universal realization: a witness on the right
must be matched back to the left, and conversely for the reverse implication. -/
theorem forall_snoc [Fintype J] (ab : Across A B) (ba : Across B A)
    {P : (J → A) → (Fin (m+1) → A) → Prop} {Q : (J → B) → (Fin (m+1) → B) → Prop}
    (ih : ∀ a u b v, Agree (joint a u) (joint b v) → (P a u ↔ Q b v))
    {a : J → A} {u : Fin m → A} {b : J → B} {v : Fin m → B}
    (h : Agree (joint a u) (joint b v)) :
    (∀ z, P a (Fin.snoc u z)) ↔ ∀ w, Q b (Fin.snoc v w) := by
  constructor
  · intro hp w
    obtain ⟨z,hz⟩ := ba _ _ h.symm w
    exact (ih _ _ _ _ (agree_snoc h z w (fun i ↦ (hz i).symm))).mp (hp z)
  · intro hq z
    obtain ⟨w,hw⟩ := ab _ _ h z
    exact (ih _ _ _ _ (agree_snoc h z w hw)).mpr (hq w)


/-- If strict comparisons are open on a receiver, its classifier into the
finite space of order patterns is continuous. It suffices to test pairs. -/
theorem continuous_classifier {J X : Type*} [Finite J] [TopologicalSpace X]
    (g : X → Pattern J)
    (h : ∀ i j, IsOpen {x : X | (i,j) ∈ (g x).rel}) : Continuous g := by
  apply continuous_def.mpr
  intro U hU
  have eq : g ⁻¹' U = ⋃ p ∈ U, ⋂ ij ∈ p.rel, {x : X | ij ∈ (g x).rel} := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_iInter,mem_ofPred_eq,exists_prop]
    constructor
    · intro hx
      exact ⟨g x,hx,fun _ hi ↦ hi⟩
    · rintro ⟨p,hp,hle⟩
      exact (show IsUpperSet U from hU) ((le_iff _ _).mpr hle) hp
  rw [eq]
  apply isOpen_iUnion; intro p
  apply isOpen_iUnion; intro _
  apply isOpen_iInter_of_finite; intro ij
  apply isOpen_iInter_of_finite; intro _
  exact h ij.1 ij.2

/-- A concrete realization map into a type receiver descends exactly when it
identifies the prescribed comparisons. The original model topology is used
on tuples; the receiver topology must be explicitly chosen by the caller. -/
noncomputable def orderTypeHomeomorph {J X : Type*} [Finite J] [TopologicalSpace X]
    (R : (J → ℝ) → X) (hs : Function.Surjective R) (hc : Continuous R)
    (he : ∀ x y, R x = R y ↔ pattern x = pattern y)
    (U : J → J → Set X) (ho : ∀ i j, IsOpen (U i j))
    (ht : ∀ x i j, R x ∈ U i j ↔ x i < x j) : Pattern J ≃ₜ X := by
  let f (p : Pattern J) := R (pattern_surjective p).choose
  let g (t : X) := pattern (hs t).choose
  have fp (x : J → ℝ) : f (pattern x) = R x :=
    (he _ _).mpr (pattern_surjective _).choose_spec
  have gr (x : J → ℝ) : g (R x) = pattern x :=
    (he _ _).mp (hs _).choose_spec
  have cf : Continuous f := (quotient_pattern (I:=J)).continuous_iff.mpr (by
    have e : f ∘ pattern = R := funext fp
    rwa [e])
  have cg : Continuous g := continuous_classifier g fun i j ↦ by
    have eq : {x : X | (i,j) ∈ (g x).rel} = U i j := by
      ext t; obtain ⟨x,rfl⟩ := hs t
      simp only [mem_ofPred_eq,gr]
      exact (ht x i j).symm
    rw [eq]; exact ho _ _
  exact ⟨⟨f,g,(fun p ↦ by obtain ⟨x,rfl⟩ := pattern_surjective p; rw [fp,gr]),
    (fun t ↦ by obtain ⟨x,rfl⟩ := hs t; rw [gr,fp])⟩,cf,cg⟩

/-- The quotient homeomorphism identifies a realized pattern with the original realized value. -/
theorem orderTypeHomeomorph_apply_pattern {J X : Type*} [Finite J] [TopologicalSpace X]
    (R : (J → ℝ) → X) (hs : Function.Surjective R) (hc : Continuous R)
    (he : ∀ x y, R x = R y ↔ pattern x = pattern y)
    (U : J → J → Set X) (ho : ∀ i j, IsOpen (U i j))
    (ht : ∀ x i j, R x ∈ U i j ↔ x i < x j) (x : J → ℝ) :
    orderTypeHomeomorph R hs hc he U ho ht (pattern x) = R x := by
  change R (pattern_surjective (pattern x)).choose = R x
  exact (he _ _).mpr (pattern_surjective _).choose_spec

private def push {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z)
      (S : {K : Set Y // IsIrreducible K ∧ IsClosed K}) :
      {K : Set Z // IsIrreducible K ∧ IsClosed K} :=
    ⟨e '' S.val, S.property.1.image _ e.continuous.continuousOn,e.isClosedMap _ S.property.2⟩

private theorem map_strict {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z) :
      StrictMono (fun S : {K : Set Y // IsIrreducible K ∧ IsClosed K} ↦ (push e S).val) := by
    intro S T h
    exact lt_of_le_not_ge (Set.image_mono h.le) (fun rev ↦ h.not_ge ((Set.image_subset_image_iff e.injective).mp rev))


/-- Transport the sharp bound using actual irreducible closed subsets. -/
theorem receiver_chain_length {X : Type*} [TopologicalSpace X] (n : ℕ)
    (h : Pattern (Fin (n+1)) ≃ₜ X) :
    IsGreatest {m : ℕ | ∃ f : Fin m →
      {K : Set X // IsIrreducible K ∧ IsClosed K}, StrictMono f} (n+1) := by
  obtain ⟨⟨f,hf⟩,hub⟩ := greatest_irreducibleClosed_chain_length n
  refine ⟨⟨(push h) ∘ f, fun _ _ hij ↦ map_strict h (hf hij)⟩,?_⟩
  rintro m ⟨g,hg⟩
  exact hub ⟨(push h.symm) ∘ g, fun _ _ hij ↦ map_strict h.symm (hg hij)⟩

end HigherToposTheory.OrderPatternTypes
