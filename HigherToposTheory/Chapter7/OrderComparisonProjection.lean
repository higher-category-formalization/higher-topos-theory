module
public import HigherToposTheory.Chapter7.OrderComparisonFrontiers

/-!
# Semantic projection in the pure-order comparison algebra

For loci in a fixed linear order, characterize Boolean comparison loci by finite
order profiles. A witness at a named cut is transported by equality; an unnamed
witness is transported by the fixed order's finite interpolation property.
This proves closure under projections, with repeated quantification allowed.
It is not a syntax algorithm or a model-uniform completeness theorem.
-/

@[expose] public section
open Set
open HigherToposTheory.OrderComparisonFrontiers
namespace HigherToposTheory.OrderComparisonProjection

universe u v
variable {I : Type u} {M : Type v} [LinearOrder M]

def Agree (K : Finset (Term I M)) (x y : I → M) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, (valAt a x < valAt b x ↔ valAt a y < valAt b y)

def Supported (K : Finset (Term I M)) (s : Set (I → M)) : Prop :=
  ∀ x y, Agree K x y → (x ∈ s ↔ y ∈ s)

theorem Agree.mono {K J : Finset (Term I M)} {x y : I → M}
    (ha : Agree J x y) (h : K ⊆ J) : Agree K x y :=
  fun a ha' b hb ↦ ha a (h ha') b (h hb)

theorem Agree.symm {K : Finset (Term I M)} {x y : I → M}
    (h : Agree K x y) : Agree K y x := fun a ha b hb ↦ (h a ha b hb).symm

theorem has_support {s : Set (I → M)} (h : OrderCut I M s) : ∃ K, Supported K s := by
  classical
  induction h with
  | empty => exact ⟨∅, fun _ _ _ ↦ Iff.rfl⟩
  | atom a b =>
    exact ⟨{a,b}, fun _ _ h ↦ h a (by simp) b (by simp)⟩
  | compl _ ih =>
    obtain ⟨K,hK⟩ := ih
    exact ⟨K, fun x y h ↦ not_congr (hK x y h)⟩
  | union _ _ ih jh =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨J,hJ⟩ := jh
    exact ⟨K ∪ J, fun x y h ↦ or_congr (hK x y (h.mono Finset.subset_union_left))
      (hJ x y (h.mono Finset.subset_union_right))⟩

private theorem ocAny {J : Type*} (k : Finset J) (P : J → Set (I → M))
    (hP : ∀ j ∈ k, OrderCut I M (P j)) : OrderCut I M {x | ∃ j ∈ k, x ∈ P j} := by
  classical
  induction k using Finset.induction_on with
  | empty => simpa using (OrderCut.empty : OrderCut I M ∅)
  | insert i J hi ih =>
    have ho := (hP i (by simp)).union (ih (fun j hj ↦ hP j (Finset.mem_insert_of_mem hj)))
    convert ho using 1
    ext x
    simp

private theorem ocAll {J : Type*} (k : Finset J) (P : J → Set (I → M))
    (hP : ∀ j ∈ k, OrderCut I M (P j)) : OrderCut I M {x | ∀ j ∈ k, x ∈ P j} := by
  classical
  have ho := (ocAny k (fun j ↦ (P j)ᶜ) (fun j hj ↦ (hP j hj).compl)).compl
  convert ho using 1
  ext x; simp

noncomputable def sig (K : Finset (Term I M)) (x : I → M) : Finset (Term I M × Term I M) := by
  classical exact (K ×ˢ K).filter (fun p ↦ valAt p.1 x < valAt p.2 x)

theorem sig_eq_iff (K : Finset (Term I M)) (x y : I → M) :
    sig K x = sig K y ↔ Agree K x y := by
  classical
  constructor
  · intro he a ha b hb
    have h := Finset.ext_iff.mp he (a,b)
    simpa [sig,ha,hb] using h
  · intro h
    apply Finset.filter_congr
    intro p hp
    exact h _ (Finset.mem_product.mp hp).1 _ (Finset.mem_product.mp hp).2

theorem supported_orderCut (K : Finset (Term I M)) {s : Set (I → M)} (h : Supported K s) :
    OrderCut I M s := by
  classical
  let E := ((K ×ˢ K).powerset).filter (fun A ↦ ∃ x ∈ s, sig K x = A)
  let C (A : Finset (Term I M × Term I M)) (p : Term I M × Term I M) : Set (I → M) :=
    if p ∈ A then cut p.1 p.2 else (cut p.1 p.2)ᶜ
  have hc (A) (p : Term I M × Term I M) : OrderCut I M (C A p) := by
    by_cases hp : p ∈ A <;> simp only [C, hp, ite_true, ite_false]
    · exact .atom _ _
    · exact (OrderCut.atom _ _).compl
  have ho := ocAny E (fun A ↦ {x | ∀ p ∈ K ×ˢ K, x ∈ C A p}) (fun A _ ↦
    ocAll _ _ (fun p _ ↦ hc A p))
  convert ho using 1
  ext x
  constructor
  · intro hx
    refine ⟨sig K x, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..),
      x,hx,rfl⟩, ?_⟩
    intro p hp
    by_cases hl : valAt p.1 x < valAt p.2 x <;> simp [C,sig,hp,hl,cut]
  · rintro ⟨A,hA,hx⟩
    obtain ⟨_, y,hy,rfl⟩ := Finset.mem_filter.mp hA
    apply (h x y _).mpr hy
    intro a ha b hb
    have hp : (a,b) ∈ K ×ˢ K := Finset.mem_product.mpr ⟨ha,hb⟩
    have he := hx (a,b) hp
    by_cases lt : valAt a y < valAt b y <;> simp [C,sig,hp,lt,cut] at he ⊢ <;> exact he


/-- Exactly the finite gap realized by Mathlib's `Order.exists_between_finsets`. -/
def GapRealization (M : Type v) [LinearOrder M] : Prop :=
  ∀ L U : Finset M, (∀ a ∈ L, ∀ b ∈ U, a < b) → ∃ z, (∀ a ∈ L, a < z) ∧ ∀ b ∈ U, z < b

/-- Extend one finite order profile by an independently chosen witness. Duplicates and
ties use an actual parameter value; non-realized endpoints use finite interpolation. -/
theorem match_witness {J : Type*} (gap : GapRealization M) (S : Finset J)
    (f g : J → M) (same : ∀ i ∈ S, ∀ j ∈ S, f i < f j ↔ g i < g j) (z : M) :
    ∃ w, ∀ j ∈ S, (f j < z ↔ g j < w) ∧ (z < f j ↔ w < g j) := by
  classical
  by_cases hit : ∃ i ∈ S, f i = z
  · obtain ⟨i,hi,rfl⟩ := hit
    exact ⟨g i,fun j hj ↦ ⟨same j hj i hi,same i hi j hj⟩⟩
  let L := (S.filter (fun i ↦ f i < z)).image g
  let U := (S.filter (fun j ↦ z < f j)).image g
  have sep : ∀ a ∈ L, ∀ b ∈ U, a < b := by
    rintro _ ha _ hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨iS,iz⟩ := Finset.mem_filter.mp hi
    obtain ⟨jS,zj⟩ := Finset.mem_filter.mp hj
    exact (same i iS j jS).mp (iz.trans zj)
  obtain ⟨w,hwL,hwU⟩ := gap L U sep
  refine ⟨w,fun j hj ↦ ?_⟩
  have ne : f j ≠ z := fun he ↦ hit ⟨j,hj,he⟩
  rcases lt_or_gt_of_ne ne with hz | hz
  · have hlt := hwL _ (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,hz⟩,rfl⟩)
    exact ⟨iff_of_true hz hlt,iff_of_false (not_lt_of_gt hz) (not_lt_of_gt hlt)⟩
  · have hgt := hwU _ (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,hz⟩,rfl⟩)
    exact ⟨iff_of_false (not_lt_of_gt hz) (not_lt_of_gt hgt),iff_of_true hz hgt⟩

def extend (x : I → M) (z : M) : Option I → M := Option.elim' z x

def forgetTerm : Term (Option I) M → Option (Term I M)
  | .inl none => none
  | .inl (some i) => some (.inl i)
  | .inr c => some (.inr c)

omit [LinearOrder M] in
theorem val_extend (q : Term (Option I) M) (x : I → M) (z : M) :
    valAt q (extend x z) = (forgetTerm q).elim z (fun a ↦ valAt a x) := by
  cases q with
  | inr => rfl
  | inl j => cases j <;> rfl

noncomputable def withoutWitness (K : Finset (Term (Option I) M)) : Finset (Term I M) := by
  classical exact K.biUnion fun q ↦ (forgetTerm q).toFinset

theorem agree_extend (gap : GapRealization M) (K : Finset (Term (Option I) M))
    (x y : I → M) (h : Agree (withoutWitness K) x y) (z : M) :
    ∃ w, Agree K (extend x z) (extend y w) := by
  classical
  have mem (q : Term (Option I) M) (hq : q ∈ K) {t : Term I M} (eq : forgetTerm q = some t) :
      t ∈ withoutWitness K := Finset.mem_biUnion.mpr ⟨q,hq, by simp [eq]⟩
  obtain ⟨w,hw⟩ := match_witness gap (withoutWitness K) (fun t ↦ valAt t x) (fun t ↦ valAt t y) h z
  refine ⟨w,fun a ha b hb ↦ ?_⟩
  rw [val_extend,val_extend,val_extend,val_extend]
  cases ea : forgetTerm a with
  | none =>
    cases eb : forgetTerm b with
    | none => simp
    | some t => exact (hw t (mem b hb eb)).2
  | some t =>
    cases eb : forgetTerm b with
    | none => exact (hw t (mem a ha ea)).1
    | some s => exact h t (mem a ha ea) s (mem b hb eb)

def project (s : Set (Option I → M)) : Set (I → M) := {x | ∃ z, extend x z ∈ s}

theorem orderCut_project_of_gap (gap : GapRealization M) {s : Set (Option I → M)}
    (hs : OrderCut (Option I) M s) : OrderCut I M (project s) := by
  obtain ⟨K,hK⟩ := has_support hs
  apply supported_orderCut (withoutWitness K)
  intro x y h
  have go (a b : I → M) (hab : Agree (withoutWitness K) a b) (ha : a ∈ project s) :
      b ∈ project s := by
    obtain ⟨z,hz⟩ := ha
    obtain ⟨w,hw⟩ := agree_extend gap K a b hab z
    exact ⟨w,(hK _ _ hw).mp hz⟩
  exact ⟨go x y h,go y x h.symm⟩


/-- The semantic pure-order first-order fragment, with arbitrary named parameters and
one-variable existential projection. Universal quantifiers are expressible by negation. -/
inductive PureFormula (M : Type v) [LinearOrder M] : (I : Type u) → Set (I → M) → Prop
  | comparison {I s} : OrderCut I M s → PureFormula M I s
  | neg {I s} : PureFormula M I s → PureFormula M I sᶜ
  | disj {I s t} : PureFormula M I s → PureFormula M I t → PureFormula M I (s ∪ t)
  | existsVar {I s} : PureFormula M (Option I) s → PureFormula M I (project s)

theorem PureFormula.toOrderCut (gap : GapRealization M) {s : Set (I → M)}
    (h : PureFormula M I s) : OrderCut I M s := by
  induction h with
  | comparison h => exact h
  | neg _ ih => exact ih.compl
  | disj _ _ ih jh => exact ih.union jh
  | existsVar _ ih => exact orderCut_project_of_gap gap ih

theorem PureFormula.relative_rank_drop (gap : GapRealization M) [Fintype I]
    [TopologicalSpace M] [OrderTopology M] {s : Set (I → M)} (hs : PureFormula M I s)
    (k : Set (I → M)) (hk : rank k ≠ 0) :
    rank (Subtype.val '' frontier ((Subtype.val : k → (I → M)) ⁻¹' s)) < rank k :=
  (hs.toOrderCut gap).rank_strict_drop k hk

end HigherToposTheory.OrderComparisonProjection
