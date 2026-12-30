module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonRelativeEdge

/-!
# Simultaneous filling on ordered supports

For the twisted cylinder we must fill on a union of simplices, not separately
on the chambers. We use the support of a word as the common index of all its
degeneracies. A matching pairs a missing support with the support obtained by
toggling an interior vertex. Two decreasing sets control the order of filling.
-/

public section
open CategoryTheory Opposite SSet
open scoped Simplicial
universe u

namespace HigherToposTheory.WeakExponentialLimit.HornShell
noncomputable section
variable {V : Type} [LinearOrder V] {C : SSet.{u}}

abbrev Word (V : Type) [LinearOrder V] (d : SimplexCategory) := Fin (d.len + 1) →o V
abbrev Complex (V : Type) := Set (Set V)

@[expose] def Closed (P : Complex V) : Prop := ∀ ⦃s t⦄, s ⊆ t → t ∈ P → s ∈ P

abbrev pre {d e : SimplexCategory} (x : Word V d) (f : e ⟶ d) : Word V e :=
  x.comp f.toOrderHom

structure Data (C : SSet.{u}) (P : Complex V) where
  val : ∀ {d}, (x : Word V d) → Set.range x ∈ P → C.obj (op d)
  nat : ∀ {d e} (x : Word V d) (f : e ⟶ d) h k,
    C.map f.op (val x h) = val (pre x f) k

variable {P Q : Complex V}

@[expose] def Agrees (a : Data C P) (b : Data C Q) : Prop :=
  ∀ {d} (x : Word V d) h k, a.val x h = b.val x k

private theorem attach [C.Quasicategory] (a : Data C P) (hc : Closed P)
    {n : ℕ} (e : Fin (n + 1) ↪o V) (i : Fin (n + 1)) (hi : 0 < i) (hi' : i < Fin.last n)
    (shell : ∀ s ⊆ Set.range e, ¬ Set.range e ⊆ insert (e i) s → s ∈ P)
    (missing : Set.range e \ {e i} ∉ P) :
    ∃ b : Data C (P ∪ {s | s ⊆ Set.range e}), Agrees a b := by
  classical
  let read {d : SimplexCategoryᵒᵖ} (x : (Δ[n] : SSet.{u}).obj d) : Word V d.unop :=
    e.toOrderHom.comp (stdSimplex.asOrderHom x)
  have inP {d : SimplexCategoryᵒᵖ} (x : (horn n i : (Δ[n] : SSet.{u}).Subcomplex).toSSet.obj d) :
      Set.range (read x.val) ∈ P := by
    apply shell _ (Set.range_comp_subset_range _ _)
    intro h
    apply (mem_horn_iff i x.val).mp x.property
    apply Set.eq_univ_of_forall
    intro j
    rcases h (Set.mem_range_self j) with w | ⟨k, hk⟩
    · exact Or.inr (e.injective w)
    · exact Or.inl ⟨k, e.injective hk⟩
  let H : (horn n i : (Δ[n] : SSet.{u}).Subcomplex).toSSet ⟶ C :=
    { app := fun _ ↦ ↾fun x ↦ a.val _ (inP x)
      naturality := by
        intro d f g
        ext x
        exact (a.nat _ g.unop (inP x) (inP ((horn n i).toSSet.map g x))).symm }
  obtain ⟨F, hF⟩ := SSet.Quasicategory.hornFilling hi hi' H
  let index {d} (x : Word V d) (h : Set.range x ⊆ Set.range e) : Fin (d.len+1) →o Fin (n+1) :=
    ⟨fun j ↦ (h (Set.mem_range_self j)).choose, by
      intro j k hj
      apply e.le_iff_le.mp
      rw [(h (Set.mem_range_self j)).choose_spec, (h (Set.mem_range_self k)).choose_spec]
      exact x.monotone hj⟩
  let lift {d} (x : Word V d) (h : Set.range x ⊆ Set.range e) : (Δ[n] : SSet.{u}).obj (op d) :=
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (index x h))
  have fac {d} (x : Word V d) (h : Set.range x ⊆ Set.range e) : read (lift x h) = x :=
    DFunLike.ext _ _ fun j ↦ (h (Set.mem_range_self j)).choose_spec
  let v {d} (x : Word V d) (h : Set.range x ∈ P ∪ {s | s ⊆ Set.range e}) :=
    if k : Set.range x ∈ P then a.val x k else F.app _ (lift x (h.resolve_left k))
  have old {d} (x : Word V d) h k : a.val x h = v x k := by unfold v; rw [dite_eq_left h]
  have new {d} (x : Word V d) (h : Set.range x ⊆ Set.range e) k :
      F.app _ (lift x h) = v x k := by
    by_cases hp : Set.range x ∈ P
    · rw [← old x hp k]
      have hm : lift x h ∈ (horn n i).obj _ := by
        rw [mem_horn_iff]
        intro hh
        apply missing
        apply hc _ hp
        rintro _ ⟨⟨j, rfl⟩, hj⟩
        have : j ∈ Set.range (stdSimplex.asOrderHom (lift x h)) ∪ {i} := hh.symm ▸ Set.mem_univ _
        rcases this with ⟨l, rfl⟩ | rfl
        · exact ⟨l, ((h (Set.mem_range_self l)).choose_spec).symm⟩
        · exact (hj rfl).elim
      have hh := ConcreteCategory.congr_hom (congrArg (fun a ↦ a.app (op d)) hF) ⟨_, hm⟩
      refine hh.symm.trans ?_
      change a.val (read (lift x h)) _ = _
      generalize_proofs h₁
      simp only [fac]
    · unfold v; rw [dite_eq_right hp]
  refine ⟨⟨v, ?_⟩, old⟩
  intro d t x f h k
  rcases h with h | h
  · rw [← old x h (Or.inl h), ← old (pre x f) (hc (Set.range_comp_subset_range f.toOrderHom x) h) k]
    exact a.nat _ _ _ _
  · have h' : Set.range (pre x f) ⊆ Set.range e := (Set.range_comp_subset_range f.toOrderHom x).trans h
    rw [← new x h (Or.inr h), ← new _ h' k, ← F.naturality_apply]
    congr 1

variable [Finite V]

private theorem attachSet [C.Quasicategory] (a : Data C P) (hc : Closed P)
    (s : Set V) (p : V) (lo : ∃ x ∈ s, x < p) (hi : ∃ x ∈ s, p < x)
    (shell : ∀ t ⊆ insert p s, ¬ insert p s ⊆ insert p t → t ∈ P)
    (missing : insert p s \ {p} ∉ P) :
    ∃ b : Data C (P ∪ {t | t ⊆ insert p s}), Agrees a b := by
  classical
  let := Fintype.ofFinite V
  let t := (insert p s).toFinset
  have ht : (t : Set V) = insert p s := Set.coe_toFinset _
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr
    (show t.Nonempty from ⟨p, show p ∈ (t : Set V) by rw [ht]; exact .inl rfl⟩))
  let e := t.orderEmbOfFin hn
  have he : Set.range e = insert p s := (t.range_orderEmbOfFin hn).trans ht
  obtain ⟨i, hi₀⟩ : p ∈ Set.range e := he.symm ▸ Set.mem_insert p s
  obtain ⟨x, hx, hxl⟩ := lo
  obtain ⟨y, hy, hyh⟩ := hi
  obtain ⟨j, rfl⟩ : x ∈ Set.range e := he.symm ▸ Set.mem_insert_of_mem _ hx
  rw [← hi₀] at hxl hyh
  obtain ⟨k, rfl⟩ : y ∈ Set.range e := he.symm ▸ Set.mem_insert_of_mem _ hy
  rw [← he] at shell missing ⊢
  exact attach a hc e i (lt_of_le_of_lt (Fin.zero_le j) (e.lt_iff_lt.mp hxl))
    (lt_of_lt_of_le (e.lt_iff_lt.mp hyh) (Fin.le_last k)) (hi₀.symm ▸ shell) (hi₀.symm ▸ missing)

/-- The two keys need only decrease on passing to a face. Equal keys
must determine the pivot, which can then be toggled without changing them. -/
structure Matching (P Q : Complex V) where
  outer : Set V → Set V
  core : Set V → Set V
  pivot : Set V → V
  inside : ∀ s ∈ Q \ P, (∃ x ∈ s, x < pivot s) ∧ (∃ x ∈ s, pivot s < x)
  add : ∀ s ∈ Q \ P, insert (pivot s) s ∈ Q
  drop : ∀ s ∈ Q \ P, s \ {pivot s} ∉ P
  keys : ∀ s ∈ Q \ P, ∀ t ∈ Q \ P, t ⊆ insert (pivot s) s →
    outer t ⊆ outer s ∧ (outer t = outer s → core t ⊆ core s ∧
      (core t = core s → pivot t = pivot s))
  stable : ∀ s ∈ Q \ P, ∀ t ∈ Q \ P, t ⊆ insert (pivot s) s → s ⊆ insert (pivot s) t →
    pivot t = pivot s

omit [LinearOrder V] in
private theorem minimalKey (R : Complex V) (hne : R.Nonempty) (k : Set V → Set V) :
    ∃ s ∈ R, ∀ t ∈ R, k t ⊆ k s → k t = k s := by
  obtain ⟨_, ⟨s, hs, rfl⟩, h⟩ := (Set.toFinite (k '' R)).exists_minimal (hne.image k)
  exact ⟨s, hs, fun t ht ht' ↦ Set.Subset.antisymm ht' (h ⟨t, ht, rfl⟩ ht')⟩

private theorem minimalPair (m : Matching P Q) {R : Complex V} (hr : P ⊆ R)
    (hne : (Q \ R).Nonempty) :
    ∃ s ∈ Q \ R, ∀ t ⊆ insert (m.pivot s) s, ¬ insert (m.pivot s) s ⊆ insert (m.pivot s) t →
      t ∈ Q → t ∈ R := by
  obtain ⟨u, hu, ou⟩ := minimalKey _ hne m.outer
  obtain ⟨v, ⟨hv, ov⟩, cv⟩ := minimalKey {s | s ∈ Q \ R ∧ m.outer s = m.outer u}
    ⟨u, hu, rfl⟩ m.core
  obtain ⟨s, ⟨hs, os, cs⟩, es⟩ := minimalKey
    {s | s ∈ Q \ R ∧ m.outer s = m.outer u ∧ m.core s = m.core v}
    ⟨v, hv, ov, rfl⟩ (fun t ↦ insert (m.pivot t) t)
  refine ⟨s, hs, ?_⟩
  intro t h n ht
  by_contra hn
  obtain ⟨o, c⟩ := m.keys s ⟨hs.1, mt (@hr s) hs.2⟩ t ⟨ht, mt (@hr t) hn⟩ h
  have ot := ou t ⟨ht, hn⟩ (os ▸ o)
  obtain ⟨c, e⟩ := c (ot.trans os.symm)
  have ct := cv t ⟨⟨ht, hn⟩, ot⟩ (cs ▸ c)
  have ep := e (ct.trans cs.symm)
  have eq := es t ⟨⟨ht, hn⟩, ot, ct⟩ (by
    rw [ep]
    exact Set.insert_subset (Set.mem_insert _ _) h)
  change insert (m.pivot t) t = _ at eq
  rw [ep] at eq
  exact n eq.ge

/-- Fill simultaneously, with the originally specified words unchanged. -/
theorem Matching.extend [C.Quasicategory] (m : Matching P Q)
    (hp : Closed P) (hq : Closed Q) (inc : P ⊆ Q) (a : Data C P) :
    ∃ b : Data C Q, Agrees a b := by
  let good : Set (Complex V) := {R | P ⊆ R ∧ R ⊆ Q ∧ Closed R ∧
    (∀ s ∈ Q \ P, s ∈ R → insert (m.pivot s) s ∈ R) ∧ ∃ b : Data C R, Agrees a b}
  obtain ⟨R, ⟨pr, rq, cr, stable, b, ab⟩, mx⟩ := (Set.toFinite good).exists_maximal
    ⟨P, Set.Subset.rfl, inc, hp, fun _ h h' ↦ (h.2 h').elim, a, fun _ _ _ ↦ rfl⟩
  by_cases eq : Q ⊆ R
  · obtain rfl := Set.Subset.antisymm rq eq
    exact ⟨b, ab⟩
  obtain ⟨s, hs, sh⟩ := minimalPair m pr (Set.not_subset.mp eq)
  have ms : s ∈ Q \ P := ⟨hs.1, mt (@pr s) hs.2⟩
  let p := m.pivot s
  have big : insert p s ∈ Q := m.add s ms
  have small : s \ {p} ∈ Q \ P := ⟨hq Set.sdiff_subset hs.1, m.drop s ms⟩
  have missing : insert p s \ {p} ∉ R := by
    have eq : insert p s \ {p} = s \ {p} := by ext; simp
    rw [eq]
    intro h
    have sub : s ⊆ insert p (s \ {p}) := by intro x hx; by_cases e : x = p <;> simp [e, hx]
    have e := m.stable s ms _ small (Set.sdiff_subset.trans (Set.subset_insert _ _)) sub
    have z := stable _ small h
    rw [e] at z
    exact hs.2 (cr sub z)
  obtain ⟨lo, hi⟩ := m.inside s ms
  obtain ⟨c, bc⟩ := attachSet b cr s p lo hi (fun t h n ↦ sh t h n (hq h big)) missing
  have hg : R ∪ {t | t ⊆ insert p s} ∈ good := by
    refine ⟨pr.trans Set.subset_union_left, ?_, ?_, ?_, c, ?_⟩
    · rintro t (h|h)
      · exact rq h
      · exact hq h big
    · rintro t u sub (h|h)
      · exact .inl (cr sub h)
      · exact .inr (sub.trans h)
    · rintro t ht (h|h)
      · exact .inl (stable t ht h)
      by_cases w : insert p s ⊆ insert p t
      · have ep := m.stable s ms t ht h ((Set.subset_insert _ _).trans w)
        exact .inr (Set.insert_subset (ep ▸ Set.mem_insert p s) h)
      · exact .inl (stable t ht (sh t h w ht.1))
    · exact fun x h k ↦ (ab x h (pr h)).trans (bc x (pr h) k)
  exact (hs.2 (mx hg Set.subset_union_left (Or.inr (Set.subset_insert _ _)))).elim

end
end HigherToposTheory.WeakExponentialLimit.HornShell
