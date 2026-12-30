module

public import HigherToposTheory.Chapter7.UnaryOMinimalTransfer
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Order
public import Mathlib.Topology.Order.Basic
public import Mathlib.Data.Finset.Sort

/-!
# O-Minimal Structures and the Monotonicity Theorem (HTT Example 7.2.4.21 prerequisite)

Defines o-minimal structures (`IsOMinimalStructure`) over ordered first-order languages
(`FirstOrder.Language.IsOrdered`) and proves the foundational one-dimensional results of
o-minimal geometry (van den Dries, *Tame Topology and O-minimal Structures*, Ch. 3 §1):

1. **Definable completeness & interval dichotomy** for `UnaryOMinimalTransfer.Presented` sets:
   - `Presented.finite_or_exists_Ioo`: every presented subset of a dense linear order without
     endpoints is either finite or contains a nonempty open interval `Ioo a b`.
   - `Presented.exists_isGLB_of_bddBelow` / `Presented.exists_isLUB_of_bddAbove`: every nonempty
     bounded-below (resp. bounded-above) presented set has an infimum (resp. supremum).
   - `Presented.eventually_right` / `Presented.eventually_left`: local constancy of membership
     just to the right or left of any point.
2. **Definability combinators** for `DefinableOn L A f` (graph-definable functions on `A : Set M`).
3. **The Monotonicity Theorem** (`monotonicity_theorem`, `monotonicity_theorem_interval`):
   for any open interval `I = (Piece.interval lo hi).carrier` (bounded or unbounded) in an
   o-minimal dense linear order without endpoints and any function `f : M → M` definable on `I`,
   there is a finite set `E : Finset M` such that on every open interval `Ioo c d ⊆ I \ ↑E`,
   `f` is continuous (`ContinuousOn f (Ioo c d)`) and either constant, strictly increasing, or
   strictly decreasing.
-/

@[expose] public section

open Set Topology Filter FirstOrder Language
open HigherToposTheory.UnaryOMinimalTransfer
open scoped FirstOrder

namespace HigherToposTheory.OMinimal

section PresentedBasics

variable {M : Type*} [LinearOrder M]

/-- An o-minimal structure in an ordered first-order language `L`: every parametrically definable
unary subset of `M` is a finite union of points and open intervals (`Presented`). -/
def IsOMinimalStructure (L : Language.{u, v}) [L.IsOrdered] (M : Type w)
    [L.Structure M] [LinearOrder M] : Prop :=
  ∀ s : Set M, (Set.univ : Set M).Definable₁ L s → Presented s

/-- A nonempty `Piece.carrier` that is not a singleton contains a nonempty open interval `Ioo a b`. -/
theorem Piece.exists_Ioo_of_interval [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]
    (lo hi : Option M) (hne : (Piece.interval lo hi).carrier.Nonempty) :
    ∃ a b : M, a < b ∧ Ioo a b ⊆ (Piece.interval lo hi).carrier := by
  cases lo with
  | none =>
    cases hi with
    | none =>
      obtain ⟨x⟩ := ‹Nonempty M›
      obtain ⟨y, hxy⟩ := exists_gt x
      exact ⟨x, y, hxy, subset_univ _⟩
    | some b =>
      obtain ⟨y, hyb⟩ := exists_lt b
      obtain ⟨x, hxy⟩ := exists_lt y
      exact ⟨x, y, hxy, fun z hz ↦ hz.2.trans hyb⟩
  | some a =>
    cases hi with
    | none =>
      obtain ⟨x, hax⟩ := exists_gt a
      obtain ⟨y, hxy⟩ := exists_gt x
      exact ⟨x, y, hxy, fun z hz ↦ hax.trans hz.1⟩
    | some b =>
      obtain ⟨z, haz, hzb⟩ := hne
      exact ⟨a, b, haz.trans hzb, Subset.rfl⟩

/-- Every nonempty open interval `Ioo a b` in a dense linear order is infinite. -/
theorem ioo_infinite [DenselyOrdered M] {a b : M} (hab : a < b) : (Ioo a b).Infinite := by
  classical
  intro hfin
  by_cases hne : hfin.toFinset.Nonempty
  · let m := hfin.toFinset.max' hne
    have hm : m ∈ Ioo a b := hfin.mem_toFinset.1 (Finset.max'_mem _ _)
    obtain ⟨z, hmz, hzb⟩ := exists_between hm.2
    have hz : z ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨hm.1.trans hmz, hzb⟩
    exact not_le_of_gt hmz (Finset.le_max' _ z hz)
  · obtain ⟨z, haz, hzb⟩ := exists_between hab
    exact hne ⟨z, hfin.mem_toFinset.2 ⟨haz, hzb⟩⟩

/-- **Interval-or-Finite Dichotomy.** Every `Presented` subset of a dense linear order without
endpoints is either finite or contains a nonempty open interval `Ioo a b`. -/
theorem presented_finite_or_exists_Ioo [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]
    {s : Set M} (hs : Presented s) :
    s.Finite ∨ ∃ a b : M, a < b ∧ Ioo a b ⊆ s := by
  obtain ⟨pieces, rfl⟩ := hs
  by_cases h : ∃ p ∈ pieces, ∃ lo hi, p = .interval lo hi ∧ p.carrier.Nonempty
  · obtain ⟨p, hp, lo, hi, rfl, hne⟩ := h
    obtain ⟨a, b, hab, hsub⟩ := Piece.exists_Ioo_of_interval lo hi hne
    exact Or.inr ⟨a, b, hab, hsub.trans (subset_biUnion_of_mem hp)⟩
  · left
    push Not at h
    refine pieces.finite_toSet.biUnion fun p hp ↦ ?_
    cases p with
    | point x => exact finite_singleton x
    | interval lo hi =>
      rw [h _ hp lo hi rfl]
      exact finite_empty

theorem presented_infinite_iff_exists_Ioo [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M]
    [Nonempty M] {s : Set M} (hs : Presented s) :
    s.Infinite ↔ ∃ a b : M, a < b ∧ Ioo a b ⊆ s := by
  constructor
  · intro hinf
    exact (presented_finite_or_exists_Ioo hs).resolve_left hinf
  · rintro ⟨a, b, hab, hsub⟩
    exact (ioo_infinite hab).mono hsub

/-- Every nonempty bounded-below `Piece.carrier` has an infimum. -/
private theorem piece_exists_isGLB_of_bddBelow [DenselyOrdered M] [NoMinOrder M]
    (p : Piece M) (hne : p.carrier.Nonempty) (hbdd : BddBelow p.carrier) :
    ∃ m : M, IsGLB p.carrier m := by
  cases p with
  | point x => exact ⟨x, isGLB_singleton⟩
  | interval lo hi =>
    cases lo with
    | none =>
      exfalso
      obtain ⟨l, hl⟩ := hbdd
      cases hi with
      | none =>
        obtain ⟨x, hxl⟩ := exists_lt l
        exact not_le_of_gt hxl (hl (mem_univ x))
      | some b =>
        obtain ⟨x, hxb⟩ := exists_lt (min l b)
        have hxl : x < l := lt_of_lt_of_le hxb (min_le_left _ _)
        have hxB : x < b := lt_of_lt_of_le hxb (min_le_right _ _)
        exact not_le_of_gt hxl (hl hxB)
    | some a =>
      refine ⟨a, ?_, ?_⟩
      · cases hi with
        | none => intro x hx; exact le_of_lt hx
        | some b => intro x hx; exact le_of_lt hx.1
      · intro l hl
        by_contra hlt
        push Not at hlt
        cases hi with
        | none =>
          obtain ⟨z, haz, hzl⟩ := exists_between hlt
          exact not_le_of_gt hzl (hl haz)
        | some b =>
          obtain ⟨w, haw, hwb⟩ := hne
          obtain ⟨z, haz, hzmin⟩ := exists_between (lt_min hlt (haw.trans hwb))
          have hzl : z < l := lt_of_lt_of_le hzmin (min_le_left _ _)
          have hzb : z < b := lt_of_lt_of_le hzmin (min_le_right _ _)
          exact not_le_of_gt hzl (hl ⟨haz, hzb⟩)

/-- Every nonempty bounded-above `Piece.carrier` has a supremum. -/
private theorem piece_exists_isLUB_of_bddAbove [DenselyOrdered M] [NoMaxOrder M]
    (p : Piece M) (hne : p.carrier.Nonempty) (hbdd : BddAbove p.carrier) :
    ∃ m : M, IsLUB p.carrier m := by
  cases p with
  | point x => exact ⟨x, isLUB_singleton⟩
  | interval lo hi =>
    cases hi with
    | none =>
      exfalso
      obtain ⟨u, hu⟩ := hbdd
      cases lo with
      | none =>
        obtain ⟨x, hux⟩ := exists_gt u
        exact not_le_of_gt hux (hu (mem_univ x))
      | some a =>
        obtain ⟨x, hax⟩ := exists_gt (max u a)
        have hux : u < x := lt_of_le_of_lt (le_max_left _ _) hax
        have haX : a < x := lt_of_le_of_lt (le_max_right _ _) hax
        exact not_le_of_gt hux (hu haX)
    | some b =>
      refine ⟨b, ?_, ?_⟩
      · cases lo with
        | none => intro x hx; exact le_of_lt hx
        | some a => intro x hx; exact le_of_lt hx.2
      · intro u hu
        by_contra hlt
        push Not at hlt
        cases lo with
        | none =>
          obtain ⟨z, huz, hzb⟩ := exists_between hlt
          exact not_le_of_gt huz (hu hzb)
        | some a =>
          obtain ⟨w, haw, hwb⟩ := hne
          obtain ⟨z, hzmax, hzb⟩ := exists_between (max_lt hlt (haw.trans hwb))
          have huz : u < z := lt_of_le_of_lt (le_max_left _ _) hzmax
          have haz : a < z := lt_of_le_of_lt (le_max_right _ _) hzmax
          exact not_le_of_gt huz (hu ⟨haz, hzb⟩)

/-- **Definable completeness (infimum).** Every nonempty bounded-below `Presented` set in a dense
linear order without minimum has a greatest lower bound. -/
theorem presented_exists_isGLB_of_bddBelow [DenselyOrdered M] [NoMinOrder M]
    {s : Set M} (hs : Presented s) (hne : s.Nonempty) (hbdd : BddBelow s) :
    ∃ m : M, IsGLB s m := by
  classical
  obtain ⟨pieces, rfl⟩ := hs
  induction pieces using Finset.induction_on with
  | empty =>
    simp at hne
  | @insert p t hp ih =>
    have hEq : (⋃ q ∈ insert p t, q.carrier) = p.carrier ∪ (⋃ q ∈ t, q.carrier) := by
      simp
    rw [hEq] at hne hbdd ⊢
    by_cases hneP : p.carrier.Nonempty
    · obtain ⟨m₁, hm₁⟩ := piece_exists_isGLB_of_bddBelow p hneP (hbdd.mono subset_union_left)
      by_cases hneT : (⋃ q ∈ t, q.carrier).Nonempty
      · obtain ⟨m₂, hm₂⟩ := ih hneT (hbdd.mono subset_union_right)
        exact ⟨min m₁ m₂, hm₁.union hm₂⟩
      · rw [not_nonempty_iff_eq_empty] at hneT
        rw [hneT, union_empty]
        exact ⟨m₁, hm₁⟩
    · rw [not_nonempty_iff_eq_empty] at hneP
      rw [hneP, empty_union] at hne hbdd ⊢
      exact ih hne hbdd

/-- **Definable completeness (supremum).** Every nonempty bounded-above `Presented` set in a dense
linear order without maximum has a least upper bound. -/
theorem presented_exists_isLUB_of_bddAbove [DenselyOrdered M] [NoMaxOrder M]
    {s : Set M} (hs : Presented s) (hne : s.Nonempty) (hbdd : BddAbove s) :
    ∃ m : M, IsLUB s m := by
  classical
  obtain ⟨pieces, rfl⟩ := hs
  induction pieces using Finset.induction_on with
  | empty =>
    simp at hne
  | @insert p t hp ih =>
    have hEq : (⋃ q ∈ insert p t, q.carrier) = p.carrier ∪ (⋃ q ∈ t, q.carrier) := by
      simp
    rw [hEq] at hne hbdd ⊢
    by_cases hneP : p.carrier.Nonempty
    · obtain ⟨m₁, hm₁⟩ := piece_exists_isLUB_of_bddAbove p hneP (hbdd.mono subset_union_left)
      by_cases hneT : (⋃ q ∈ t, q.carrier).Nonempty
      · obtain ⟨m₂, hm₂⟩ := ih hneT (hbdd.mono subset_union_right)
        exact ⟨max m₁ m₂, hm₁.union hm₂⟩
      · rw [not_nonempty_iff_eq_empty] at hneT
        rw [hneT, union_empty]
        exact ⟨m₁, hm₁⟩
    · rw [not_nonempty_iff_eq_empty] at hneP
      rw [hneP, empty_union] at hne hbdd ⊢
      exact ih hne hbdd

/-- Near any point `x` from the right, a `Presented` set either contains `(x, y)` or is disjoint
from `(x, y)` for some `y > x`. -/
theorem presented_eventually_right [DenselyOrdered M] [NoMaxOrder M]
    {s : Set M} (hs : Presented s) (x : M) :
    ∃ y : M, x < y ∧ (Ioo x y ⊆ s ∨ Disjoint (Ioo x y) s) := by
  classical
  obtain ⟨pieces, rfl⟩ := hs
  induction pieces using Finset.induction_on with
  | empty =>
    obtain ⟨y, hxy⟩ := exists_gt x
    exact ⟨y, hxy, Or.inr (by simp)⟩
  | @insert p t _ ih =>
    obtain ⟨y₁, hxy₁, h₁⟩ := ih
    have hEq : (⋃ q ∈ insert p t, q.carrier) = p.carrier ∪ (⋃ q ∈ t, q.carrier) := by
      simp
    rw [hEq]
    rcases h₁ with hIn | hDisj
    · exact ⟨y₁, hxy₁, Or.inl (hIn.trans subset_union_right)⟩
    · cases p with
      | point a =>
        by_cases hxa : x < a
        · exact ⟨min y₁ a, lt_min hxy₁ hxa, Or.inr (Set.disjoint_left.mpr fun z hz hmem ↦ by
            rcases hmem with rfl | hT
            · exact not_lt_of_ge (min_le_right _ _) hz.2
            · exact Set.disjoint_left.mp hDisj ⟨hz.1, lt_of_lt_of_le hz.2 (min_le_left _ _)⟩ hT)⟩
        · exact ⟨y₁, hxy₁, Or.inr (Set.disjoint_left.mpr fun z hz hmem ↦ by
            rcases hmem with rfl | hT
            · exact hxa hz.1
            · exact Set.disjoint_left.mp hDisj hz hT)⟩
      | interval lo hi =>
        have hCase : (∃ y₂, x < y₂ ∧ Ioo x y₂ ⊆ (Piece.interval lo hi).carrier) ∨
            (∃ y₂, x < y₂ ∧ Disjoint (Ioo x y₂) (Piece.interval lo hi).carrier) := by
          cases lo with
          | none =>
            cases hi with
            | none => exact Or.inl ⟨y₁, hxy₁, subset_univ _⟩
            | some b =>
              by_cases hxb : x < b
              · exact Or.inl ⟨b, hxb, fun z hz ↦ hz.2⟩
              · exact Or.inr ⟨y₁, hxy₁, Set.disjoint_left.mpr fun z hz hzb ↦
                  hxb (hz.1.trans hzb)⟩
          | some a =>
            by_cases hax : a ≤ x
            · cases hi with
              | none => exact Or.inl ⟨y₁, hxy₁, fun z hz ↦ lt_of_le_of_lt hax hz.1⟩
              | some b =>
                by_cases hxb : x < b
                · exact Or.inl ⟨b, hxb, fun z hz ↦ ⟨lt_of_le_of_lt hax hz.1, hz.2⟩⟩
                · exact Or.inr ⟨y₁, hxy₁, Set.disjoint_left.mpr fun z hz hzab ↦
                    hxb (hz.1.trans hzab.2)⟩
            · push Not at hax
              exact Or.inr ⟨a, hax, Set.disjoint_left.mpr fun z hz hzab ↦ by
                cases hi with
                | none => exact not_lt_of_gt hzab hz.2
                | some b => exact not_lt_of_gt hzab.1 hz.2⟩
        rcases hCase with ⟨y₂, hxy₂, hSub⟩ | ⟨y₂, hxy₂, hD₂⟩
        · exact ⟨y₂, hxy₂, Or.inl (hSub.trans subset_union_left)⟩
        · refine ⟨min y₁ y₂, lt_min hxy₁ hxy₂, Or.inr (Set.disjoint_left.mpr fun z hz hmem ↦ ?_)⟩
          rcases hmem with hP | hT
          · exact Set.disjoint_left.mp hD₂ ⟨hz.1, lt_of_lt_of_le hz.2 (min_le_right _ _)⟩ hP
          · exact Set.disjoint_left.mp hDisj ⟨hz.1, lt_of_lt_of_le hz.2 (min_le_left _ _)⟩ hT

/-- Near any point `x` from the left, a `Presented` set either contains `(w, x)` or is disjoint
from `(w, x)` for some `w < x`. -/
theorem presented_eventually_left [DenselyOrdered M] [NoMinOrder M]
    {s : Set M} (hs : Presented s) (x : M) :
    ∃ w : M, w < x ∧ (Ioo w x ⊆ s ∨ Disjoint (Ioo w x) s) := by
  classical
  obtain ⟨pieces, rfl⟩ := hs
  induction pieces using Finset.induction_on with
  | empty =>
    obtain ⟨w, hwx⟩ := exists_lt x
    exact ⟨w, hwx, Or.inr (by simp)⟩
  | @insert p t _ ih =>
    obtain ⟨w₁, hw₁x, h₁⟩ := ih
    have hEq : (⋃ q ∈ insert p t, q.carrier) = p.carrier ∪ (⋃ q ∈ t, q.carrier) := by
      simp
    rw [hEq]
    rcases h₁ with hIn | hDisj
    · exact ⟨w₁, hw₁x, Or.inl (hIn.trans subset_union_right)⟩
    · cases p with
      | point a =>
        by_cases hax : a < x
        · exact ⟨max w₁ a, max_lt hw₁x hax, Or.inr (Set.disjoint_left.mpr fun z hz hmem ↦ by
            rcases hmem with rfl | hT
            · exact not_lt_of_ge (le_max_right _ _) hz.1
            · exact Set.disjoint_left.mp hDisj ⟨lt_of_le_of_lt (le_max_left _ _) hz.1, hz.2⟩ hT)⟩
        · exact ⟨w₁, hw₁x, Or.inr (Set.disjoint_left.mpr fun z hz hmem ↦ by
            rcases hmem with rfl | hT
            · exact hax hz.2
            · exact Set.disjoint_left.mp hDisj hz hT)⟩
      | interval lo hi =>
        have hCase : (∃ w₂, w₂ < x ∧ Ioo w₂ x ⊆ (Piece.interval lo hi).carrier) ∨
            (∃ w₂, w₂ < x ∧ Disjoint (Ioo w₂ x) (Piece.interval lo hi).carrier) := by
          cases hi with
          | none =>
            cases lo with
            | none => exact Or.inl ⟨w₁, hw₁x, subset_univ _⟩
            | some a =>
              by_cases hax : a < x
              · exact Or.inl ⟨a, hax, fun z hz ↦ hz.1⟩
              · exact Or.inr ⟨w₁, hw₁x, Set.disjoint_left.mpr fun z hz haz ↦
                  hax (haz.trans hz.2)⟩
          | some b =>
            by_cases hxb : x ≤ b
            · cases lo with
              | none => exact Or.inl ⟨w₁, hw₁x, fun z hz ↦ lt_of_lt_of_le hz.2 hxb⟩
              | some a =>
                by_cases hax : a < x
                · exact Or.inl ⟨a, hax, fun z hz ↦ ⟨hz.1, lt_of_lt_of_le hz.2 hxb⟩⟩
                · exact Or.inr ⟨w₁, hw₁x, Set.disjoint_left.mpr fun z hz hzab ↦
                    hax (hzab.1.trans hz.2)⟩
            · push Not at hxb
              exact Or.inr ⟨b, hxb, Set.disjoint_left.mpr fun z hz hzab ↦ by
                cases lo with
                | none => exact not_lt_of_gt hzab hz.1
                | some a => exact not_lt_of_gt hzab.2 hz.1⟩
        rcases hCase with ⟨w₂, hw₂x, hSub⟩ | ⟨w₂, hw₂x, hD₂⟩
        · exact ⟨w₂, hw₂x, Or.inl (hSub.trans subset_union_left)⟩
        · refine ⟨max w₁ w₂, max_lt hw₁x hw₂x, Or.inr (Set.disjoint_left.mpr fun z hz hmem ↦ ?_)⟩
          rcases hmem with hP | hT
          · exact Set.disjoint_left.mp hD₂ ⟨lt_of_le_of_lt (le_max_right _ _) hz.1, hz.2⟩ hP
          · exact Set.disjoint_left.mp hDisj ⟨lt_of_le_of_lt (le_max_left _ _) hz.1, hz.2⟩ hT

end PresentedBasics

/-! ### Definability combinators for ordered languages -/

section GeneralDefinability

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- A function `f : M → M` is parametrically definable on `A : Set M` if its restricted graph
`{ (x, y) | x ∈ A ∧ f x = y }` is parametrically definable in `(M, L)`. -/
def DefinableOn (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M) (f : M → M) : Prop :=
  (Set.univ : Set M).Definable₂ L { p : M × M | p.1 ∈ A ∧ f p.1 = p.2 }

theorem definable_exists {α β : Type*} [Finite β] {s : Set ((α ⊕ β) → M)}
    (hs : (Set.univ : Set M).Definable L s) :
    (Set.univ : Set M).Definable L { v : α → M | ∃ u : β → M, Sum.elim v u ∈ s } :=
  hs.exists_of_finite

theorem definable_forall {α β : Type*} [Finite β] {s : Set ((α ⊕ β) → M)}
    (hs : (Set.univ : Set M).Definable L s) :
    (Set.univ : Set M).Definable L { v : α → M | ∀ u : β → M, Sum.elim v u ∈ s } :=
  hs.forall_of_finite

theorem definable_imp {α : Type*} {s t : Set (α → M)}
    (hs : (Set.univ : Set M).Definable L s) (ht : (Set.univ : Set M).Definable L t) :
    (Set.univ : Set M).Definable L { v : α → M | v ∈ s → v ∈ t } := by
  have h : { v : α → M | v ∈ s → v ∈ t } = sᶜ ∪ t := by
    ext v; simp [imp_iff_not_or]
  rw [h]
  exact hs.compl.union ht

theorem definable_eq (L : Language.{u, v}) [L.Structure M] {α : Type*} (i j : α) :
    (Set.univ : Set M).Definable L { v : α → M | v i = v j } := by
  refine ⟨(Term.var i).equal (Term.var j), ?_⟩
  ext v
  simp

theorem definable₁_of_definable {s : Set M} {t : Set (Fin 1 → M)}
    (ht : (Set.univ : Set M).Definable L t) (heq : ∀ v : Fin 1 → M, v 0 ∈ s ↔ v ∈ t) :
    (Set.univ : Set M).Definable₁ L s := by
  have h : { v : Fin 1 → M | v 0 ∈ s } = t := Set.ext heq
  simpa [Set.Definable₁, h] using ht

theorem definable₂_of_definable {R : Set (M × M)} {t : Set (Fin 2 → M)}
    (ht : (Set.univ : Set M).Definable L t) (heq : ∀ v : Fin 2 → M, (v 0, v 1) ∈ R ↔ v ∈ t) :
    (Set.univ : Set M).Definable₂ L R := by
  have h : { v : Fin 2 → M | (v 0, v 1) ∈ R } = t := Set.ext heq
  simpa [Set.Definable₂, h] using ht

theorem definableOn_of_definable {A : Set M} {f : M → M} {t : Set (Fin 2 → M)}
    (ht : (Set.univ : Set M).Definable L t)
    (heq : ∀ v : Fin 2 → M, (v 0 ∈ A ∧ f (v 0) = v 1) ↔ v ∈ t) :
    DefinableOn L A f :=
  definable₂_of_definable ht heq

theorem definable₁_inter {s t : Set M} (hs : (Set.univ : Set M).Definable₁ L s)
    (ht : (Set.univ : Set M).Definable₁ L t) : (Set.univ : Set M).Definable₁ L (s ∩ t) :=
  definable₁_of_definable (hs.inter ht) fun _ ↦ Iff.rfl

theorem definable₁_union {s t : Set M} (hs : (Set.univ : Set M).Definable₁ L s)
    (ht : (Set.univ : Set M).Definable₁ L t) : (Set.univ : Set M).Definable₁ L (s ∪ t) :=
  definable₁_of_definable (hs.union ht) fun _ ↦ Iff.rfl

theorem definable₁_sdiff {s t : Set M} (hs : (Set.univ : Set M).Definable₁ L s)
    (ht : (Set.univ : Set M).Definable₁ L t) : (Set.univ : Set M).Definable₁ L (s \ t) :=
  definable₁_of_definable (hs.sdiff ht) fun _ ↦ Iff.rfl

theorem definable₁_compl {s : Set M} (hs : (Set.univ : Set M).Definable₁ L s) :
    (Set.univ : Set M).Definable₁ L sᶜ :=
  definable₁_of_definable hs.compl fun _ ↦ Iff.rfl

theorem DefinableOn.definable_graph_coords {α : Type*} {A : Set M} {f : M → M}
    (hf : DefinableOn L A f) (i j : α) :
    (Set.univ : Set M).Definable L { v : α → M | v i ∈ A ∧ f (v i) = v j } := by
  let g : Fin 2 → α := ![i, j]
  have h := hf.preimage_comp g
  convert h using 1
  ext v
  simp [g]

theorem DefinableOn.definable_apply_eq_apply {α : Type*} {A : Set M} {f : M → M}
    (hf : DefinableOn L A f) (i j : α) :
    (Set.univ : Set M).Definable L { v : α → M | v i ∈ A ∧ v j ∈ A ∧ f (v i) = f (v j) } := by
  have h1 := hf.definable_graph_coords (α := α ⊕ Unit) (Sum.inl i) (Sum.inr ())
  have h2 := hf.definable_graph_coords (α := α ⊕ Unit) (Sum.inl j) (Sum.inr ())
  have h := definable_exists (h1.inter h2)
  convert h using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨hi, hj, heq⟩
    exact ⟨fun _ ↦ f (v i), ⟨hi, rfl⟩, ⟨hj, heq.symm⟩⟩
  · rintro ⟨u, ⟨hi, hu1⟩, ⟨hj, hu2⟩⟩
    exact ⟨hi, hj, hu1.trans hu2.symm⟩

theorem DefinableOn.definable_dom_coord {α : Type*} {A : Set M} {f : M → M}
    (hf : DefinableOn L A f) (i : α) :
    (Set.univ : Set M).Definable L { v : α → M | v i ∈ A } := by
  have h := definable_exists (hf.definable_graph_coords (α := α ⊕ Unit) (Sum.inl i) (Sum.inr ()))
  convert h using 1
  ext v
  simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun hi ↦ ⟨fun _ ↦ f (v i), hi, rfl⟩, fun ⟨_, hi, _⟩ ↦ hi⟩

theorem DefinableOn.restrict {A B : Set M} {f : M → M} (hf : DefinableOn L A f)
    (hB : (Set.univ : Set M).Definable₁ L B) (hBA : B ⊆ A) : DefinableOn L B f := by
  have hB2 : (Set.univ : Set M).Definable L { v : Fin 2 → M | v 0 ∈ B } :=
    hB.preimage_comp (fun _ : Fin 1 ↦ (0 : Fin 2))
  refine definableOn_of_definable (hf.inter hB2) fun v ↦ ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hBA h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩

end GeneralDefinability

section DefinabilityHelpers

variable {L : Language.{u, v}} [L.IsOrdered]
variable {M : Type w} [L.Structure M] [LinearOrder M] [L.OrderedStructure M]

theorem definable_le (L : Language.{u, v}) [L.IsOrdered] [L.Structure M] [L.OrderedStructure M]
    {α : Type*} (i j : α) :
    (Set.univ : Set M).Definable L { v : α → M | v i ≤ v j } := by
  let φ : L[[(Set.univ : Set M)]].Formula α :=
    ((L.lhomWithConstants (Set.univ : Set M)).onFormula
      ((Term.var (Sum.inl i)).le (Term.var (Sum.inl j))))
  refine ⟨φ, ?_⟩
  ext v
  simp [φ, Term.le, Formula.Realize]

theorem definable_lt (L : Language.{u, v}) [L.IsOrdered] [L.Structure M] [L.OrderedStructure M]
    {α : Type*} (i j : α) :
    (Set.univ : Set M).Definable L { v : α → M | v i < v j } := by
  have h : { v : α → M | v i < v j } =
      { v : α → M | v i ≤ v j } ∩ ({ v : α → M | v j ≤ v i })ᶜ := by
    ext v; exact lt_iff_le_not_ge
  rw [h]
  exact (definable_le L i j).inter (definable_le L j i).compl

theorem definable_le_const (L : Language.{u, v}) [L.IsOrdered] [L.Structure M] [L.OrderedStructure M]
    {α : Type*} (i : α) (c : M) :
    (Set.univ : Set M).Definable L { v : α → M | v i ≤ c } := by
  have h : (Set.univ : Set M).Definable L
      { v : (α ⊕ Unit) → M | v (Sum.inl i) ≤ v (Sum.inr ()) } :=
    definable_le L (Sum.inl i) (Sum.inr ())
  obtain ⟨φ, hφ⟩ := h
  let sub : α ⊕ Unit → L[[(Set.univ : Set M)]].Term α
    | .inl a => Term.var a
    | .inr () => (L.con (⟨c, trivial⟩ : (Set.univ : Set M))).term
  refine ⟨φ.subst sub, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.Realize, BoundedFormula.realize_subst]
  have hv := Set.ext_iff.mp hφ (Sum.elim v (fun _ ↦ c))
  have hsub : (fun x ↦ (sub x).realize v) = Sum.elim v (fun _ ↦ c) := by
    funext x; cases x <;> rfl
  rw [hsub]
  exact hv

theorem definable_const_le (L : Language.{u, v}) [L.IsOrdered] [L.Structure M] [L.OrderedStructure M]
    {α : Type*} (c : M) (i : α) :
    (Set.univ : Set M).Definable L { v : α → M | c ≤ v i } := by
  have h : (Set.univ : Set M).Definable L
      { v : (α ⊕ Unit) → M | v (Sum.inr ()) ≤ v (Sum.inl i) } :=
    definable_le L (Sum.inr ()) (Sum.inl i)
  obtain ⟨φ, hφ⟩ := h
  let sub : α ⊕ Unit → L[[(Set.univ : Set M)]].Term α
    | .inl a => Term.var a
    | .inr () => (L.con (⟨c, trivial⟩ : (Set.univ : Set M))).term
  refine ⟨φ.subst sub, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.Realize, BoundedFormula.realize_subst]
  have hv := Set.ext_iff.mp hφ (Sum.elim v (fun _ ↦ c))
  have hsub : (fun x ↦ (sub x).realize v) = Sum.elim v (fun _ ↦ c) := by
    funext x; cases x <;> rfl
  rw [hsub]
  exact hv

theorem definable_lt_const (L : Language.{u, v}) [L.IsOrdered] [L.Structure M] [L.OrderedStructure M]
    {α : Type*} (i : α) (c : M) :
    (Set.univ : Set M).Definable L { v : α → M | v i < c } := by
  have h : { v : α → M | v i < c } =
      { v : α → M | v i ≤ c } ∩ ({ v : α → M | c ≤ v i })ᶜ := by
    ext v; exact lt_iff_le_not_ge
  rw [h]
  exact (definable_le_const L i c).inter (definable_const_le L c i).compl

theorem definable_const_lt (L : Language.{u, v}) [L.IsOrdered] [L.Structure M] [L.OrderedStructure M]
    {α : Type*} (c : M) (i : α) :
    (Set.univ : Set M).Definable L { v : α → M | c < v i } := by
  have h : { v : α → M | c < v i } =
      { v : α → M | c ≤ v i } ∩ ({ v : α → M | v i ≤ c })ᶜ := by
    ext v; exact lt_iff_le_not_ge
  rw [h]
  exact (definable_const_le L c i).inter (definable_le_const L i c).compl

theorem definable_eq_const (L : Language.{u, v}) [L.IsOrdered] [L.Structure M] [L.OrderedStructure M]
    {α : Type*} (i : α) (c : M) :
    (Set.univ : Set M).Definable L { v : α → M | v i = c } := by
  have h : { v : α → M | v i = c } = { v : α → M | v i ≤ c } ∩ { v : α → M | c ≤ v i } := by
    ext v; simp [le_antisymm_iff]
  rw [h]
  exact (definable_le_const L i c).inter (definable_const_le L c i)

theorem definable_mem_Ioo (L : Language.{u, v}) [L.IsOrdered] [L.Structure M] [L.OrderedStructure M]
    {α : Type*} (i : α) (a b : M) :
    (Set.univ : Set M).Definable L { v : α → M | v i ∈ Ioo a b } :=
  (definable_const_lt L a i).inter (definable_lt_const L i b)

theorem definable₁_mem_Ioo (L : Language.{u, v}) [L.IsOrdered] [L.Structure M] [L.OrderedStructure M]
    (a b : M) : (Set.univ : Set M).Definable₁ L (Ioo a b) :=
  definable₁_of_definable (definable_mem_Ioo L (0 : Fin 1) a b) fun _ ↦ Iff.rfl

theorem definable₁_Iic (L : Language.{u, v}) [L.IsOrdered] [L.Structure M] [L.OrderedStructure M]
    (c : M) : (Set.univ : Set M).Definable₁ L (Iic c) :=
  definable₁_of_definable (definable_le_const L (0 : Fin 1) c) fun _ ↦ Iff.rfl

theorem definable₁_Ici (L : Language.{u, v}) [L.IsOrdered] [L.Structure M] [L.OrderedStructure M]
    (c : M) : (Set.univ : Set M).Definable₁ L (Ici c) :=
  definable₁_of_definable (definable_const_le L c (0 : Fin 1)) fun _ ↦ Iff.rfl

theorem definable_mem_interval (L : Language.{u, v}) [L.IsOrdered] [L.Structure M]
    [L.OrderedStructure M] {α : Type*} (i : α) (lo hi : Option M) :
    (Set.univ : Set M).Definable L { v : α → M | v i ∈ (Piece.interval lo hi).carrier } := by
  cases lo with
  | none =>
    cases hi with
    | none => simp [Piece.carrier]
    | some b => exact definable_lt_const L i b
  | some a =>
    cases hi with
    | none => exact definable_const_lt L a i
    | some b => exact definable_mem_Ioo L i a b

theorem definable₁_mem_interval (L : Language.{u, v}) [L.IsOrdered] [L.Structure M]
    [L.OrderedStructure M] (lo hi : Option M) :
    (Set.univ : Set M).Definable₁ L (Piece.interval lo hi).carrier :=
  definable₁_of_definable (definable_mem_interval L (0 : Fin 1) lo hi) fun _ ↦ Iff.rfl

theorem DefinableOn.definable_apply_lt_apply {α : Type*} {A : Set M} {f : M → M}
    (hf : DefinableOn L A f) (i j : α) :
    (Set.univ : Set M).Definable L { v : α → M | v i ∈ A ∧ v j ∈ A ∧ f (v i) < f (v j) } := by
  have h1 := hf.definable_graph_coords (α := α ⊕ Fin 2) (Sum.inl i) (Sum.inr 0)
  have h2 := hf.definable_graph_coords (α := α ⊕ Fin 2) (Sum.inl j) (Sum.inr 1)
  have h3 := definable_lt L (M := M) (α := α ⊕ Fin 2) (Sum.inr 0) (Sum.inr 1)
  have h := definable_exists ((h1.inter h2).inter h3)
  convert h using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨hi, hj, hlt⟩
    exact ⟨![f (v i), f (v j)], ⟨⟨hi, rfl⟩, ⟨hj, rfl⟩⟩, hlt⟩
  · rintro ⟨u, ⟨⟨hi, hu0⟩, ⟨hj, hu1⟩⟩, hlt⟩
    exact ⟨hi, hj, hu0.symm ▸ hu1.symm ▸ hlt⟩

theorem DefinableOn.restrict_Ioo {A : Set M} {f : M → M} (hf : DefinableOn L A f)
    {c d : M} (hSub : Ioo c d ⊆ A) : DefinableOn L (Ioo c d) f :=
  hf.restrict (definable₁_mem_Ioo L c d) hSub

theorem DefinableOn.definable₁_image_Ioo {A : Set M} {f : M → M} (hf : DefinableOn L A f)
    {c d : M} (hSub : Ioo c d ⊆ A) : (Set.univ : Set M).Definable₁ L (f '' Ioo c d) := by
  have h1 := (hf.restrict_Ioo hSub).definable_graph_coords (α := Fin 1 ⊕ Unit)
    (Sum.inr ()) (Sum.inl 0)
  have h := definable_exists h1
  refine definable₁_of_definable h fun v ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_image, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨fun _ ↦ x, hx, hfx⟩, fun ⟨u, hu, hfu⟩ ↦ ⟨u (), hu, hfu⟩⟩

theorem DefinableOn.definable₁_fiber {A : Set M} {f : M → M} (hf : DefinableOn L A f) (y : M) :
    (Set.univ : Set M).Definable₁ L { x : M | x ∈ A ∧ f x = y } := by
  have h1 := hf.definable_graph_coords (α := Fin 1 ⊕ Unit) (Sum.inl 0) (Sum.inr ())
  have h2 := definable_eq_const L (α := Fin 1 ⊕ Unit) (Sum.inr ()) y
  have h := definable_exists (h1.inter h2)
  refine definable₁_of_definable h fun v ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨hA, hfx⟩; exact ⟨fun _ ↦ y, ⟨hA, hfx⟩, rfl⟩
  · rintro ⟨u, ⟨hA, hfu⟩, huy⟩; exact ⟨hA, hfu.trans huy⟩

theorem DefinableOn.definable₁_lt_val {A : Set M} {f : M → M} (hf : DefinableOn L A f) (y : M) :
    (Set.univ : Set M).Definable₁ L { x : M | x ∈ A ∧ f x < y } := by
  have h1 := hf.definable_graph_coords (α := Fin 1 ⊕ Unit) (Sum.inl 0) (Sum.inr ())
  have h2 := definable_lt_const L (α := Fin 1 ⊕ Unit) (Sum.inr ()) y
  have h := definable_exists (h1.inter h2)
  refine definable₁_of_definable h fun v ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨hA, hlt⟩ ↦ ⟨fun _ ↦ f (v 0), ⟨hA, rfl⟩, hlt⟩,
    fun ⟨u, ⟨hA, hfu⟩, hlt⟩ ↦ ⟨hA, hfu ▸ hlt⟩⟩

theorem DefinableOn.definable₁_val_lt {A : Set M} {f : M → M} (hf : DefinableOn L A f) (y : M) :
    (Set.univ : Set M).Definable₁ L { x : M | x ∈ A ∧ y < f x } := by
  have h1 := hf.definable_graph_coords (α := Fin 1 ⊕ Unit) (Sum.inl 0) (Sum.inr ())
  have h2 := definable_const_lt L (α := Fin 1 ⊕ Unit) y (Sum.inr ())
  have h := definable_exists (h1.inter h2)
  refine definable₁_of_definable h fun v ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨hA, hlt⟩ ↦ ⟨fun _ ↦ f (v 0), ⟨hA, rfl⟩, hlt⟩,
    fun ⟨u, ⟨hA, hfu⟩, hlt⟩ ↦ ⟨hA, hfu ▸ hlt⟩⟩

theorem DefinableOn.definable₁_le_val {A : Set M} {f : M → M} (hf : DefinableOn L A f) (y : M) :
    (Set.univ : Set M).Definable₁ L { x : M | x ∈ A ∧ f x ≤ y } := by
  have h1 := hf.definable_graph_coords (α := Fin 1 ⊕ Unit) (Sum.inl 0) (Sum.inr ())
  have h2 := definable_le_const L (α := Fin 1 ⊕ Unit) (Sum.inr ()) y
  have h := definable_exists (h1.inter h2)
  refine definable₁_of_definable h fun v ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨hA, hle⟩ ↦ ⟨fun _ ↦ f (v 0), ⟨hA, rfl⟩, hle⟩,
    fun ⟨u, ⟨hA, hfu⟩, hle⟩ ↦ ⟨hA, hfu ▸ hle⟩⟩

theorem DefinableOn.definable₁_val_le {A : Set M} {f : M → M} (hf : DefinableOn L A f) (y : M) :
    (Set.univ : Set M).Definable₁ L { x : M | x ∈ A ∧ y ≤ f x } := by
  have h1 := hf.definable_graph_coords (α := Fin 1 ⊕ Unit) (Sum.inl 0) (Sum.inr ())
  have h2 := definable_const_le L (α := Fin 1 ⊕ Unit) y (Sum.inr ())
  have h := definable_exists (h1.inter h2)
  refine definable₁_of_definable h fun v ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨hA, hle⟩ ↦ ⟨fun _ ↦ f (v 0), ⟨hA, rfl⟩, hle⟩,
    fun ⟨u, ⟨hA, hfu⟩, hle⟩ ↦ ⟨hA, hfu ▸ hle⟩⟩

/-- Parametrized `IsGLB` graph: if `R ⊆ M × M` is definable, then `{ (x, y) | IsGLB {z | R x z} y }`
is definable. -/
private theorem definable₂_isGLB {R : Set (M × M)} (hR : (Set.univ : Set M).Definable₂ L R) :
    (Set.univ : Set M).Definable₂ L { p : M × M | IsGLB { z : M | (p.1, z) ∈ R } p.2 } := by
  have hR_xz : (Set.univ : Set M).Definable L
      { v : (Fin 2 ⊕ Unit) → M | (v (Sum.inl 0), v (Sum.inr ())) ∈ R } := by
    have h := hR.preimage_comp (![Sum.inl (0 : Fin 2), Sum.inr ()] : Fin 2 → Fin 2 ⊕ Unit)
    convert h using 1
    ext v; simp
  have hLB : (Set.univ : Set M).Definable L
      { v : Fin 2 → M | ∀ z : M, (v 0, z) ∈ R → v 1 ≤ z } := by
    have h := definable_forall (definable_imp hR_xz (definable_le L (Sum.inl 1) (Sum.inr ())))
    convert h using 1
    ext v
    simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun h u ↦ h (u ()), fun h z ↦ h (fun _ ↦ z)⟩
  have hR_xwz : (Set.univ : Set M).Definable L
      { v : ((Fin 2 ⊕ Unit) ⊕ Unit) → M | (v (Sum.inl (Sum.inl 0)), v (Sum.inr ())) ∈ R } := by
    have h := hR.preimage_comp
      (![Sum.inl (Sum.inl (0 : Fin 2)), Sum.inr ()] : Fin 2 → (Fin 2 ⊕ Unit) ⊕ Unit)
    convert h using 1
    ext v; simp
  have hLBw : (Set.univ : Set M).Definable L
      { v : (Fin 2 ⊕ Unit) → M | ∀ z : M, (v (Sum.inl 0), z) ∈ R → v (Sum.inr ()) ≤ z } := by
    have h := definable_forall (definable_imp hR_xwz
      (definable_le L (Sum.inl (Sum.inr ())) (Sum.inr ())))
    convert h using 1
    ext v
    simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun h u ↦ h (u ()), fun h z ↦ h (fun _ ↦ z)⟩
  have hGLB2 : (Set.univ : Set M).Definable L
      { v : Fin 2 → M | ∀ w : M, (∀ z : M, (v 0, z) ∈ R → w ≤ z) → w ≤ v 1 } := by
    have h := definable_forall (definable_imp hLBw (definable_le L (Sum.inr ()) (Sum.inl 1)))
    convert h using 1
    ext v
    simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun h u ↦ h (u ()), fun h w ↦ h (fun _ ↦ w)⟩
  refine definable₂_of_definable (hLB.inter hGLB2) fun v ↦ ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, IsGLB, IsGreatest, lowerBounds, upperBounds]

/-- Parametrized `IsLUB` graph: if `R ⊆ M × M` is definable, then `{ (x, y) | IsLUB {z | R x z} y }`
is definable. -/
private theorem definable₂_isLUB {R : Set (M × M)} (hR : (Set.univ : Set M).Definable₂ L R) :
    (Set.univ : Set M).Definable₂ L { p : M × M | IsLUB { z : M | (p.1, z) ∈ R } p.2 } := by
  have hR_xz : (Set.univ : Set M).Definable L
      { v : (Fin 2 ⊕ Unit) → M | (v (Sum.inl 0), v (Sum.inr ())) ∈ R } := by
    have h := hR.preimage_comp (![Sum.inl (0 : Fin 2), Sum.inr ()] : Fin 2 → Fin 2 ⊕ Unit)
    convert h using 1
    ext v; simp
  have hUB : (Set.univ : Set M).Definable L
      { v : Fin 2 → M | ∀ z : M, (v 0, z) ∈ R → z ≤ v 1 } := by
    have h := definable_forall (definable_imp hR_xz (definable_le L (Sum.inr ()) (Sum.inl 1)))
    convert h using 1
    ext v
    simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun h u ↦ h (u ()), fun h z ↦ h (fun _ ↦ z)⟩
  have hR_xwz : (Set.univ : Set M).Definable L
      { v : ((Fin 2 ⊕ Unit) ⊕ Unit) → M | (v (Sum.inl (Sum.inl 0)), v (Sum.inr ())) ∈ R } := by
    have h := hR.preimage_comp
      (![Sum.inl (Sum.inl (0 : Fin 2)), Sum.inr ()] : Fin 2 → (Fin 2 ⊕ Unit) ⊕ Unit)
    convert h using 1
    ext v; simp
  have hUBw : (Set.univ : Set M).Definable L
      { v : (Fin 2 ⊕ Unit) → M | ∀ z : M, (v (Sum.inl 0), z) ∈ R → z ≤ v (Sum.inr ()) } := by
    have h := definable_forall (definable_imp hR_xwz
      (definable_le L (Sum.inr ()) (Sum.inl (Sum.inr ()))))
    convert h using 1
    ext v
    simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun h u ↦ h (u ()), fun h z ↦ h (fun _ ↦ z)⟩
  have hLUB2 : (Set.univ : Set M).Definable L
      { v : Fin 2 → M | ∀ w : M, (∀ z : M, (v 0, z) ∈ R → z ≤ w) → v 1 ≤ w } := by
    have h := definable_forall (definable_imp hUBw (definable_le L (Sum.inl 1) (Sum.inr ())))
    convert h using 1
    ext v
    simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun h u ↦ h (u ()), fun h w ↦ h (fun _ ↦ w)⟩
  refine definable₂_of_definable (hUB.inter hLUB2) fun v ↦ ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, IsLUB, IsLeast, lowerBounds, upperBounds]

end DefinabilityHelpers

/-! ### The Monotonicity Theorem (van den Dries, Ch. 3, Theorem 1.2) -/

section Monotonicity

variable {L : Language.{u, v}} [L.IsOrdered]
variable {M : Type w} [L.Structure M] [LinearOrder M] [L.OrderedStructure M]
  [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]

/-- **Lemma 1 (Constant or Injective on a subinterval).** If `f : M → M` is definable on `Ioo a b`
(`a < b`) in an o-minimal structure, then there is a nonempty open subinterval `Ioo c d ⊆ Ioo a b`
on which `f` is either constant or injective. -/
theorem exists_subinterval_const_or_inj (hOM : IsOMinimalStructure L M)
    {a b : M} (hab : a < b) {f : M → M} (hf : DefinableOn L (Ioo a b) f) :
    ∃ c d : M, c < d ∧ Ioo c d ⊆ Ioo a b ∧
      ((∀ x ∈ Ioo c d, ∀ y ∈ Ioo c d, f x = f y) ∨ InjOn f (Ioo c d)) := by
  by_cases hConst : ∃ y : M, { x : M | x ∈ Ioo a b ∧ f x = y }.Infinite
  · obtain ⟨y, hInf⟩ := hConst
    have hPres : Presented { x : M | x ∈ Ioo a b ∧ f x = y } := hOM _ (hf.definable₁_fiber y)
    obtain ⟨c, d, hcd, hSub⟩ := (presented_infinite_iff_exists_Ioo hPres).1 hInf
    refine ⟨c, d, hcd, fun x hx ↦ (hSub hx).1, Or.inl fun x hx z hz ↦ ?_⟩
    exact (hSub hx).2.trans (hSub hz).2.symm
  · push Not at hConst
    let B : Set M := { x : M | x ∈ Ioo a b ∧ ∀ x' ∈ Ioo a b, x < x' → f x' ≠ f x }
    have hB_def : (Set.univ : Set M).Definable₁ L B := by
      have hDom := hf.definable_dom_coord (α := Fin 1) 0
      have hNotMax : (Set.univ : Set M).Definable L
          { v : Fin 1 → M | ∃ u : Unit → M, v 0 ∈ Ioo a b ∧ u () ∈ Ioo a b ∧
            v 0 < u () ∧ f (v 0) = f (u ()) } := by
        have hEq := hf.definable_apply_eq_apply (α := Fin 1 ⊕ Unit) (Sum.inl 0) (Sum.inr ())
        have hLt := definable_lt L (M := M) (α := Fin 1 ⊕ Unit) (Sum.inl 0) (Sum.inr ())
        have h := definable_exists (hEq.inter hLt)
        convert h using 1
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
        exact ⟨fun ⟨u, h1, h2, h3, h4⟩ ↦ ⟨u, ⟨h1, h2, h4⟩, h3⟩,
          fun ⟨u, ⟨h1, h2, h4⟩, h3⟩ ↦ ⟨u, h1, h2, h3, h4⟩⟩
      refine definable₁_of_definable (hDom.inter hNotMax.compl) fun v ↦ ?_
      simp only [B, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists]
      constructor
      · rintro ⟨hv, hmax⟩
        refine ⟨hv, fun u ⟨_, hu, hlt, heq⟩ ↦ hmax (u ()) hu hlt heq.symm⟩
      · rintro ⟨hv, hno⟩
        exact ⟨hv, fun x' hx' hlt heq ↦ hno (fun _ ↦ x') ⟨hv, hx', hlt, heq.symm⟩⟩
    have hB_inf : B.Infinite := by
      intro hB_fin
      have hImg_sub : f '' Ioo a b ⊆ f '' B := by
        rintro _ ⟨x, hx, rfl⟩
        have hFib_fin : { t : M | t ∈ Ioo a b ∧ f t = f x }.Finite := hConst (f x)
        have hFib_ne : hFib_fin.toFinset.Nonempty := ⟨x, hFib_fin.mem_toFinset.2 ⟨hx, rfl⟩⟩
        let m := hFib_fin.toFinset.max' hFib_ne
        have hm_mem : m ∈ Ioo a b ∧ f m = f x := hFib_fin.mem_toFinset.1 (Finset.max'_mem _ _)
        refine ⟨m, ⟨hm_mem.1, fun x' hx' hlt heq ↦ ?_⟩, hm_mem.2⟩
        have hx'_in : x' ∈ hFib_fin.toFinset := hFib_fin.mem_toFinset.2 ⟨hx', heq.trans hm_mem.2⟩
        exact not_le_of_gt hlt (Finset.le_max' _ x' hx'_in)
      have hImg_fin : (f '' Ioo a b).Finite := (hB_fin.image f).subset hImg_sub
      have hUnion : Ioo a b ⊆ ⋃ y ∈ f '' Ioo a b, { x : M | x ∈ Ioo a b ∧ f x = y } :=
        fun x hx ↦ Set.mem_biUnion ⟨x, hx, rfl⟩ ⟨hx, rfl⟩
      have hI_fin : (Ioo a b).Finite :=
        (hImg_fin.biUnion fun y _ ↦ hConst y).subset hUnion
      exact ioo_infinite hab hI_fin
    obtain ⟨c, d, hcd, hSub⟩ := (presented_infinite_iff_exists_Ioo (hOM _ hB_def)).1 hB_inf
    refine ⟨c, d, hcd, fun x hx ↦ (hSub hx).1, Or.inr fun x hx y hy hxy ↦ ?_⟩
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact ((hSub hx).2 y (hSub hy).1 hlt hxy.symm).elim
    · rfl
    · exact ((hSub hy).2 x (hSub hx).1 hgt hxy).elim

omit [NoMaxOrder M] [Nonempty M] in
/-- Locally strictly increasing everywhere on `Ioo c d` implies globally strictly increasing on
`Ioo c d`. -/
theorem strictMonoOn_of_locally_inc (hOM : IsOMinimalStructure L M)
    {c d : M} {f : M → M} (hf : DefinableOn L (Ioo c d) f)
    (hLoc : ∀ x ∈ Ioo c d, ∃ u v : M, u < x ∧ x < v ∧
      (∀ t ∈ Ioo u x, t ∈ Ioo c d → f t < f x) ∧
      (∀ t ∈ Ioo x v, t ∈ Ioo c d → f x < f t)) :
    StrictMonoOn f (Ioo c d) := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  let B : Set M := { t : M | t ∈ Ioo x d ∧ f t ≤ f x }
  have hB_def : (Set.univ : Set M).Definable₁ L B := by
    have h1 := definable_mem_Ioo L (α := Fin 1) 0 x d
    have h2 := hf.definable₁_le_val (f x)
    refine definable₁_of_definable (h1.inter h2) fun v ↦ ?_
    simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_Ioo]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, ⟨hx.1.trans h1, h2⟩, h3⟩,
      fun ⟨⟨h1, h2⟩, _, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
  have hB_ne : B.Nonempty := ⟨y, ⟨hxy, hy.2⟩, hle⟩
  have hB_bdd : BddBelow B := ⟨x, fun t ht ↦ le_of_lt ht.1.1⟩
  obtain ⟨s, hs⟩ := presented_exists_isGLB_of_bddBelow (hOM _ hB_def) hB_ne hB_bdd
  obtain ⟨_, vx, _, hxvx, _, hR⟩ := hLoc x hx
  have hxs : x < s := by
    have hlb : min vx d ∈ lowerBounds B := by
      intro t ht
      by_contra hlt
      push Not at hlt
      have ht_in : t ∈ Ioo x vx := ⟨ht.1.1, lt_of_lt_of_le hlt (min_le_left _ _)⟩
      exact not_lt_of_ge ht.2 (hR t ht_in ⟨hx.1.trans ht.1.1, ht.1.2⟩)
    exact lt_of_lt_of_le (lt_min hxvx hx.2) (hs.2 hlb)
  have hsd : s < d := lt_of_le_of_lt (hs.1 ⟨⟨hxy, hy.2⟩, hle⟩) hy.2
  have hsI : s ∈ Ioo c d := ⟨hx.1.trans hxs, hsd⟩
  obtain ⟨us, vs, hus, hsvs, hLs, hRs⟩ := hLoc s hsI
  obtain ⟨t, ht1, hts⟩ := exists_between (max_lt hxs hus)
  have hxt : x < t := lt_of_le_of_lt (le_max_left _ _) ht1
  have hust : us < t := lt_of_le_of_lt (le_max_right _ _) ht1
  have ht_notB : t ∉ B := fun htB ↦ not_le_of_gt hts (hs.1 htB)
  have hfxt : f x < f t := by
    by_contra h
    push Not at h
    exact ht_notB ⟨⟨hxt, hts.trans hsd⟩, h⟩
  have hfts : f t < f s := hLs t ⟨hust, hts⟩ ⟨hx.1.trans hxt, hts.trans hsd⟩
  have hfxs : f x < f s := hfxt.trans hfts
  have hlb2 : min vs d ∈ lowerBounds B := by
    intro z hz
    by_contra hlt
    push Not at hlt
    have hzs : s ≤ z := hs.1 hz
    rcases eq_or_lt_of_le hzs with rfl | hsz
    · exact not_lt_of_ge hz.2 hfxs
    · have hfz : f s < f z :=
        hRs z ⟨hsz, lt_of_lt_of_le hlt (min_le_left _ _)⟩ ⟨hx.1.trans hz.1.1, hz.1.2⟩
      exact not_lt_of_ge hz.2 (hfxs.trans hfz)
  exact not_le_of_gt (lt_min hsvs hsd) (hs.2 hlb2)

omit [NoMaxOrder M] [Nonempty M] in
/-- Locally strictly decreasing everywhere on `Ioo c d` implies globally strictly decreasing on
`Ioo c d`. -/
theorem strictAntiOn_of_locally_dec (hOM : IsOMinimalStructure L M)
    {c d : M} {f : M → M} (hf : DefinableOn L (Ioo c d) f)
    (hLoc : ∀ x ∈ Ioo c d, ∃ u v : M, u < x ∧ x < v ∧
      (∀ t ∈ Ioo u x, t ∈ Ioo c d → f x < f t) ∧
      (∀ t ∈ Ioo x v, t ∈ Ioo c d → f t < f x)) :
    StrictAntiOn f (Ioo c d) := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  let B : Set M := { t : M | t ∈ Ioo x d ∧ f x ≤ f t }
  have hB_def : (Set.univ : Set M).Definable₁ L B := by
    have h1 := definable_mem_Ioo L (α := Fin 1) 0 x d
    have h2 := hf.definable₁_val_le (f x)
    refine definable₁_of_definable (h1.inter h2) fun v ↦ ?_
    simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_Ioo]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, ⟨hx.1.trans h1, h2⟩, h3⟩,
      fun ⟨⟨h1, h2⟩, _, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
  have hB_ne : B.Nonempty := ⟨y, ⟨hxy, hy.2⟩, hle⟩
  have hB_bdd : BddBelow B := ⟨x, fun t ht ↦ le_of_lt ht.1.1⟩
  obtain ⟨s, hs⟩ := presented_exists_isGLB_of_bddBelow (hOM _ hB_def) hB_ne hB_bdd
  obtain ⟨_, vx, _, hxvx, _, hR⟩ := hLoc x hx
  have hxs : x < s := by
    have hlb : min vx d ∈ lowerBounds B := by
      intro t ht
      by_contra hlt
      push Not at hlt
      have ht_in : t ∈ Ioo x vx := ⟨ht.1.1, lt_of_lt_of_le hlt (min_le_left _ _)⟩
      exact not_lt_of_ge ht.2 (hR t ht_in ⟨hx.1.trans ht.1.1, ht.1.2⟩)
    exact lt_of_lt_of_le (lt_min hxvx hx.2) (hs.2 hlb)
  have hsd : s < d := lt_of_le_of_lt (hs.1 ⟨⟨hxy, hy.2⟩, hle⟩) hy.2
  have hsI : s ∈ Ioo c d := ⟨hx.1.trans hxs, hsd⟩
  obtain ⟨us, vs, hus, hsvs, hLs, hRs⟩ := hLoc s hsI
  obtain ⟨t, ht1, hts⟩ := exists_between (max_lt hxs hus)
  have hxt : x < t := lt_of_le_of_lt (le_max_left _ _) ht1
  have hust : us < t := lt_of_le_of_lt (le_max_right _ _) ht1
  have ht_notB : t ∉ B := fun htB ↦ not_le_of_gt hts (hs.1 htB)
  have hftx : f t < f x := by
    by_contra h
    push Not at h
    exact ht_notB ⟨⟨hxt, hts.trans hsd⟩, h⟩
  have hfst : f s < f t := hLs t ⟨hust, hts⟩ ⟨hx.1.trans hxt, hts.trans hsd⟩
  have hfsx : f s < f x := hfst.trans hftx
  have hlb2 : min vs d ∈ lowerBounds B := by
    intro z hz
    by_contra hlt
    push Not at hlt
    have hzs : s ≤ z := hs.1 hz
    rcases eq_or_lt_of_le hzs with rfl | hsz
    · exact not_lt_of_ge hz.2 hfsx
    · have hfz : f z < f s :=
        hRs z ⟨hsz, lt_of_lt_of_le hlt (min_le_left _ _)⟩ ⟨hx.1.trans hz.1.1, hz.1.2⟩
      exact not_lt_of_ge hz.2 (hfz.trans hfsx)
  exact not_le_of_gt (lt_min hsvs hsd) (hs.2 hlb2)

/-- An injective definable function on an open interval `Ioo a b` cannot have every point be a
strict local minimum. -/
private theorem not_forall_strictLocalMin (hOM : IsOMinimalStructure L M)
    {a b : M} (hab : a < b) {f : M → M} (hf : DefinableOn L (Ioo a b) f)
    (hinj : InjOn f (Ioo a b))
    (hMin : ∀ x ∈ Ioo a b, ∃ u v : M, u < x ∧ x < v ∧
      ∀ t ∈ Ioo u v, t ∈ Ioo a b → t ≠ x → f x < f t) : False := by
  classical
  have hNoMono : ∀ c d, c < d → Ioo c d ⊆ Ioo a b →
      ¬ StrictMonoOn f (Ioo c d) ∧ ¬ StrictAntiOn f (Ioo c d) := by
    intro c d hcd hSub
    obtain ⟨x, hcx, hxd⟩ := exists_between hcd
    obtain ⟨u, v, hux, hxv, hloc⟩ := hMin x (hSub ⟨hcx, hxd⟩)
    constructor
    · intro hM
      obtain ⟨t, ht1, htx⟩ := exists_between (max_lt hcx hux)
      have hct : c < t := lt_of_le_of_lt (le_max_left _ _) ht1
      have hut : u < t := lt_of_le_of_lt (le_max_right _ _) ht1
      have h1 : f t < f x := hM ⟨hct, htx.trans hxd⟩ ⟨hcx, hxd⟩ htx
      have h2 : f x < f t := hloc t ⟨hut, htx.trans hxv⟩ (hSub ⟨hct, htx.trans hxd⟩) (ne_of_lt htx)
      exact not_lt_of_gt h1 h2
    · intro hA
      obtain ⟨t, hxt, ht2⟩ := exists_between (lt_min hxd hxv)
      have htd : t < d := lt_of_lt_of_le ht2 (min_le_left _ _)
      have htv : t < v := lt_of_lt_of_le ht2 (min_le_right _ _)
      have h1 : f t < f x := hA ⟨hcx, hxd⟩ ⟨hcx.trans hxt, htd⟩ hxt
      have h2 : f x < f t := hloc t ⟨hux.trans hxt, htv⟩ (hSub ⟨hcx.trans hxt, htd⟩) (ne_of_gt hxt)
      exact not_lt_of_gt h1 h2
  -- Define `RS = { (x, z) | x ∈ (a, b) ∧ z ∈ (x, b) ∧ f z < f x }` and `RT` symmetrically.
  let RS : Set (M × M) := { p | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo p.1 b ∧ f p.2 < f p.1 }
  let RT : Set (M × M) := { p | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo a p.1 ∧ f p.2 < f p.1 }
  have hRS_def : (Set.univ : Set M).Definable₂ L RS := by
    have h1 := hf.definable_apply_lt_apply (α := Fin 2) 1 0
    have h2 := definable_lt L (M := M) (α := Fin 2) 0 1
    refine definable₂_of_definable (h1.inter h2) fun v ↦ ?_
    simp only [RS, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_Ioo]
    exact ⟨fun ⟨h1, ⟨h2, h3⟩, h4⟩ ↦ ⟨⟨⟨h1.1.trans h2, h3⟩, h1, h4⟩, h2⟩,
      fun ⟨⟨h1, h2, h4⟩, h3⟩ ↦ ⟨h2, ⟨h3, h1.2⟩, h4⟩⟩
  have hRT_def : (Set.univ : Set M).Definable₂ L RT := by
    have h1 := hf.definable_apply_lt_apply (α := Fin 2) 1 0
    have h2 := definable_lt L (M := M) (α := Fin 2) 1 0
    refine definable₂_of_definable (h1.inter h2) fun v ↦ ?_
    simp only [RT, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_Ioo]
    exact ⟨fun ⟨h1, ⟨h2, h3⟩, h4⟩ ↦ ⟨⟨⟨h2, h3.trans h1.2⟩, h1, h4⟩, h3⟩,
      fun ⟨⟨h1, h2, h4⟩, h3⟩ ↦ ⟨h2, ⟨h1.1, h3⟩, h4⟩⟩
  let hasS : Set M := { x : M | x ∈ Ioo a b ∧ ∃ z : M, (x, z) ∈ RS }
  let hasT : Set M := { x : M | x ∈ Ioo a b ∧ ∃ z : M, (x, z) ∈ RT }
  have hHasS_def : (Set.univ : Set M).Definable₁ L hasS := by
    have h := definable_exists (hRS_def.preimage_comp (![Sum.inl (0 : Fin 1), Sum.inr ()] : Fin 2 → Fin 1 ⊕ Unit))
    refine definable₁_of_definable h fun v ↦ ?_
    simp only [hasS, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, z, hz⟩ ↦ ⟨fun _ ↦ z, hz⟩, fun ⟨u, hu⟩ ↦ ⟨hu.1, u (), hu⟩⟩
  have hHasT_def : (Set.univ : Set M).Definable₁ L hasT := by
    have h := definable_exists (hRT_def.preimage_comp (![Sum.inl (0 : Fin 1), Sum.inr ()] : Fin 2 → Fin 1 ⊕ Unit))
    refine definable₁_of_definable h fun v ↦ ?_
    simp only [hasT, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, z, hz⟩ ↦ ⟨fun _ ↦ z, hz⟩, fun ⟨u, hu⟩ ↦ ⟨hu.1, u (), hu⟩⟩
  have hNoS_fin : (Ioo a b \ hasS).Finite := by
    by_contra hInf
    obtain ⟨c, d, hcd, hSub⟩ :=
      (presented_infinite_iff_exists_Ioo (hOM _ (definable₁_sdiff (definable₁_mem_Ioo L a b) hHasS_def))).1 hInf
    apply (hNoMono c d hcd (fun x hx ↦ (hSub hx).1)).1
    intro x hx y hy hxy
    have hne : f y ≠ f x := fun heq ↦ ne_of_lt hxy (hinj (hSub hy).1 (hSub hx).1 heq).symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ((hSub hx).2 ⟨(hSub hx).1, y, (hSub hx).1, ⟨hxy, (hSub hy).1.2⟩, hlt⟩).elim
    · exact hgt
  have hNoT_fin : (Ioo a b \ hasT).Finite := by
    by_contra hInf
    obtain ⟨c, d, hcd, hSub⟩ :=
      (presented_infinite_iff_exists_Ioo (hOM _ (definable₁_sdiff (definable₁_mem_Ioo L a b) hHasT_def))).1 hInf
    apply (hNoMono c d hcd (fun x hx ↦ (hSub hx).1)).2
    intro x hx y hy hxy
    have hne : f x ≠ f y := fun heq ↦ ne_of_lt hxy (hinj (hSub hx).1 (hSub hy).1 heq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ((hSub hy).2 ⟨(hSub hy).1, x, (hSub hy).1, ⟨(hSub hx).1.1, hxy⟩, hlt⟩).elim
    · exact hgt
  have hBoth_inf : (hasS ∩ hasT).Infinite := by
    intro hFin
    have hCov : Ioo a b ⊆ (hasS ∩ hasT) ∪ (Ioo a b \ hasS) ∪ (Ioo a b \ hasT) := by
      intro x hx
      by_cases h1 : x ∈ hasS <;> by_cases h2 : x ∈ hasT <;> simp [hx, h1, h2]
    exact ioo_infinite hab (((hFin.union hNoS_fin).union hNoT_fin).subset hCov)
  obtain ⟨a₀, b₀, ha₀b₀, hI₀_sub⟩ :=
    (presented_infinite_iff_exists_Ioo (hOM _ (definable₁_inter hHasS_def hHasT_def))).1 hBoth_inf
  have hI₀_ab : Ioo a₀ b₀ ⊆ Ioo a b := fun x hx ↦ (hI₀_sub hx).1.1
  -- Construct `sFn` and `tFn` on `Ioo a₀ b₀`.
  have hs_ex : ∀ x ∈ Ioo a₀ b₀, ∃ s ∈ Ioo x b, IsGLB { z : M | (x, z) ∈ RS } s := by
    intro x hx
    have hxS := (hI₀_sub hx).1
    have hDef : (Set.univ : Set M).Definable₁ L { z : M | (x, z) ∈ RS } := by
      have h1 := definable_mem_Ioo L (α := Fin 1) 0 x b
      have h2 := hf.definable₁_lt_val (f x)
      refine definable₁_of_definable (h1.inter h2) fun v ↦ ?_
      simp only [RS, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_Ioo]
      exact ⟨fun ⟨_, ⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, ⟨hxS.1.1.trans h1, h2⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, _, h3⟩ ↦ ⟨hxS.1, ⟨h1, h2⟩, h3⟩⟩
    obtain ⟨z₀, hz₀⟩ := hxS.2
    obtain ⟨s, hs⟩ := presented_exists_isGLB_of_bddBelow (hOM _ hDef) ⟨z₀, hz₀⟩
      ⟨x, fun z hz ↦ le_of_lt hz.2.1.1⟩
    obtain ⟨u, v, hux, hxv, hloc⟩ := hMin x hxS.1
    have hxs : x < s := by
      have hlb : min v b ∈ lowerBounds { z : M | (x, z) ∈ RS } := by
        intro z hz
        by_contra hlt
        push Not at hlt
        have hfxz := hloc z ⟨hux.trans hz.2.1.1, lt_of_lt_of_le hlt (min_le_left _ _)⟩
          ⟨hxS.1.1.trans hz.2.1.1, hz.2.1.2⟩ (ne_of_gt hz.2.1.1)
        exact not_lt_of_gt hfxz hz.2.2
      exact lt_of_lt_of_le (lt_min hxv hxS.1.2) (hs.2 hlb)
    exact ⟨s, ⟨hxs, lt_of_le_of_lt (hs.1 hz₀) hz₀.2.1.2⟩, hs⟩
  have ht_ex : ∀ x ∈ Ioo a₀ b₀, ∃ t ∈ Ioo a x, IsLUB { z : M | (x, z) ∈ RT } t := by
    intro x hx
    have hxT := (hI₀_sub hx).2
    have hDef : (Set.univ : Set M).Definable₁ L { z : M | (x, z) ∈ RT } := by
      have h1 := definable_mem_Ioo L (α := Fin 1) 0 a x
      have h2 := hf.definable₁_lt_val (f x)
      refine definable₁_of_definable (h1.inter h2) fun v ↦ ?_
      simp only [RT, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_Ioo]
      exact ⟨fun ⟨_, ⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, ⟨h1, h2.trans hxT.1.2⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, _, h3⟩ ↦ ⟨hxT.1, ⟨h1, h2⟩, h3⟩⟩
    obtain ⟨z₀, hz₀⟩ := hxT.2
    obtain ⟨t, ht⟩ := presented_exists_isLUB_of_bddAbove (hOM _ hDef) ⟨z₀, hz₀⟩
      ⟨x, fun z hz ↦ le_of_lt hz.2.1.2⟩
    obtain ⟨u, v, hux, hxv, hloc⟩ := hMin x hxT.1
    have htx : t < x := by
      have hub : max u a ∈ upperBounds { z : M | (x, z) ∈ RT } := by
        intro z hz
        by_contra hlt
        push Not at hlt
        have hfxz := hloc z ⟨lt_of_le_of_lt (le_max_left _ _) hlt, hz.2.1.2.trans hxv⟩
          ⟨hz.2.1.1, hz.2.1.2.trans hxT.1.2⟩ (ne_of_lt hz.2.1.2)
        exact not_lt_of_gt hfxz hz.2.2
      exact lt_of_le_of_lt (ht.2 hub) (max_lt hux hxT.1.1)
    exact ⟨t, ⟨lt_of_lt_of_le hz₀.2.1.1 (ht.1 hz₀), htx⟩, ht⟩
  let sFn : M → M := fun x ↦ if hx : x ∈ Ioo a₀ b₀ then (hs_ex x hx).choose else x
  let tFn : M → M := fun x ↦ if hx : x ∈ Ioo a₀ b₀ then (ht_ex x hx).choose else x
  have hsFn_mem : ∀ x ∈ Ioo a₀ b₀, sFn x ∈ Ioo x b := fun x hx ↦ by
    simp only [sFn, hx, ↓reduceDIte]; exact (hs_ex x hx).choose_spec.1
  have hsFn_glb : ∀ x ∈ Ioo a₀ b₀, IsGLB { z : M | (x, z) ∈ RS } (sFn x) := fun x hx ↦ by
    simp only [sFn, hx, ↓reduceDIte]; exact (hs_ex x hx).choose_spec.2
  have htFn_mem : ∀ x ∈ Ioo a₀ b₀, tFn x ∈ Ioo a x := fun x hx ↦ by
    simp only [tFn, hx, ↓reduceDIte]; exact (ht_ex x hx).choose_spec.1
  have htFn_lub : ∀ x ∈ Ioo a₀ b₀, IsLUB { z : M | (x, z) ∈ RT } (tFn x) := fun x hx ↦ by
    simp only [tFn, hx, ↓reduceDIte]; exact (ht_ex x hx).choose_spec.2
  -- Key properties: `f (sFn x) < f x`, `f (tFn x) < f x`, and `f u > f x` on `(tFn x, sFn x) \ {x}`.
  have hfs_lt : ∀ x ∈ Ioo a₀ b₀, f (sFn x) < f x := by
    intro x hx
    have hs_ab : sFn x ∈ Ioo a b := ⟨(hI₀_ab hx).1.trans (hsFn_mem x hx).1, (hsFn_mem x hx).2⟩
    have hne : f (sFn x) ≠ f x := fun h ↦
      ne_of_gt (hsFn_mem x hx).1 (hinj hs_ab (hI₀_ab hx) h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt
    · exfalso
      obtain ⟨u, v, hus, hsv, hloc⟩ := hMin (sFn x) hs_ab
      have hlb : min v b ∈ lowerBounds { z : M | (x, z) ∈ RS } := by
        intro z hz
        by_contra hlt
        push Not at hlt
        have hsz : sFn x ≤ z := (hsFn_glb x hx).1 hz
        rcases eq_or_lt_of_le hsz with rfl | hsz'
        · exact not_lt_of_gt hgt hz.2.2
        · have hfz : f (sFn x) < f z :=
            hloc z ⟨hus.trans hsz', lt_of_lt_of_le hlt (min_le_left _ _)⟩
              ⟨(hI₀_ab hx).1.trans hz.2.1.1, hz.2.1.2⟩ (ne_of_gt hsz')
          exact not_lt_of_gt (hgt.trans hfz) hz.2.2
      exact not_le_of_gt (lt_min hsv (hsFn_mem x hx).2) ((hsFn_glb x hx).2 hlb)
  have hft_lt : ∀ x ∈ Ioo a₀ b₀, f (tFn x) < f x := by
    intro x hx
    have ht_ab : tFn x ∈ Ioo a b := ⟨(htFn_mem x hx).1, (htFn_mem x hx).2.trans (hI₀_ab hx).2⟩
    have hne : f (tFn x) ≠ f x := fun h ↦
      ne_of_lt (htFn_mem x hx).2 (hinj ht_ab (hI₀_ab hx) h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt
    · exfalso
      obtain ⟨u, v, hut, htv, hloc⟩ := hMin (tFn x) ht_ab
      have hub : max u a ∈ upperBounds { z : M | (x, z) ∈ RT } := by
        intro z hz
        by_contra hlt
        push Not at hlt
        have hzt : z ≤ tFn x := (htFn_lub x hx).1 hz
        rcases eq_or_lt_of_le hzt with rfl | hzt'
        · exact not_lt_of_gt hgt hz.2.2
        · have hfz : f (tFn x) < f z :=
            hloc z ⟨lt_of_le_of_lt (le_max_left _ _) hlt, hzt'.trans htv⟩
              ⟨hz.2.1.1, hz.2.1.2.trans (hI₀_ab hx).2⟩ (ne_of_lt hzt')
          exact not_lt_of_gt (hgt.trans hfz) hz.2.2
      exact not_le_of_gt (max_lt hut (htFn_mem x hx).1) ((htFn_lub x hx).2 hub)
  have hMid_gt : ∀ x ∈ Ioo a₀ b₀, ∀ u ∈ Ioo (tFn x) (sFn x), u ≠ x → f x < f u := by
    intro x hx u hu hux
    have hu_ab : u ∈ Ioo a b := ⟨(htFn_mem x hx).1.trans hu.1, hu.2.trans (hsFn_mem x hx).2⟩
    have hne : f u ≠ f x := fun h ↦ hux (hinj hu_ab (hI₀_ab hx) h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exfalso
      rcases lt_or_gt_of_ne hux with hux' | hxu'
      · exact not_le_of_gt hu.1 ((htFn_lub x hx).1 ⟨hI₀_ab hx, ⟨hu_ab.1, hux'⟩, hlt⟩)
      · exact not_le_of_gt hu.2 ((hsFn_glb x hx).1 ⟨hI₀_ab hx, ⟨hxu', hu_ab.2⟩, hlt⟩)
    · exact hgt
  -- Both `sFn` and `tFn` are definable on `Ioo a₀ b₀`.
  have hsFn_def : DefinableOn L (Ioo a₀ b₀) sFn := by
    have h1 := definable_mem_Ioo L (α := Fin 2) 0 a₀ b₀
    have h2 := definable₂_isGLB hRS_def
    refine definableOn_of_definable (h1.inter h2) fun v ↦ ?_
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hv, hEq⟩; exact ⟨hv, hEq ▸ hsFn_glb (v 0) hv⟩
    · rintro ⟨hv, hglb⟩; exact ⟨hv, (hsFn_glb (v 0) hv).unique hglb⟩
  have htFn_def : DefinableOn L (Ioo a₀ b₀) tFn := by
    have h1 := definable_mem_Ioo L (α := Fin 2) 0 a₀ b₀
    have h2 := definable₂_isLUB hRT_def
    refine definableOn_of_definable (h1.inter h2) fun v ↦ ?_
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hv, hEq⟩; exact ⟨hv, hEq ▸ htFn_lub (v 0) hv⟩
    · rintro ⟨hv, hlub⟩; exact ⟨hv, (htFn_lub (v 0) hv).unique hlub⟩
  -- Apply Lemma 1 to `sFn` on `Ioo a₀ b₀`, then to `tFn` on the resulting subinterval.
  obtain ⟨c₁, d₁, hc₁d₁, hI₁, hs_case⟩ := exists_subinterval_const_or_inj hOM ha₀b₀ hsFn_def
  have hs_inj : InjOn sFn (Ioo c₁ d₁) := by
    rcases hs_case with hConst | hInj
    · exfalso
      apply (hNoMono c₁ d₁ hc₁d₁ (hI₁.trans hI₀_ab)).1
      intro x hx y hy hxy
      have hsy : y < sFn x := by
        rw [hConst x hx y hy]
        exact (hsFn_mem y (hI₁ hy)).1
      exact hMid_gt x (hI₁ hx) y ⟨(htFn_mem x (hI₁ hx)).2.trans hxy, hsy⟩ (ne_of_gt hxy)
    · exact hInj
  obtain ⟨c, d, hcd, hI₂, ht_case⟩ :=
    exists_subinterval_const_or_inj hOM hc₁d₁ (htFn_def.restrict_Ioo hI₁)
  have ht_inj : InjOn tFn (Ioo c d) := by
    rcases ht_case with hConst | hInj
    · exfalso
      apply (hNoMono c d hcd ((hI₂.trans hI₁).trans hI₀_ab)).2
      intro x hx y hy hxy
      have htx : tFn y < x := by
        rw [hConst y hy x hx]
        exact (htFn_mem x (hI₁ (hI₂ hx))).2
      exact hMid_gt y (hI₁ (hI₂ hy)) x ⟨htx, hxy.trans (hsFn_mem y (hI₁ (hI₂ hy))).1⟩ (ne_of_lt hxy)
    · exact hInj
  have hs_inj' : InjOn sFn (Ioo c d) := hs_inj.mono hI₂
  have hcd_I₀ : Ioo c d ⊆ Ioo a₀ b₀ := hI₂.trans hI₁
  -- Only finitely many `x ∈ Ioo c d` have `sFn x ≥ d` or `tFn x ≤ c`.
  have hs_big_fin : { x : M | x ∈ Ioo c d ∧ d ≤ sFn x }.Finite := by
    by_contra hInf
    obtain ⟨u, v, huv, hSub⟩ :=
      (presented_infinite_iff_exists_Ioo (hOM _ ((hsFn_def.restrict_Ioo hcd_I₀).definable₁_val_le d))).1 hInf
    apply (hNoMono u v huv (fun x hx ↦ hI₀_ab (hcd_I₀ (hSub hx).1))).1
    intro x hx y hy hxy
    have hsy : y < sFn x := lt_of_lt_of_le (hSub hy).1.2 (hSub hx).2
    exact hMid_gt x (hcd_I₀ (hSub hx).1) y ⟨(htFn_mem x (hcd_I₀ (hSub hx).1)).2.trans hxy, hsy⟩
      (ne_of_gt hxy)
  have ht_small_fin : { x : M | x ∈ Ioo c d ∧ tFn x ≤ c }.Finite := by
    by_contra hInf
    obtain ⟨u, v, huv, hSub⟩ :=
      (presented_infinite_iff_exists_Ioo (hOM _ ((htFn_def.restrict_Ioo hcd_I₀).definable₁_le_val c))).1 hInf
    apply (hNoMono u v huv (fun x hx ↦ hI₀_ab (hcd_I₀ (hSub hx).1))).2
    intro x hx y hy hxy
    have htx : tFn y < x := lt_of_le_of_lt (hSub hy).2 (hSub hx).1.1
    exact hMid_gt y (hcd_I₀ (hSub hy).1) x ⟨htx, hxy.trans (hsFn_mem y (hcd_I₀ (hSub hy).1)).1⟩
      (ne_of_lt hxy)
  -- Pick `x ∈ Ioo c d` with BOTH `tFn x ∈ Ioo c d` and `sFn x ∈ Ioo c d`!
  have hGood_ne : (Ioo c d \ ({ x | x ∈ Ioo c d ∧ d ≤ sFn x } ∪ { x | x ∈ Ioo c d ∧ tFn x ≤ c })).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact ioo_infinite hcd ((hs_big_fin.union ht_small_fin).subset hemp)
  obtain ⟨x, hx_cd, hx_not⟩ := hGood_ne
  simp only [mem_union, Set.mem_ofPred_eq, not_or, not_and, not_le] at hx_not
  have hsx_lt_d : sFn x < d := hx_not.1 hx_cd
  have hc_lt_tx : c < tFn x := hx_not.2 hx_cd
  have hx_I₀ : x ∈ Ioo a₀ b₀ := hcd_I₀ hx_cd
  have hsx_cd : sFn x ∈ Ioo c d := ⟨hx_cd.1.trans (hsFn_mem x hx_I₀).1, hsx_lt_d⟩
  have htx_cd : tFn x ∈ Ioo c d := ⟨hc_lt_tx, (htFn_mem x hx_I₀).2.trans hx_cd.2⟩
  have hts_lt : tFn x < sFn x := (htFn_mem x hx_I₀).2.trans (hsFn_mem x hx_I₀).1
  have hne_ft_fs : f (tFn x) ≠ f (sFn x) := fun h ↦
    ne_of_lt hts_lt (hinj (hI₀_ab (hcd_I₀ htx_cd)) (hI₀_ab (hcd_I₀ hsx_cd)) h)
  rcases lt_or_gt_of_ne hne_ft_fs with hft_fs | hfs_ft
  · -- Case `f (tFn x) < f (sFn x)`: then `tFn (sFn x) = tFn x`, contradicting injectivity of `tFn`.
    have hEq : tFn (sFn x) = tFn x := by
      apply le_antisymm
      · apply (htFn_lub (sFn x) (hcd_I₀ hsx_cd)).2
        intro z hz
        by_contra hgt
        push Not at hgt
        have hz_in : z ∈ Ioo (tFn x) (sFn x) := ⟨hgt, hz.2.1.2⟩
        have hfz_ge : f x ≤ f z := by
          by_cases hzx : z = x
          · rw [hzx]
          · exact le_of_lt (hMid_gt x hx_I₀ z hz_in hzx)
        exact not_lt_of_ge (le_of_lt (hfs_lt x hx_I₀) |>.trans hfz_ge) hz.2.2
      · exact (htFn_lub (sFn x) (hcd_I₀ hsx_cd)).1
          ⟨hI₀_ab (hcd_I₀ hsx_cd), ⟨(htFn_mem x hx_I₀).1, hts_lt⟩, hft_fs⟩
    exact ne_of_gt (hsFn_mem x hx_I₀).1 (ht_inj hsx_cd hx_cd hEq)
  · -- Case `f (sFn x) < f (tFn x)`: then `sFn (tFn x) = sFn x`, contradicting injectivity of `sFn`.
    have hEq : sFn (tFn x) = sFn x := by
      apply le_antisymm
      · exact (hsFn_glb (tFn x) (hcd_I₀ htx_cd)).1
          ⟨hI₀_ab (hcd_I₀ htx_cd), ⟨hts_lt, (hsFn_mem x hx_I₀).2⟩, hfs_ft⟩
      · apply (hsFn_glb (tFn x) (hcd_I₀ htx_cd)).2
        intro z hz
        by_contra hlt
        push Not at hlt
        have hz_in : z ∈ Ioo (tFn x) (sFn x) := ⟨hz.2.1.1, hlt⟩
        have hfz_ge : f x ≤ f z := by
          by_cases hzx : z = x
          · rw [hzx]
          · exact le_of_lt (hMid_gt x hx_I₀ z hz_in hzx)
        exact not_lt_of_ge (le_of_lt (hft_lt x hx_I₀) |>.trans hfz_ge) hz.2.2
    exact ne_of_lt (htFn_mem x hx_I₀).2 (hs_inj' htx_cd hx_cd hEq)

/-- Dual of `not_forall_strictLocalMin`: an injective definable function on `Ioo a b` cannot have
every point be a strict local maximum. -/
private theorem not_forall_strictLocalMax (hOM : IsOMinimalStructure L M)
    {a b : M} (hab : a < b) {f : M → M} (hf : DefinableOn L (Ioo a b) f)
    (hinj : InjOn f (Ioo a b))
    (hMax : ∀ x ∈ Ioo a b, ∃ u v : M, u < x ∧ x < v ∧
      ∀ t ∈ Ioo u v, t ∈ Ioo a b → t ≠ x → f t < f x) : False := by
  classical
  have hNoMono : ∀ c d, c < d → Ioo c d ⊆ Ioo a b →
      ¬ StrictMonoOn f (Ioo c d) ∧ ¬ StrictAntiOn f (Ioo c d) := by
    intro c d hcd hSub
    obtain ⟨x, hcx, hxd⟩ := exists_between hcd
    obtain ⟨u, v, hux, hxv, hloc⟩ := hMax x (hSub ⟨hcx, hxd⟩)
    constructor
    · intro hM
      obtain ⟨t, hxt, ht2⟩ := exists_between (lt_min hxd hxv)
      have htd : t < d := lt_of_lt_of_le ht2 (min_le_left _ _)
      have htv : t < v := lt_of_lt_of_le ht2 (min_le_right _ _)
      have h1 : f x < f t := hM ⟨hcx, hxd⟩ ⟨hcx.trans hxt, htd⟩ hxt
      have h2 : f t < f x := hloc t ⟨hux.trans hxt, htv⟩ (hSub ⟨hcx.trans hxt, htd⟩) (ne_of_gt hxt)
      exact not_lt_of_gt h1 h2
    · intro hA
      obtain ⟨t, ht1, htx⟩ := exists_between (max_lt hcx hux)
      have hct : c < t := lt_of_le_of_lt (le_max_left _ _) ht1
      have hut : u < t := lt_of_le_of_lt (le_max_right _ _) ht1
      have h1 : f x < f t := hA ⟨hct, htx.trans hxd⟩ ⟨hcx, hxd⟩ htx
      have h2 : f t < f x := hloc t ⟨hut, htx.trans hxv⟩ (hSub ⟨hct, htx.trans hxd⟩) (ne_of_lt htx)
      exact not_lt_of_gt h1 h2
  let RS : Set (M × M) := { p | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo p.1 b ∧ f p.1 < f p.2 }
  let RT : Set (M × M) := { p | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo a p.1 ∧ f p.1 < f p.2 }
  have hRS_def : (Set.univ : Set M).Definable₂ L RS := by
    have h1 := hf.definable_apply_lt_apply (α := Fin 2) 0 1
    have h2 := definable_lt L (M := M) (α := Fin 2) 0 1
    refine definable₂_of_definable (h1.inter h2) fun v ↦ ?_
    simp only [RS, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_Ioo]
    exact ⟨fun ⟨h1, ⟨h2, h3⟩, h4⟩ ↦ ⟨⟨h1, ⟨h1.1.trans h2, h3⟩, h4⟩, h2⟩,
      fun ⟨⟨h1, h2, h4⟩, h3⟩ ↦ ⟨h1, ⟨h3, h2.2⟩, h4⟩⟩
  have hRT_def : (Set.univ : Set M).Definable₂ L RT := by
    have h1 := hf.definable_apply_lt_apply (α := Fin 2) 0 1
    have h2 := definable_lt L (M := M) (α := Fin 2) 1 0
    refine definable₂_of_definable (h1.inter h2) fun v ↦ ?_
    simp only [RT, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_Ioo]
    exact ⟨fun ⟨h1, ⟨h2, h3⟩, h4⟩ ↦ ⟨⟨h1, ⟨h2, h3.trans h1.2⟩, h4⟩, h3⟩,
      fun ⟨⟨h1, h2, h4⟩, h3⟩ ↦ ⟨h1, ⟨h2.1, h3⟩, h4⟩⟩
  let hasS : Set M := { x : M | x ∈ Ioo a b ∧ ∃ z : M, (x, z) ∈ RS }
  let hasT : Set M := { x : M | x ∈ Ioo a b ∧ ∃ z : M, (x, z) ∈ RT }
  have hHasS_def : (Set.univ : Set M).Definable₁ L hasS := by
    have h := definable_exists (hRS_def.preimage_comp (![Sum.inl (0 : Fin 1), Sum.inr ()] : Fin 2 → Fin 1 ⊕ Unit))
    refine definable₁_of_definable h fun v ↦ ?_
    simp only [hasS, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, z, hz⟩ ↦ ⟨fun _ ↦ z, hz⟩, fun ⟨u, hu⟩ ↦ ⟨hu.1, u (), hu⟩⟩
  have hHasT_def : (Set.univ : Set M).Definable₁ L hasT := by
    have h := definable_exists (hRT_def.preimage_comp (![Sum.inl (0 : Fin 1), Sum.inr ()] : Fin 2 → Fin 1 ⊕ Unit))
    refine definable₁_of_definable h fun v ↦ ?_
    simp only [hasT, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, z, hz⟩ ↦ ⟨fun _ ↦ z, hz⟩, fun ⟨u, hu⟩ ↦ ⟨hu.1, u (), hu⟩⟩
  have hNoS_fin : (Ioo a b \ hasS).Finite := by
    by_contra hInf
    obtain ⟨c, d, hcd, hSub⟩ :=
      (presented_infinite_iff_exists_Ioo (hOM _ (definable₁_sdiff (definable₁_mem_Ioo L a b) hHasS_def))).1 hInf
    apply (hNoMono c d hcd (fun x hx ↦ (hSub hx).1)).2
    intro x hx y hy hxy
    have hne : f x ≠ f y := fun heq ↦ ne_of_lt hxy (hinj (hSub hx).1 (hSub hy).1 heq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ((hSub hx).2 ⟨(hSub hx).1, y, (hSub hx).1, ⟨hxy, (hSub hy).1.2⟩, hlt⟩).elim
    · exact hgt
  have hNoT_fin : (Ioo a b \ hasT).Finite := by
    by_contra hInf
    obtain ⟨c, d, hcd, hSub⟩ :=
      (presented_infinite_iff_exists_Ioo (hOM _ (definable₁_sdiff (definable₁_mem_Ioo L a b) hHasT_def))).1 hInf
    apply (hNoMono c d hcd (fun x hx ↦ (hSub hx).1)).1
    intro x hx y hy hxy
    have hne : f y ≠ f x := fun heq ↦ ne_of_lt hxy (hinj (hSub hy).1 (hSub hx).1 heq).symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ((hSub hy).2 ⟨(hSub hy).1, x, (hSub hy).1, ⟨(hSub hx).1.1, hxy⟩, hlt⟩).elim
    · exact hgt
  have hBoth_inf : (hasS ∩ hasT).Infinite := by
    intro hFin
    have hCov : Ioo a b ⊆ (hasS ∩ hasT) ∪ (Ioo a b \ hasS) ∪ (Ioo a b \ hasT) := by
      intro x hx
      by_cases h1 : x ∈ hasS <;> by_cases h2 : x ∈ hasT <;> simp [hx, h1, h2]
    exact ioo_infinite hab (((hFin.union hNoS_fin).union hNoT_fin).subset hCov)
  obtain ⟨a₀, b₀, ha₀b₀, hI₀_sub⟩ :=
    (presented_infinite_iff_exists_Ioo (hOM _ (definable₁_inter hHasS_def hHasT_def))).1 hBoth_inf
  have hI₀_ab : Ioo a₀ b₀ ⊆ Ioo a b := fun x hx ↦ (hI₀_sub hx).1.1
  have hs_ex : ∀ x ∈ Ioo a₀ b₀, ∃ s ∈ Ioo x b, IsGLB { z : M | (x, z) ∈ RS } s := by
    intro x hx
    have hxS := (hI₀_sub hx).1
    have hDef : (Set.univ : Set M).Definable₁ L { z : M | (x, z) ∈ RS } := by
      have h1 := definable_mem_Ioo L (α := Fin 1) 0 x b
      have h2 := hf.definable₁_val_lt (f x)
      refine definable₁_of_definable (h1.inter h2) fun v ↦ ?_
      simp only [RS, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_Ioo]
      exact ⟨fun ⟨_, ⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, ⟨hxS.1.1.trans h1, h2⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, _, h3⟩ ↦ ⟨hxS.1, ⟨h1, h2⟩, h3⟩⟩
    obtain ⟨z₀, hz₀⟩ := hxS.2
    obtain ⟨s, hs⟩ := presented_exists_isGLB_of_bddBelow (hOM _ hDef) ⟨z₀, hz₀⟩
      ⟨x, fun z hz ↦ le_of_lt hz.2.1.1⟩
    obtain ⟨u, v, hux, hxv, hloc⟩ := hMax x hxS.1
    have hxs : x < s := by
      have hlb : min v b ∈ lowerBounds { z : M | (x, z) ∈ RS } := by
        intro z hz
        by_contra hlt
        push Not at hlt
        have hfzx := hloc z ⟨hux.trans hz.2.1.1, lt_of_lt_of_le hlt (min_le_left _ _)⟩
          ⟨hxS.1.1.trans hz.2.1.1, hz.2.1.2⟩ (ne_of_gt hz.2.1.1)
        exact not_lt_of_gt hfzx hz.2.2
      exact lt_of_lt_of_le (lt_min hxv hxS.1.2) (hs.2 hlb)
    exact ⟨s, ⟨hxs, lt_of_le_of_lt (hs.1 hz₀) hz₀.2.1.2⟩, hs⟩
  have ht_ex : ∀ x ∈ Ioo a₀ b₀, ∃ t ∈ Ioo a x, IsLUB { z : M | (x, z) ∈ RT } t := by
    intro x hx
    have hxT := (hI₀_sub hx).2
    have hDef : (Set.univ : Set M).Definable₁ L { z : M | (x, z) ∈ RT } := by
      have h1 := definable_mem_Ioo L (α := Fin 1) 0 a x
      have h2 := hf.definable₁_val_lt (f x)
      refine definable₁_of_definable (h1.inter h2) fun v ↦ ?_
      simp only [RT, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_Ioo]
      exact ⟨fun ⟨_, ⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, ⟨h1, h2.trans hxT.1.2⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, _, h3⟩ ↦ ⟨hxT.1, ⟨h1, h2⟩, h3⟩⟩
    obtain ⟨z₀, hz₀⟩ := hxT.2
    obtain ⟨t, ht⟩ := presented_exists_isLUB_of_bddAbove (hOM _ hDef) ⟨z₀, hz₀⟩
      ⟨x, fun z hz ↦ le_of_lt hz.2.1.2⟩
    obtain ⟨u, v, hux, hxv, hloc⟩ := hMax x hxT.1
    have htx : t < x := by
      have hub : max u a ∈ upperBounds { z : M | (x, z) ∈ RT } := by
        intro z hz
        by_contra hlt
        push Not at hlt
        have hfzx := hloc z ⟨lt_of_le_of_lt (le_max_left _ _) hlt, hz.2.1.2.trans hxv⟩
          ⟨hz.2.1.1, hz.2.1.2.trans hxT.1.2⟩ (ne_of_lt hz.2.1.2)
        exact not_lt_of_gt hfzx hz.2.2
      exact lt_of_le_of_lt (ht.2 hub) (max_lt hux hxT.1.1)
    exact ⟨t, ⟨lt_of_lt_of_le hz₀.2.1.1 (ht.1 hz₀), htx⟩, ht⟩
  let sFn : M → M := fun x ↦ if hx : x ∈ Ioo a₀ b₀ then (hs_ex x hx).choose else x
  let tFn : M → M := fun x ↦ if hx : x ∈ Ioo a₀ b₀ then (ht_ex x hx).choose else x
  have hsFn_mem : ∀ x ∈ Ioo a₀ b₀, sFn x ∈ Ioo x b := fun x hx ↦ by
    simp only [sFn, hx, ↓reduceDIte]; exact (hs_ex x hx).choose_spec.1
  have hsFn_glb : ∀ x ∈ Ioo a₀ b₀, IsGLB { z : M | (x, z) ∈ RS } (sFn x) := fun x hx ↦ by
    simp only [sFn, hx, ↓reduceDIte]; exact (hs_ex x hx).choose_spec.2
  have htFn_mem : ∀ x ∈ Ioo a₀ b₀, tFn x ∈ Ioo a x := fun x hx ↦ by
    simp only [tFn, hx, ↓reduceDIte]; exact (ht_ex x hx).choose_spec.1
  have htFn_lub : ∀ x ∈ Ioo a₀ b₀, IsLUB { z : M | (x, z) ∈ RT } (tFn x) := fun x hx ↦ by
    simp only [tFn, hx, ↓reduceDIte]; exact (ht_ex x hx).choose_spec.2
  have hfs_gt : ∀ x ∈ Ioo a₀ b₀, f x < f (sFn x) := by
    intro x hx
    have hs_ab : sFn x ∈ Ioo a b := ⟨(hI₀_ab hx).1.trans (hsFn_mem x hx).1, (hsFn_mem x hx).2⟩
    have hne : f x ≠ f (sFn x) := fun h ↦
      ne_of_lt (hsFn_mem x hx).1 (hinj (hI₀_ab hx) hs_ab h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt
    · exfalso
      obtain ⟨u, v, hus, hsv, hloc⟩ := hMax (sFn x) hs_ab
      have hlb : min v b ∈ lowerBounds { z : M | (x, z) ∈ RS } := by
        intro z hz
        by_contra hlt
        push Not at hlt
        have hsz : sFn x ≤ z := (hsFn_glb x hx).1 hz
        rcases eq_or_lt_of_le hsz with rfl | hsz'
        · exact not_lt_of_gt hgt hz.2.2
        · have hfz : f z < f (sFn x) :=
            hloc z ⟨hus.trans hsz', lt_of_lt_of_le hlt (min_le_left _ _)⟩
              ⟨(hI₀_ab hx).1.trans hz.2.1.1, hz.2.1.2⟩ (ne_of_gt hsz')
          exact not_lt_of_gt (hfz.trans hgt) hz.2.2
      exact not_le_of_gt (lt_min hsv (hsFn_mem x hx).2) ((hsFn_glb x hx).2 hlb)
  have hft_gt : ∀ x ∈ Ioo a₀ b₀, f x < f (tFn x) := by
    intro x hx
    have ht_ab : tFn x ∈ Ioo a b := ⟨(htFn_mem x hx).1, (htFn_mem x hx).2.trans (hI₀_ab hx).2⟩
    have hne : f x ≠ f (tFn x) := fun h ↦
      ne_of_gt (htFn_mem x hx).2 (hinj (hI₀_ab hx) ht_ab h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt
    · exfalso
      obtain ⟨u, v, hut, htv, hloc⟩ := hMax (tFn x) ht_ab
      have hub : max u a ∈ upperBounds { z : M | (x, z) ∈ RT } := by
        intro z hz
        by_contra hlt
        push Not at hlt
        have hzt : z ≤ tFn x := (htFn_lub x hx).1 hz
        rcases eq_or_lt_of_le hzt with rfl | hzt'
        · exact not_lt_of_gt hgt hz.2.2
        · have hfz : f z < f (tFn x) :=
            hloc z ⟨lt_of_le_of_lt (le_max_left _ _) hlt, hzt'.trans htv⟩
              ⟨hz.2.1.1, hz.2.1.2.trans (hI₀_ab hx).2⟩ (ne_of_lt hzt')
          exact not_lt_of_gt (hfz.trans hgt) hz.2.2
      exact not_le_of_gt (max_lt hut (htFn_mem x hx).1) ((htFn_lub x hx).2 hub)
  have hMid_lt : ∀ x ∈ Ioo a₀ b₀, ∀ u ∈ Ioo (tFn x) (sFn x), u ≠ x → f u < f x := by
    intro x hx u hu hux
    have hu_ab : u ∈ Ioo a b := ⟨(htFn_mem x hx).1.trans hu.1, hu.2.trans (hsFn_mem x hx).2⟩
    have hne : f u ≠ f x := fun h ↦ hux (hinj hu_ab (hI₀_ab hx) h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt
    · exfalso
      rcases lt_or_gt_of_ne hux with hux' | hxu'
      · exact not_le_of_gt hu.1 ((htFn_lub x hx).1 ⟨hI₀_ab hx, ⟨hu_ab.1, hux'⟩, hgt⟩)
      · exact not_le_of_gt hu.2 ((hsFn_glb x hx).1 ⟨hI₀_ab hx, ⟨hxu', hu_ab.2⟩, hgt⟩)
  have hsFn_def : DefinableOn L (Ioo a₀ b₀) sFn := by
    have h1 := definable_mem_Ioo L (α := Fin 2) 0 a₀ b₀
    have h2 := definable₂_isGLB hRS_def
    refine definableOn_of_definable (h1.inter h2) fun v ↦ ?_
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hv, hEq⟩; exact ⟨hv, hEq ▸ hsFn_glb (v 0) hv⟩
    · rintro ⟨hv, hglb⟩; exact ⟨hv, (hsFn_glb (v 0) hv).unique hglb⟩
  have htFn_def : DefinableOn L (Ioo a₀ b₀) tFn := by
    have h1 := definable_mem_Ioo L (α := Fin 2) 0 a₀ b₀
    have h2 := definable₂_isLUB hRT_def
    refine definableOn_of_definable (h1.inter h2) fun v ↦ ?_
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hv, hEq⟩; exact ⟨hv, hEq ▸ htFn_lub (v 0) hv⟩
    · rintro ⟨hv, hlub⟩; exact ⟨hv, (htFn_lub (v 0) hv).unique hlub⟩
  obtain ⟨c₁, d₁, hc₁d₁, hI₁, hs_case⟩ := exists_subinterval_const_or_inj hOM ha₀b₀ hsFn_def
  have hs_inj : InjOn sFn (Ioo c₁ d₁) := by
    rcases hs_case with hConst | hInj
    · exfalso
      apply (hNoMono c₁ d₁ hc₁d₁ (hI₁.trans hI₀_ab)).2
      intro x hx y hy hxy
      have hsy : y < sFn x := by rw [hConst x hx y hy]; exact (hsFn_mem y (hI₁ hy)).1
      exact hMid_lt x (hI₁ hx) y ⟨(htFn_mem x (hI₁ hx)).2.trans hxy, hsy⟩ (ne_of_gt hxy)
    · exact hInj
  obtain ⟨c, d, hcd, hI₂, ht_case⟩ :=
    exists_subinterval_const_or_inj hOM hc₁d₁ (htFn_def.restrict_Ioo hI₁)
  have ht_inj : InjOn tFn (Ioo c d) := by
    rcases ht_case with hConst | hInj
    · exfalso
      apply (hNoMono c d hcd ((hI₂.trans hI₁).trans hI₀_ab)).1
      intro x hx y hy hxy
      have htx : tFn y < x := by rw [hConst y hy x hx]; exact (htFn_mem x (hI₁ (hI₂ hx))).2
      exact hMid_lt y (hI₁ (hI₂ hy)) x ⟨htx, hxy.trans (hsFn_mem y (hI₁ (hI₂ hy))).1⟩ (ne_of_lt hxy)
    · exact hInj
  have hs_inj' : InjOn sFn (Ioo c d) := hs_inj.mono hI₂
  have hcd_I₀ : Ioo c d ⊆ Ioo a₀ b₀ := hI₂.trans hI₁
  have hs_big_fin : { x : M | x ∈ Ioo c d ∧ d ≤ sFn x }.Finite := by
    by_contra hInf
    obtain ⟨u, v, huv, hSub⟩ :=
      (presented_infinite_iff_exists_Ioo (hOM _ ((hsFn_def.restrict_Ioo hcd_I₀).definable₁_val_le d))).1 hInf
    apply (hNoMono u v huv (fun x hx ↦ hI₀_ab (hcd_I₀ (hSub hx).1))).2
    intro x hx y hy hxy
    have hsy : y < sFn x := lt_of_lt_of_le (hSub hy).1.2 (hSub hx).2
    exact hMid_lt x (hcd_I₀ (hSub hx).1) y ⟨(htFn_mem x (hcd_I₀ (hSub hx).1)).2.trans hxy, hsy⟩
      (ne_of_gt hxy)
  have ht_small_fin : { x : M | x ∈ Ioo c d ∧ tFn x ≤ c }.Finite := by
    by_contra hInf
    obtain ⟨u, v, huv, hSub⟩ :=
      (presented_infinite_iff_exists_Ioo (hOM _ ((htFn_def.restrict_Ioo hcd_I₀).definable₁_le_val c))).1 hInf
    apply (hNoMono u v huv (fun x hx ↦ hI₀_ab (hcd_I₀ (hSub hx).1))).1
    intro x hx y hy hxy
    have htx : tFn y < x := lt_of_le_of_lt (hSub hy).2 (hSub hx).1.1
    exact hMid_lt y (hcd_I₀ (hSub hy).1) x ⟨htx, hxy.trans (hsFn_mem y (hcd_I₀ (hSub hy).1)).1⟩
      (ne_of_lt hxy)
  have hGood_ne : (Ioo c d \ ({ x | x ∈ Ioo c d ∧ d ≤ sFn x } ∪ { x | x ∈ Ioo c d ∧ tFn x ≤ c })).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact ioo_infinite hcd ((hs_big_fin.union ht_small_fin).subset hemp)
  obtain ⟨x, hx_cd, hx_not⟩ := hGood_ne
  simp only [mem_union, Set.mem_ofPred_eq, not_or, not_and, not_le] at hx_not
  have hsx_lt_d : sFn x < d := hx_not.1 hx_cd
  have hc_lt_tx : c < tFn x := hx_not.2 hx_cd
  have hx_I₀ : x ∈ Ioo a₀ b₀ := hcd_I₀ hx_cd
  have hsx_cd : sFn x ∈ Ioo c d := ⟨hx_cd.1.trans (hsFn_mem x hx_I₀).1, hsx_lt_d⟩
  have htx_cd : tFn x ∈ Ioo c d := ⟨hc_lt_tx, (htFn_mem x hx_I₀).2.trans hx_cd.2⟩
  have hts_lt : tFn x < sFn x := (htFn_mem x hx_I₀).2.trans (hsFn_mem x hx_I₀).1
  have hne_ft_fs : f (tFn x) ≠ f (sFn x) := fun h ↦
    ne_of_lt hts_lt (hinj (hI₀_ab (hcd_I₀ htx_cd)) (hI₀_ab (hcd_I₀ hsx_cd)) h)
  rcases lt_or_gt_of_ne hne_ft_fs with hft_fs | hfs_ft
  · -- Case `f (tFn x) < f (sFn x)`: then `sFn (tFn x) = sFn x`.
    have hEq : sFn (tFn x) = sFn x := by
      apply le_antisymm
      · exact (hsFn_glb (tFn x) (hcd_I₀ htx_cd)).1
          ⟨hI₀_ab (hcd_I₀ htx_cd), ⟨hts_lt, (hsFn_mem x hx_I₀).2⟩, hft_fs⟩
      · apply (hsFn_glb (tFn x) (hcd_I₀ htx_cd)).2
        intro z hz
        by_contra hlt
        push Not at hlt
        have hz_in : z ∈ Ioo (tFn x) (sFn x) := ⟨hz.2.1.1, hlt⟩
        have hfz_le : f z ≤ f x := by
          by_cases hzx : z = x
          · rw [hzx]
          · exact le_of_lt (hMid_lt x hx_I₀ z hz_in hzx)
        exact not_lt_of_ge (hfz_le.trans (le_of_lt (hft_gt x hx_I₀))) hz.2.2
    exact ne_of_lt (htFn_mem x hx_I₀).2 (hs_inj' htx_cd hx_cd hEq)
  · -- Case `f (sFn x) < f (tFn x)`: then `tFn (sFn x) = tFn x`.
    have hEq : tFn (sFn x) = tFn x := by
      apply le_antisymm
      · apply (htFn_lub (sFn x) (hcd_I₀ hsx_cd)).2
        intro z hz
        by_contra hgt
        push Not at hgt
        have hz_in : z ∈ Ioo (tFn x) (sFn x) := ⟨hgt, hz.2.1.2⟩
        have hfz_le : f z ≤ f x := by
          by_cases hzx : z = x
          · rw [hzx]
          · exact le_of_lt (hMid_lt x hx_I₀ z hz_in hzx)
        exact not_lt_of_ge (hfz_le.trans (le_of_lt (hfs_gt x hx_I₀))) hz.2.2
      · exact (htFn_lub (sFn x) (hcd_I₀ hsx_cd)).1
          ⟨hI₀_ab (hcd_I₀ hsx_cd), ⟨(htFn_mem x hx_I₀).1, hts_lt⟩, hfs_ft⟩
    exact ne_of_gt (hsFn_mem x hx_I₀).1 (ht_inj hsx_cd hx_cd hEq)

/-- **Lemma 2 (Injective implies strictly monotone on a subinterval).** If `f : M → M` is definable
and injective on `Ioo a b` (`a < b`) in an o-minimal structure, then there is a nonempty open
subinterval `Ioo c d ⊆ Ioo a b` on which `f` is either strictly increasing or strictly decreasing. -/
theorem exists_subinterval_strictMono_or_strictAnti (hOM : IsOMinimalStructure L M)
    {a b : M} (hab : a < b) {f : M → M} (hf : DefinableOn L (Ioo a b) f)
    (hinj : InjOn f (Ioo a b)) :
    ∃ c d : M, c < d ∧ Ioo c d ⊆ Ioo a b ∧
      (StrictMonoOn f (Ioo c d) ∨ StrictAntiOn f (Ioo c d)) := by
  -- Define the four local monotonicity types on `Ioo a b`.
  let RPos : Set M := { x | x ∈ Ioo a b ∧ ∃ v > x, ∀ t ∈ Ioo x v, t ∈ Ioo a b → f x < f t }
  let RNeg : Set M := { x | x ∈ Ioo a b ∧ ∃ v > x, ∀ t ∈ Ioo x v, t ∈ Ioo a b → f t < f x }
  let LPos : Set M := { x | x ∈ Ioo a b ∧ ∃ u < x, ∀ t ∈ Ioo u x, t ∈ Ioo a b → f t < f x }
  let LNeg : Set M := { x | x ∈ Ioo a b ∧ ∃ u < x, ∀ t ∈ Ioo u x, t ∈ Ioo a b → f x < f t }
  have hDefHelper : ∀ (sL sR : Bool),
      let P : M → M → Prop := fun x t ↦ if sR then f x < f t else f t < f x
      let Q : M → M → Prop := fun x t ↦ if sL then t < x else x < t
      (Set.univ : Set M).Definable₁ L
        { x : M | x ∈ Ioo a b ∧ ∃ w : M, Q x w ∧
          ∀ t : M, (if sL then w < t ∧ t < x else x < t ∧ t < w) → t ∈ Ioo a b → P x t } := by
    intro sL sR
    -- Build directly by finite quantification over `w` (`Unit`) and `t` (`Unit`).
    have hDom := hf.definable_dom_coord (α := Fin 1) 0
    have hQ : (Set.univ : Set M).Definable L
        { v : (Fin 1 ⊕ Unit) → M | if sL then v (Sum.inr ()) < v (Sum.inl 0)
          else v (Sum.inl 0) < v (Sum.inr ()) } := by
      cases sL <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact definable_lt L (Sum.inl 0) (Sum.inr ())
      · exact definable_lt L (Sum.inr ()) (Sum.inl 0)
    have hInt : (Set.univ : Set M).Definable L
        { v : ((Fin 1 ⊕ Unit) ⊕ Unit) → M |
          (if sL then v (Sum.inl (Sum.inr ())) < v (Sum.inr ()) ∧ v (Sum.inr ()) < v (Sum.inl (Sum.inl 0))
           else v (Sum.inl (Sum.inl 0)) < v (Sum.inr ()) ∧ v (Sum.inr ()) < v (Sum.inl (Sum.inr ()))) ∧
          v (Sum.inr ()) ∈ Ioo a b } := by
      cases sL <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ((definable_lt L (Sum.inl (Sum.inl 0)) (Sum.inr ())).inter
          (definable_lt L (Sum.inr ()) (Sum.inl (Sum.inr ())))).inter
          (definable_mem_Ioo L (Sum.inr ()) a b)
      · exact ((definable_lt L (Sum.inl (Sum.inr ())) (Sum.inr ())).inter
          (definable_lt L (Sum.inr ()) (Sum.inl (Sum.inl 0)))).inter
          (definable_mem_Ioo L (Sum.inr ()) a b)
    have hP : (Set.univ : Set M).Definable L
        { v : ((Fin 1 ⊕ Unit) ⊕ Unit) → M |
          v (Sum.inl (Sum.inl 0)) ∈ Ioo a b ∧ v (Sum.inr ()) ∈ Ioo a b ∧
          (if sR then f (v (Sum.inl (Sum.inl 0))) < f (v (Sum.inr ()))
           else f (v (Sum.inr ())) < f (v (Sum.inl (Sum.inl 0)))) } := by
      cases sR <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · have h := hf.definable_apply_lt_apply (α := (Fin 1 ⊕ Unit) ⊕ Unit)
          (Sum.inr ()) (Sum.inl (Sum.inl 0))
        convert h using 1; ext v; simp [and_left_comm]
      · exact hf.definable_apply_lt_apply (α := (Fin 1 ⊕ Unit) ⊕ Unit)
          (Sum.inl (Sum.inl 0)) (Sum.inr ())
    have hAll := definable_forall (definable_imp hInt hP)
    have hEx := definable_exists (hQ.inter hAll)
    refine definable₁_of_definable (hDom.inter hEx) fun v ↦ ?_
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨hv, w, hqw, hall⟩
      refine ⟨hv, fun _ ↦ w, hqw, fun u ⟨hint, hu⟩ ↦ ⟨hv, hu, hall (u ()) hint hu⟩⟩
    · rintro ⟨hv, w, hqw, hall⟩
      refine ⟨hv, w (), hqw, fun t hint ht ↦ (hall (fun _ ↦ t) ⟨hint, ht⟩).2.2⟩
  have hRPos_def : (Set.univ : Set M).Definable₁ L RPos := by
    simpa [RPos] using hDefHelper false true
  have hRNeg_def : (Set.univ : Set M).Definable₁ L RNeg := by
    simpa [RNeg] using hDefHelper false false
  have hLPos_def : (Set.univ : Set M).Definable₁ L LPos := by
    simpa [LPos] using hDefHelper true false
  have hLNeg_def : (Set.univ : Set M).Definable₁ L LNeg := by
    simpa [LNeg] using hDefHelper true true
  -- Every `x ∈ Ioo a b` belongs to `(RPos ∪ RNeg) ∩ (LPos ∪ LNeg)`.
  have hCov : Ioo a b ⊆ (RPos ∩ LPos) ∪ (RNeg ∩ LNeg) ∪ (RPos ∩ LNeg) ∪ (RNeg ∩ LPos) := by
    intro x hx
    have hR : x ∈ RPos ∨ x ∈ RNeg := by
      obtain ⟨v, hxv, hcase⟩ := presented_eventually_right (hOM _ (hf.definable₁_val_lt (f x))) x
      rcases hcase with hIn | hDisj
      · exact Or.inl ⟨hx, v, hxv, fun t ht htab ↦ (hIn ht).2⟩
      · refine Or.inr ⟨hx, min v b, lt_min hxv hx.2, fun t ht htab ↦ ?_⟩
        have hne : f t ≠ f x := fun h ↦ ne_of_gt ht.1 (hinj htab hx h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hlt
        · exact (Set.disjoint_left.mp hDisj ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
            ⟨htab, hgt⟩).elim
    have hL : x ∈ LPos ∨ x ∈ LNeg := by
      obtain ⟨u, hux, hcase⟩ := presented_eventually_left (hOM _ (hf.definable₁_lt_val (f x))) x
      rcases hcase with hIn | hDisj
      · exact Or.inl ⟨hx, u, hux, fun t ht htab ↦ (hIn ht).2⟩
      · refine Or.inr ⟨hx, max u a, max_lt hux hx.1, fun t ht htab ↦ ?_⟩
        have hne : f t ≠ f x := fun h ↦ ne_of_lt ht.2 (hinj htab hx h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (Set.disjoint_left.mp hDisj ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, ht.2⟩
            ⟨htab, hlt⟩).elim
        · exact hgt
    rcases hR with hR | hR <;> rcases hL with hL | hL
    · exact Or.inl (Or.inl (Or.inl ⟨hR, hL⟩))
    · exact Or.inl (Or.inr ⟨hR, hL⟩)
    · exact Or.inr ⟨hR, hL⟩
    · exact Or.inl (Or.inl (Or.inr ⟨hR, hL⟩))
  -- At least one of the 4 definable pieces is infinite, hence contains a subinterval `Ioo c d`.
  have hFour : (RPos ∩ LPos).Infinite ∨ (RNeg ∩ LNeg).Infinite ∨
      (RPos ∩ LNeg).Infinite ∨ (RNeg ∩ LPos).Infinite := by
    by_contra hAllFin
    push Not at hAllFin
    obtain ⟨h1, h2, h3, h4⟩ := hAllFin
    exact ioo_infinite hab ((((h1.union h2).union h3).union h4).subset hCov)
  rcases hFour with h1 | h2 | h3 | h4
  · obtain ⟨c, d, hcd, hSub⟩ :=
      (presented_infinite_iff_exists_Ioo (hOM _ (definable₁_inter hRPos_def hLPos_def))).1 h1
    have hcd_ab : Ioo c d ⊆ Ioo a b := fun x hx ↦ (hSub hx).1.1
    refine ⟨c, d, hcd, hcd_ab, Or.inl (strictMonoOn_of_locally_inc hOM (hf.restrict_Ioo hcd_ab) ?_)⟩
    intro x hx
    obtain ⟨_, v, hxv, hR⟩ := (hSub hx).1
    obtain ⟨_, u, hux, hL⟩ := (hSub hx).2
    exact ⟨u, v, hux, hxv, fun t ht htcd ↦ hL t ht (hcd_ab htcd),
      fun t ht htcd ↦ hR t ht (hcd_ab htcd)⟩
  · obtain ⟨c, d, hcd, hSub⟩ :=
      (presented_infinite_iff_exists_Ioo (hOM _ (definable₁_inter hRNeg_def hLNeg_def))).1 h2
    have hcd_ab : Ioo c d ⊆ Ioo a b := fun x hx ↦ (hSub hx).1.1
    refine ⟨c, d, hcd, hcd_ab, Or.inr (strictAntiOn_of_locally_dec hOM (hf.restrict_Ioo hcd_ab) ?_)⟩
    intro x hx
    obtain ⟨_, v, hxv, hR⟩ := (hSub hx).1
    obtain ⟨_, u, hux, hL⟩ := (hSub hx).2
    exact ⟨u, v, hux, hxv, fun t ht htcd ↦ hL t ht (hcd_ab htcd),
      fun t ht htcd ↦ hR t ht (hcd_ab htcd)⟩
  · obtain ⟨c, d, hcd, hSub⟩ :=
      (presented_infinite_iff_exists_Ioo (hOM _ (definable₁_inter hRPos_def hLNeg_def))).1 h3
    have hcd_ab : Ioo c d ⊆ Ioo a b := fun x hx ↦ (hSub hx).1.1
    exfalso
    refine not_forall_strictLocalMin hOM hcd (hf.restrict_Ioo hcd_ab) (hinj.mono hcd_ab) ?_
    intro x hx
    obtain ⟨_, v, hxv, hR⟩ := (hSub hx).1
    obtain ⟨_, u, hux, hL⟩ := (hSub hx).2
    refine ⟨u, v, hux, hxv, fun t ht htcd htx ↦ ?_⟩
    rcases lt_or_gt_of_ne htx with hlt | hgt
    · exact hL t ⟨ht.1, hlt⟩ (hcd_ab htcd)
    · exact hR t ⟨hgt, ht.2⟩ (hcd_ab htcd)
  · obtain ⟨c, d, hcd, hSub⟩ :=
      (presented_infinite_iff_exists_Ioo (hOM _ (definable₁_inter hRNeg_def hLPos_def))).1 h4
    have hcd_ab : Ioo c d ⊆ Ioo a b := fun x hx ↦ (hSub hx).1.1
    exfalso
    refine not_forall_strictLocalMax hOM hcd (hf.restrict_Ioo hcd_ab) (hinj.mono hcd_ab) ?_
    intro x hx
    obtain ⟨_, v, hxv, hR⟩ := (hSub hx).1
    obtain ⟨_, u, hux, hL⟩ := (hSub hx).2
    refine ⟨u, v, hux, hxv, fun t ht htcd htx ↦ ?_⟩
    rcases lt_or_gt_of_ne htx with hlt | hgt
    · exact hL t ⟨ht.1, hlt⟩ (hcd_ab htcd)
    · exact hR t ⟨hgt, ht.2⟩ (hcd_ab htcd)

omit [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] in
/-- A strictly increasing function on `Ioo c d` whose image is an open interval `Ioo p q` is
continuous on `Ioo c d`. -/
private theorem continuousOn_of_strictMonoOn_image_Ioo [TopologicalSpace M] [OrderTopology M]
    {c d p q : M} {f : M → M} (hMono : StrictMonoOn f (Ioo c d))
    (hImg : f '' Ioo c d = Ioo p q) : ContinuousOn f (Ioo c d) := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_order]
  have hfx : f x ∈ Ioo p q := hImg ▸ ⟨x, hx, rfl⟩
  constructor
  · intro y hy
    by_cases hyp : p < y
    · obtain ⟨u, hu, hfu⟩ : ∃ u ∈ Ioo c d, f u = y := by
        rw [← mem_image, hImg]; exact ⟨hyp, hy.trans hfx.2⟩
      have hux : u < x := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hxu
        · exact ne_of_lt hy hfu.symm
        · exact not_lt_of_gt (hMono hx hu hxu) (hfu.symm ▸ hy)
      refine Filter.mem_of_superset (mem_nhdsWithin.2 ⟨Ioo u d, isOpen_Ioo, ⟨hux, hx.2⟩, Subset.rfl⟩) ?_
      rintro t ⟨⟨hut, _⟩, htcd⟩
      exact hfu ▸ hMono hu htcd hut
    · push Not at hyp
      refine Filter.mem_of_superset self_mem_nhdsWithin fun t ht ↦ ?_
      have hft : f t ∈ Ioo p q := hImg ▸ ⟨t, ht, rfl⟩
      exact lt_of_le_of_lt hyp hft.1
  · intro y hy
    by_cases hyq : y < q
    · obtain ⟨v, hv, hfv⟩ : ∃ v ∈ Ioo c d, f v = y := by
        rw [← mem_image, hImg]; exact ⟨hfx.1.trans hy, hyq⟩
      have hxv : x < v := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hvx
        · exact ne_of_lt hy hfv
        · exact not_lt_of_gt (hMono hv hx hvx) (hfv.symm ▸ hy)
      refine Filter.mem_of_superset (mem_nhdsWithin.2 ⟨Ioo c v, isOpen_Ioo, ⟨hx.1, hxv⟩, Subset.rfl⟩) ?_
      rintro t ⟨⟨_, htv⟩, htcd⟩
      exact hfv ▸ hMono htcd hv htv
    · push Not at hyq
      refine Filter.mem_of_superset self_mem_nhdsWithin fun t ht ↦ ?_
      have hft : f t ∈ Ioo p q := hImg ▸ ⟨t, ht, rfl⟩
      exact lt_of_lt_of_le hft.2 hyq

omit [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] in
/-- Dual of `continuousOn_of_strictMonoOn_image_Ioo` for strictly decreasing functions. -/
private theorem continuousOn_of_strictAntiOn_image_Ioo [TopologicalSpace M] [OrderTopology M]
    {c d p q : M} {f : M → M} (hAnti : StrictAntiOn f (Ioo c d))
    (hImg : f '' Ioo c d = Ioo p q) : ContinuousOn f (Ioo c d) := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_order]
  have hfx : f x ∈ Ioo p q := hImg ▸ ⟨x, hx, rfl⟩
  constructor
  · intro y hy
    by_cases hyp : p < y
    · obtain ⟨v, hv, hfv⟩ : ∃ v ∈ Ioo c d, f v = y := by
        rw [← mem_image, hImg]; exact ⟨hyp, hy.trans hfx.2⟩
      have hxv : x < v := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hvx
        · exact ne_of_lt hy hfv.symm
        · exact not_lt_of_gt (hAnti hv hx hvx) (hfv.symm ▸ hy)
      refine Filter.mem_of_superset (mem_nhdsWithin.2 ⟨Ioo c v, isOpen_Ioo, ⟨hx.1, hxv⟩, Subset.rfl⟩) ?_
      rintro t ⟨⟨_, htv⟩, htcd⟩
      exact hfv ▸ hAnti htcd hv htv
    · push Not at hyp
      refine Filter.mem_of_superset self_mem_nhdsWithin fun t ht ↦ ?_
      have hft : f t ∈ Ioo p q := hImg ▸ ⟨t, ht, rfl⟩
      exact lt_of_le_of_lt hyp hft.1
  · intro y hy
    by_cases hyq : y < q
    · obtain ⟨u, hu, hfu⟩ : ∃ u ∈ Ioo c d, f u = y := by
        rw [← mem_image, hImg]; exact ⟨hfx.1.trans hy, hyq⟩
      have hux : u < x := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hxu
        · exact ne_of_lt hy hfu
        · exact not_lt_of_gt (hAnti hx hu hxu) (hfu.symm ▸ hy)
      refine Filter.mem_of_superset (mem_nhdsWithin.2 ⟨Ioo u d, isOpen_Ioo, ⟨hux, hx.2⟩, Subset.rfl⟩) ?_
      rintro t ⟨⟨hut, _⟩, htcd⟩
      exact hfu ▸ hAnti hu htcd hut
    · push Not at hyq
      refine Filter.mem_of_superset self_mem_nhdsWithin fun t ht ↦ ?_
      have hft : f t ∈ Ioo p q := hImg ▸ ⟨t, ht, rfl⟩
      exact lt_of_lt_of_le hft.2 hyq

/-- **Lemma 3 (Strictly monotone implies continuous on a subinterval).** -/
theorem exists_subinterval_continuous_of_strictMono [TopologicalSpace M] [OrderTopology M]
    (hOM : IsOMinimalStructure L M) {a b : M} (hab : a < b) {f : M → M}
    (hf : DefinableOn L (Ioo a b) f) (hMono : StrictMonoOn f (Ioo a b)) :
    ∃ c d : M, c < d ∧ Ioo c d ⊆ Ioo a b ∧ ContinuousOn f (Ioo c d) := by
  have hImg_inf : (f '' Ioo a b).Infinite :=
    (ioo_infinite hab).image (hMono.injOn)
  obtain ⟨p, q, hpq, hSubImg⟩ :=
    (presented_infinite_iff_exists_Ioo (hOM _ (hf.definable₁_image_Ioo Subset.rfl))).1 hImg_inf
  obtain ⟨p', hpp', hp'q⟩ := exists_between hpq
  obtain ⟨q', hp'q', hq'q⟩ := exists_between hp'q
  obtain ⟨c, hc, hfc⟩ : ∃ c ∈ Ioo a b, f c = p' := hSubImg ⟨hpp', hp'q⟩
  obtain ⟨d, hd, hfd⟩ : ∃ d ∈ Ioo a b, f d = q' := hSubImg ⟨hpp'.trans hp'q', hq'q⟩
  have hcd : c < d := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hdc
    · exact ne_of_lt hp'q' (hfc.symm.trans hfd)
    · exact not_lt_of_gt (hMono hd hc hdc) (hfc.symm ▸ hfd.symm ▸ hp'q')
  have hcd_ab : Ioo c d ⊆ Ioo a b := fun x hx ↦ ⟨hc.1.trans hx.1, hx.2.trans hd.2⟩
  have hImg_cd : f '' Ioo c d = Ioo p' q' := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hfc ▸ hMono hc (hcd_ab hx) hx.1, hfd ▸ hMono (hcd_ab hx) hd hx.2⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hSubImg ⟨hpp'.trans hy.1, hy.2.trans hq'q⟩
      refine ⟨x, ⟨?_, ?_⟩, rfl⟩
      · by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hxc
        · exact ne_of_lt hy.1 hfc.symm
        · exact not_lt_of_gt (hMono hx hc hxc) (hfc ▸ hy.1)
      · by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hdx
        · exact ne_of_lt hy.2 hfd
        · exact not_lt_of_gt (hMono hd hx hdx) (hfd ▸ hy.2)
  exact ⟨c, d, hcd, hcd_ab, continuousOn_of_strictMonoOn_image_Ioo (hMono.mono hcd_ab) hImg_cd⟩

/-- Dual of `exists_subinterval_continuous_of_strictMono` for strictly decreasing functions. -/
theorem exists_subinterval_continuous_of_strictAnti [TopologicalSpace M] [OrderTopology M]
    (hOM : IsOMinimalStructure L M) {a b : M} (hab : a < b) {f : M → M}
    (hf : DefinableOn L (Ioo a b) f) (hAnti : StrictAntiOn f (Ioo a b)) :
    ∃ c d : M, c < d ∧ Ioo c d ⊆ Ioo a b ∧ ContinuousOn f (Ioo c d) := by
  have hImg_inf : (f '' Ioo a b).Infinite :=
    (ioo_infinite hab).image (hAnti.injOn)
  obtain ⟨p, q, hpq, hSubImg⟩ :=
    (presented_infinite_iff_exists_Ioo (hOM _ (hf.definable₁_image_Ioo Subset.rfl))).1 hImg_inf
  obtain ⟨p', hpp', hp'q⟩ := exists_between hpq
  obtain ⟨q', hp'q', hq'q⟩ := exists_between hp'q
  obtain ⟨d, hd, hfd⟩ : ∃ d ∈ Ioo a b, f d = p' := hSubImg ⟨hpp', hp'q⟩
  obtain ⟨c, hc, hfc⟩ : ∃ c ∈ Ioo a b, f c = q' := hSubImg ⟨hpp'.trans hp'q', hq'q⟩
  have hcd : c < d := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hdc
    · exact ne_of_lt hp'q' (hfd.symm.trans hfc)
    · exact not_lt_of_gt (hAnti hd hc hdc) (hfc.symm ▸ hfd.symm ▸ hp'q')
  have hcd_ab : Ioo c d ⊆ Ioo a b := fun x hx ↦ ⟨hc.1.trans hx.1, hx.2.trans hd.2⟩
  have hImg_cd : f '' Ioo c d = Ioo p' q' := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hfd ▸ hAnti (hcd_ab hx) hd hx.2, hfc ▸ hAnti hc (hcd_ab hx) hx.1⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hSubImg ⟨hpp'.trans hy.1, hy.2.trans hq'q⟩
      refine ⟨x, ⟨?_, ?_⟩, rfl⟩
      · by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hxc
        · exact ne_of_lt hy.2 hfc
        · exact not_lt_of_gt (hAnti hx hc hxc) (hfc ▸ hy.2)
      · by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hdx
        · exact ne_of_lt hy.1 hfd.symm
        · exact not_lt_of_gt (hAnti hd hx hdx) (hfd ▸ hy.1)
  exact ⟨c, d, hcd, hcd_ab, continuousOn_of_strictAntiOn_image_Ioo (hAnti.mono hcd_ab) hImg_cd⟩

/-- Every definable function on `Ioo a b` (`a < b`) admits a nonempty open subinterval `Ioo c d`
on which it is continuous and either constant, strictly increasing, or strictly decreasing. -/
theorem exists_subinterval_monotone_continuous [TopologicalSpace M] [OrderTopology M]
    (hOM : IsOMinimalStructure L M) {a b : M} (hab : a < b) {f : M → M}
    (hf : DefinableOn L (Ioo a b) f) :
    ∃ c d : M, c < d ∧ Ioo c d ⊆ Ioo a b ∧ ContinuousOn f (Ioo c d) ∧
      ((∀ x ∈ Ioo c d, ∀ y ∈ Ioo c d, f x = f y) ∨
        StrictMonoOn f (Ioo c d) ∨ StrictAntiOn f (Ioo c d)) := by
  obtain ⟨c₁, d₁, hc₁d₁, h1, hcase⟩ := exists_subinterval_const_or_inj hOM hab hf
  rcases hcase with hConst | hInj
  · refine ⟨c₁, d₁, hc₁d₁, h1, ?_, Or.inl hConst⟩
    obtain ⟨x₀, hx₀⟩ := exists_between hc₁d₁
    have heq : EqOn f (fun _ ↦ f x₀) (Ioo c₁ d₁) := fun x hx ↦ hConst x hx x₀ hx₀
    exact continuousOn_const.congr heq
  · obtain ⟨c₂, d₂, hc₂d₂, h2, hMono⟩ :=
      exists_subinterval_strictMono_or_strictAnti hOM hc₁d₁ (hf.restrict_Ioo h1) hInj
    rcases hMono with hInc | hDec
    · obtain ⟨c, d, hcd, h3, hCont⟩ :=
        exists_subinterval_continuous_of_strictMono hOM hc₂d₂ (hf.restrict_Ioo (h2.trans h1)) hInc
      exact ⟨c, d, hcd, h3.trans (h2.trans h1), hCont, Or.inr (Or.inl (hInc.mono h3))⟩
    · obtain ⟨c, d, hcd, h3, hCont⟩ :=
        exists_subinterval_continuous_of_strictAnti hOM hc₂d₂ (hf.restrict_Ioo (h2.trans h1)) hDec
      exact ⟨c, d, hcd, h3.trans (h2.trans h1), hCont, Or.inr (Or.inr (hDec.mono h3))⟩

omit [Nonempty M] in
/-- Locally constant everywhere on `Ioo c d` implies globally constant on `Ioo c d` for a
definable function in an o-minimal structure. -/
theorem const_of_locally_const (hOM : IsOMinimalStructure L M)
    {c d : M} {f : M → M} (hf : DefinableOn L (Ioo c d) f)
    (hLoc : ∀ x ∈ Ioo c d, ∃ u v : M, u < x ∧ x < v ∧
      ∀ t ∈ Ioo u v, t ∈ Ioo c d → f t = f x) :
    ∀ x ∈ Ioo c d, ∀ y ∈ Ioo c d, f x = f y := by
  intro x hx y hy
  by_contra hne
  rcases lt_or_gt_of_ne (fun h : x = y ↦ hne (congrArg f h)) with hxy | hyx
  · let A : Set M := { t : M | t ∈ Ioo c d ∧ t ≤ y ∧ f t = f x }
    have hA_def : (Set.univ : Set M).Definable₁ L A := by
      have h1 := hf.definable₁_fiber (f x)
      have h2 := definable_le_const L (α := Fin 1) 0 y
      refine definable₁_of_definable (h1.inter h2) fun v ↦ ?_
      simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    obtain ⟨s, hs⟩ := presented_exists_isLUB_of_bddAbove (hOM _ hA_def) ⟨x, hx, le_of_lt hxy, rfl⟩
      ⟨y, fun t ht ↦ ht.2.1⟩
    have hxs : x ≤ s := hs.1 ⟨hx, le_of_lt hxy, rfl⟩
    have hsy : s ≤ y := hs.2 fun t ht ↦ ht.2.1
    have hs_cd : s ∈ Ioo c d := ⟨lt_of_lt_of_le hx.1 hxs, lt_of_le_of_lt hsy hy.2⟩
    obtain ⟨u, v, hus, hsv, hconst⟩ := hLoc s hs_cd
    by_cases hfs : f s = f x
    · have hsy' : s < y := lt_of_le_of_ne hsy fun h ↦ hne (h ▸ hfs).symm
      obtain ⟨t, hst, ht2⟩ := exists_between (lt_min hsy' hsv)
      have hty : t < y := lt_of_lt_of_le ht2 (min_le_left _ _)
      have htv : t < v := lt_of_lt_of_le ht2 (min_le_right _ _)
      have ht_cd : t ∈ Ioo c d := ⟨hs_cd.1.trans hst, hty.trans hy.2⟩
      have hft : f t = f x := (hconst t ⟨hus.trans hst, htv⟩ ht_cd).trans hfs
      exact not_le_of_gt hst (hs.1 ⟨ht_cd, le_of_lt hty, hft⟩)
    · have hxs' : x < s := lt_of_le_of_ne hxs fun h ↦ hfs (h ▸ rfl)
      have hub : max u x ∈ upperBounds A := by
        intro t ht
        by_contra hlt; push Not at hlt
        have hut : u < t := lt_of_le_of_lt (le_max_left _ _) hlt
        have hts : t ≤ s := hs.1 ht
        exact hfs ((hconst t ⟨hut, lt_of_le_of_lt hts hsv⟩ ht.1).symm.trans ht.2.2)
      exact not_le_of_gt (max_lt hus hxs') (hs.2 hub)
  · -- Symmetric: swap `x` and `y` using `IsGLB`.
    let A : Set M := { t : M | t ∈ Ioo c d ∧ y ≤ t ∧ f t = f x }
    have hA_def : (Set.univ : Set M).Definable₁ L A := by
      have h1 := hf.definable₁_fiber (f x)
      have h2 := definable_const_le L (α := Fin 1) y 0
      refine definable₁_of_definable (h1.inter h2) fun v ↦ ?_
      simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    obtain ⟨s, hs⟩ := presented_exists_isGLB_of_bddBelow (hOM _ hA_def) ⟨x, hx, le_of_lt hyx, rfl⟩
      ⟨y, fun t ht ↦ ht.2.1⟩
    have hys : y ≤ s := hs.2 fun t ht ↦ ht.2.1
    have hsx : s ≤ x := hs.1 ⟨hx, le_of_lt hyx, rfl⟩
    have hs_cd : s ∈ Ioo c d := ⟨lt_of_lt_of_le hy.1 hys, lt_of_le_of_lt hsx hx.2⟩
    obtain ⟨u, v, hus, hsv, hconst⟩ := hLoc s hs_cd
    by_cases hfs : f s = f x
    · have hys' : y < s := lt_of_le_of_ne hys fun h ↦ hne (h ▸ hfs.symm)
      obtain ⟨t, ht1, hts⟩ := exists_between (max_lt hys' hus)
      have hyt : y < t := lt_of_le_of_lt (le_max_left _ _) ht1
      have hut : u < t := lt_of_le_of_lt (le_max_right _ _) ht1
      have ht_cd : t ∈ Ioo c d := ⟨hy.1.trans hyt, hts.trans hs_cd.2⟩
      have hft : f t = f x := (hconst t ⟨hut, hts.trans hsv⟩ ht_cd).trans hfs
      exact not_le_of_gt hts (hs.1 ⟨ht_cd, le_of_lt hyt, hft⟩)
    · have hsx' : s < x := lt_of_le_of_ne hsx fun h ↦ hfs (h ▸ rfl)
      have hlb : min v x ∈ lowerBounds A := by
        intro t ht
        by_contra hlt; push Not at hlt
        have htv : t < v := lt_of_lt_of_le hlt (min_le_left _ _)
        have hst : s ≤ t := hs.1 ht
        exact hfs ((hconst t ⟨lt_of_lt_of_le hus hst, htv⟩ ht.1).symm.trans ht.2.2)
      exact not_le_of_gt (lt_min hsv hsx') (hs.2 hlb)

/-- **The Monotonicity Theorem (van den Dries, Ch. 3, Theorem 1.2).**
Let `I = (Piece.interval lo hi).carrier` be any open interval (bounded or unbounded) in an o-minimal
dense linear order without endpoints, and let `f : M → M` be definable on `I`. Then there is a
finite set `E : Finset M` such that on every open interval `Ioo c d ⊆ I \ ↑E`, `f` is continuous
and either constant, strictly increasing, or strictly decreasing. -/
theorem monotonicity_theorem [TopologicalSpace M] [OrderTopology M]
    (hOM : IsOMinimalStructure L M) (lo hi : Option M) {f : M → M}
    (hf : DefinableOn L (Piece.interval lo hi).carrier f) :
    ∃ E : Finset M, (E : Set M) ⊆ (Piece.interval lo hi).carrier ∧
      ∀ c d : M, Ioo c d ⊆ (Piece.interval lo hi).carrier \ (E : Set M) →
        ContinuousOn f (Ioo c d) ∧
        ((∀ x ∈ Ioo c d, ∀ y ∈ Ioo c d, f x = f y) ∨
          StrictMonoOn f (Ioo c d) ∨ StrictAntiOn f (Ioo c d)) := by
  classical
  let I : Set M := (Piece.interval lo hi).carrier
  -- Define the 3 disjoint open definable regions of `I`:
  -- `G_const`: locally constant;
  -- `G_inc`: locally continuous & strictly increasing;
  -- `G_dec`: locally continuous & strictly decreasing.
  let G_const : Set M :=
    { x | x ∈ I ∧ ∃ u v : M, u < x ∧ x < v ∧ Ioo u v ⊆ I ∧
      ∀ t₁ ∈ Ioo u v, ∀ t₂ ∈ Ioo u v, f t₁ = f t₂ }
  let G_inc : Set M :=
    { x | x ∈ I ∧ ∃ u v : M, u < x ∧ x < v ∧ Ioo u v ⊆ I ∧
      ContinuousOn f (Ioo u v) ∧ StrictMonoOn f (Ioo u v) }
  let G_dec : Set M :=
    { x | x ∈ I ∧ ∃ u v : M, u < x ∧ x < v ∧ Ioo u v ⊆ I ∧
      ContinuousOn f (Ioo u v) ∧ StrictAntiOn f (Ioo u v) }
  -- Helper: order-topology continuity on `Ioo u v ⊆ I` is first-order definable in `(u, v)`.
  have hCont_def : (Set.univ : Set M).Definable L
      { w : (Fin 1 ⊕ Fin 2) → M |
        Ioo (w (.inr 0)) (w (.inr 1)) ⊆ I ∧ ContinuousOn f (Ioo (w (.inr 0)) (w (.inr 1))) } := by
    -- `ContinuousOn f (Ioo u v)` iff `∀ t ∈ (u, v), ∀ p q, p < f t < q → ∃ w₁ w₂, u < w₁ < t < w₂ < v ∧ ∀ z ∈ (w₁, w₂), p < f z < q`
    -- Build directly using finite quantifiers!
    have hSub : (Set.univ : Set M).Definable L
        { w : (Fin 1 ⊕ Fin 2) → M | ∀ t : M, w (Sum.inr 0) < t ∧ t < w (Sum.inr 1) → t ∈ I } := by
      have h1 := (definable_lt L (M := M) (α := (Fin 1 ⊕ Fin 2) ⊕ Unit) (Sum.inl (Sum.inr 0)) (Sum.inr ())).inter
        (definable_lt L (M := M) (α := (Fin 1 ⊕ Fin 2) ⊕ Unit) (Sum.inr ()) (Sum.inl (Sum.inr 1)))
      have h2 := definable_mem_interval L (M := M) (α := (Fin 1 ⊕ Fin 2) ⊕ Unit) (Sum.inr ()) lo hi
      have h := definable_forall (definable_imp h1 h2)
      convert h using 1; ext w
      simp only [I, Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
      exact ⟨fun h u ↦ h (u ()), fun h t ↦ h (fun _ ↦ t)⟩
    -- Inner body for variables `(w : Fin 1 ⊕ Fin 2, tpq : Fin 3, w12 : Fin 2, z : Unit)`:
    -- `w1 < z < w2 → p < f z < q`.
    let α0 := Fin 1 ⊕ Fin 2
    let α1 := α0 ⊕ Fin 3 -- tpq: 0 = t, 1 = p, 2 = q
    let α2 := α1 ⊕ Fin 2 -- w12: 0 = w1, 1 = w2
    let α3 := α2 ⊕ Unit  -- z
    have hz_in : (Set.univ : Set M).Definable L
        { v : α3 → M | v (Sum.inl (Sum.inr 0)) < v (Sum.inr ()) ∧ v (Sum.inr ()) < v (Sum.inl (Sum.inr 1)) } :=
      (definable_lt L (Sum.inl (Sum.inr 0)) (Sum.inr ())).inter
        (definable_lt L (Sum.inr ()) (Sum.inl (Sum.inr 1)))
    have hfz_pq : (Set.univ : Set M).Definable L
        { v : α3 → M | ∃ y : Unit → M, v (Sum.inr ()) ∈ I ∧ f (v (Sum.inr ())) = y () ∧
          v (Sum.inl (Sum.inl (Sum.inr 1))) < y () ∧ y () < v (Sum.inl (Sum.inl (Sum.inr 2))) } := by
      have hg := hf.definable_graph_coords (α := α3 ⊕ Unit) (Sum.inl (Sum.inr ())) (Sum.inr ())
      have h1 := definable_lt L (M := M) (α := α3 ⊕ Unit) (Sum.inl (Sum.inl (Sum.inl (Sum.inr 1)))) (Sum.inr ())
      have h2 := definable_lt L (M := M) (α := α3 ⊕ Unit) (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl (Sum.inr 2))))
      have h := definable_exists (hg.inter (h1.inter h2))
      convert h using 1; ext v
      simp only [I, Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr, and_assoc]
    have hAll_z := definable_forall (definable_imp hz_in hfz_pq)
    have hw12_ok : (Set.univ : Set M).Definable L
        { v : α2 → M | v (Sum.inl (Sum.inl (Sum.inr 0))) < v (Sum.inr 0) ∧
          v (Sum.inr 0) < v (Sum.inl (Sum.inr 0)) ∧ v (Sum.inl (Sum.inr 0)) < v (Sum.inr 1) ∧
          v (Sum.inr 1) < v (Sum.inl (Sum.inl (Sum.inr 1))) } :=
      (definable_lt L (Sum.inl (Sum.inl (Sum.inr 0))) (Sum.inr 0)).inter
        ((definable_lt L (Sum.inr 0) (Sum.inl (Sum.inr 0))).inter
          ((definable_lt L (Sum.inl (Sum.inr 0)) (Sum.inr 1)).inter
            (definable_lt L (Sum.inr 1) (Sum.inl (Sum.inl (Sum.inr 1))))))
    have hEx_w12 := definable_exists (hw12_ok.inter hAll_z)
    have htpq_hyp : (Set.univ : Set M).Definable L
        { v : α1 → M | v (Sum.inl (Sum.inr 0)) < v (Sum.inr 0) ∧ v (Sum.inr 0) < v (Sum.inl (Sum.inr 1)) ∧
          ∃ y : Unit → M, v (Sum.inr 0) ∈ I ∧ f (v (Sum.inr 0)) = y () ∧
            v (Sum.inr 1) < y () ∧ y () < v (Sum.inr 2) } := by
      have ht := (definable_lt L (M := M) (α := α1) (Sum.inl (Sum.inr 0)) (Sum.inr 0)).inter
        (definable_lt L (M := M) (α := α1) (Sum.inr 0) (Sum.inl (Sum.inr 1)))
      have hg := hf.definable_graph_coords (α := α1 ⊕ Unit) (Sum.inl (Sum.inr 0)) (Sum.inr ())
      have h1 := definable_lt L (M := M) (α := α1 ⊕ Unit) (Sum.inl (Sum.inr 1)) (Sum.inr ())
      have h2 := definable_lt L (M := M) (α := α1 ⊕ Unit) (Sum.inr ()) (Sum.inl (Sum.inr 2))
      have hy := definable_exists (hg.inter (h1.inter h2))
      convert ht.inter hy using 1; ext v
      simp only [I, Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr, and_assoc]
    have hAll_tpq := definable_forall (definable_imp htpq_hyp hEx_w12)
    convert hSub.inter hAll_tpq using 1
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hsub, hcont⟩
      refine ⟨fun t ht ↦ hsub ht, fun tpq ⟨ht1, ht2, y, htI, hft, hp, hq⟩ ↦ ?_⟩
      simp only [Sum.elim_inl, Sum.elim_inr] at ht1 ht2 htI hft hp hq
      have hmem : Ioo (tpq 1) (tpq 2) ∈ nhds (f (tpq 0)) :=
        Ioo_mem_nhds (hft ▸ hp) (hft ▸ hq)
      have hpre := hcont (tpq 0) ⟨ht1, ht2⟩ hmem
      rw [Filter.mem_map, mem_nhdsWithin] at hpre
      obtain ⟨U, hUo, htU, hUsub⟩ := hpre
      obtain ⟨w₁, w₂, htw, hwsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hUo.mem_nhds htU)
      let w₁' := max w₁ (w (.inr 0))
      let w₂' := min w₂ (w (.inr 1))
      have hw₁'_lt : w₁' < tpq 0 := max_lt htw.1 ht1
      have hw₂'_gt : tpq 0 < w₂' := lt_min htw.2 ht2
      obtain ⟨a₁, ha₁_1, ha₁_2⟩ := exists_between hw₁'_lt
      obtain ⟨a₂, ha₂_1, ha₂_2⟩ := exists_between hw₂'_gt
      refine ⟨![a₁, a₂], ⟨lt_of_le_of_lt (le_max_right _ _) ha₁_1, ha₁_2, ha₂_1,
        lt_of_lt_of_le ha₂_2 (min_le_right _ _)⟩, fun z ⟨hz1, hz2⟩ ↦ ?_⟩
      simp only [Sum.elim_inl, Sum.elim_inr] at hz1 hz2
      have hz_Ioo : z () ∈ Ioo (w (.inr 0)) (w (.inr 1)) :=
        ⟨(lt_of_le_of_lt (le_max_right _ _) ha₁_1).trans hz1,
         hz2.trans (lt_of_lt_of_le ha₂_2 (min_le_right _ _))⟩
      have hz_U : z () ∈ U := hwsub
        ⟨(lt_of_le_of_lt (le_max_left _ _) ha₁_1).trans hz1,
         hz2.trans (lt_of_lt_of_le ha₂_2 (min_le_left _ _))⟩
      have hfz := hUsub ⟨hz_U, hz_Ioo⟩
      exact ⟨fun _ ↦ f (z ()), hsub hz_Ioo, rfl, hfz.1, hfz.2⟩
    · rintro ⟨hsub, hfo⟩
      refine ⟨fun t ht ↦ hsub t ht, fun t ht ↦ ?_⟩
      rw [ContinuousWithinAt, tendsto_order]
      constructor
      · intro p hp
        obtain ⟨q, hq⟩ := exists_gt (f t)
        obtain ⟨w12, ⟨huw1, hw1t, htw2, hw2v⟩, hall⟩ :=
          hfo ![t, p, q] ⟨ht.1, ht.2, fun _ ↦ f t, hsub t ht, rfl, hp, hq⟩
        simp only [Sum.elim_inl, Sum.elim_inr] at huw1 hw1t htw2 hw2v
        refine Filter.mem_of_superset (mem_nhdsWithin.2 ⟨Ioo (w12 0) (w12 1), isOpen_Ioo,
          ⟨hw1t, htw2⟩, Subset.rfl⟩) ?_
        rintro z ⟨hz, _⟩
        obtain ⟨y, _, hfy, hpy, _⟩ := hall (fun _ ↦ z) hz
        simp only [Sum.elim_inl, Sum.elim_inr] at hfy hpy
        show p < f z
        exact hfy ▸ hpy
      · intro q hq
        obtain ⟨p, hp⟩ := exists_lt (f t)
        obtain ⟨w12, ⟨huw1, hw1t, htw2, hw2v⟩, hall⟩ :=
          hfo ![t, p, q] ⟨ht.1, ht.2, fun _ ↦ f t, hsub t ht, rfl, hp, hq⟩
        simp only [Sum.elim_inl, Sum.elim_inr] at huw1 hw1t htw2 hw2v
        refine Filter.mem_of_superset (mem_nhdsWithin.2 ⟨Ioo (w12 0) (w12 1), isOpen_Ioo,
          ⟨hw1t, htw2⟩, Subset.rfl⟩) ?_
        rintro z ⟨hz, _⟩
        obtain ⟨y, _, hfy, _, hyq⟩ := hall (fun _ ↦ z) hz
        simp only [Sum.elim_inl, Sum.elim_inr] at hfy hyq
        show f z < q
        exact hfy ▸ hyq
  -- Show `G_const`, `G_inc`, `G_dec` are all `Definable₁`.
  have hG_const_def : (Set.univ : Set M).Definable₁ L G_const := by
    have huxv : (Set.univ : Set M).Definable L
        { w : (Fin 1 ⊕ Fin 2) → M | w (Sum.inr 0) < w (Sum.inl 0) ∧ w (Sum.inl 0) < w (Sum.inr 1) } :=
      (definable_lt L (Sum.inr 0) (Sum.inl 0)).inter (definable_lt L (Sum.inl 0) (Sum.inr 1))
    have hSub : (Set.univ : Set M).Definable L
        { w : (Fin 1 ⊕ Fin 2) → M | Ioo (w (Sum.inr 0)) (w (Sum.inr 1)) ⊆ I } := by
      have h1 := (definable_lt L (M := M) (α := (Fin 1 ⊕ Fin 2) ⊕ Unit) (Sum.inl (Sum.inr 0)) (Sum.inr ())).inter
        (definable_lt L (M := M) (α := (Fin 1 ⊕ Fin 2) ⊕ Unit) (Sum.inr ()) (Sum.inl (Sum.inr 1)))
      have h2 := definable_mem_interval L (M := M) (α := (Fin 1 ⊕ Fin 2) ⊕ Unit) (Sum.inr ()) lo hi
      have h := definable_forall (definable_imp h1 h2)
      convert h using 1; ext w
      simp only [I, Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
      exact ⟨fun h u hu ↦ h hu, fun h t ht ↦ h (fun _ ↦ t) ht⟩
    have hEqAll : (Set.univ : Set M).Definable L
        { w : (Fin 1 ⊕ Fin 2) → M | ∀ t : Fin 2 → M,
          t 0 ∈ Ioo (w (Sum.inr 0)) (w (Sum.inr 1)) ∧ t 1 ∈ Ioo (w (Sum.inr 0)) (w (Sum.inr 1)) →
          t 0 ∈ I ∧ t 1 ∈ I ∧ f (t 0) = f (t 1) } := by
      have hIn := ((definable_lt L (M := M) (α := (Fin 1 ⊕ Fin 2) ⊕ Fin 2) (Sum.inl (Sum.inr 0)) (Sum.inr 0)).inter
        (definable_lt L (M := M) (Sum.inr 0) (Sum.inl (Sum.inr 1)))).inter
        ((definable_lt L (M := M) (Sum.inl (Sum.inr 0)) (Sum.inr 1)).inter
          (definable_lt L (M := M) (Sum.inr 1) (Sum.inl (Sum.inr 1))))
      have hEq := hf.definable_apply_eq_apply (α := (Fin 1 ⊕ Fin 2) ⊕ Fin 2) (Sum.inr 0) (Sum.inr 1)
      have h := definable_forall (definable_imp hIn hEq)
      convert h using 1; ext w
      simp only [I, Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr, mem_Ioo]
    have hEx := definable_exists ((huxv.inter hSub).inter hEqAll)
    refine definable₁_of_definable ((definable_mem_interval L (α := Fin 1) 0 lo hi).inter hEx) fun v ↦ ?_
    simp only [G_const, I, Set.mem_inter_iff, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨hv, u, v', hux, hxv, hsub, hconst⟩
      exact ⟨hv, ![u, v'], ⟨⟨hux, hxv⟩, hsub⟩, fun t ⟨h1, h2⟩ ↦ ⟨hsub h1, hsub h2, hconst _ h1 _ h2⟩⟩
    · rintro ⟨hv, uv, ⟨⟨hux, hxv⟩, hsub⟩, hall⟩
      exact ⟨hv, uv 0, uv 1, hux, hxv, hsub, fun t₁ h1 t₂ h2 ↦ (hall ![t₁, t₂] ⟨h1, h2⟩).2.2⟩
  have hG_inc_def : (Set.univ : Set M).Definable₁ L G_inc := by
    have huxv : (Set.univ : Set M).Definable L
        { w : (Fin 1 ⊕ Fin 2) → M | w (Sum.inr 0) < w (Sum.inl 0) ∧ w (Sum.inl 0) < w (Sum.inr 1) } :=
      (definable_lt L (Sum.inr 0) (Sum.inl 0)).inter (definable_lt L (Sum.inl 0) (Sum.inr 1))
    have hMonoAll : (Set.univ : Set M).Definable L
        { w : (Fin 1 ⊕ Fin 2) → M | ∀ t : Fin 2 → M,
          t 0 ∈ Ioo (w (Sum.inr 0)) (w (Sum.inr 1)) ∧ t 1 ∈ Ioo (w (Sum.inr 0)) (w (Sum.inr 1)) ∧ t 0 < t 1 →
          t 0 ∈ I ∧ t 1 ∈ I ∧ f (t 0) < f (t 1) } := by
      have hIn := (((definable_lt L (M := M) (α := (Fin 1 ⊕ Fin 2) ⊕ Fin 2) (Sum.inl (Sum.inr 0)) (Sum.inr 0)).inter
        (definable_lt L (M := M) (Sum.inr 0) (Sum.inl (Sum.inr 1)))).inter
        ((definable_lt L (M := M) (Sum.inl (Sum.inr 0)) (Sum.inr 1)).inter
          (definable_lt L (M := M) (Sum.inr 1) (Sum.inl (Sum.inr 1))))).inter
        (definable_lt L (M := M) (Sum.inr 0) (Sum.inr 1))
      have hLt := hf.definable_apply_lt_apply (α := (Fin 1 ⊕ Fin 2) ⊕ Fin 2) (Sum.inr 0) (Sum.inr 1)
      have h := definable_forall (definable_imp hIn hLt)
      convert h using 1; ext w
      simp only [I, Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr, mem_Ioo,
        and_assoc]
    have hEx := definable_exists ((huxv.inter hCont_def).inter hMonoAll)
    refine definable₁_of_definable ((definable_mem_interval L (α := Fin 1) 0 lo hi).inter hEx) fun v ↦ ?_
    simp only [G_inc, I, Set.mem_inter_iff, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨hv, u, v', hux, hxv, hsub, hcont, hmono⟩
      exact ⟨hv, ![u, v'], ⟨⟨hux, hxv⟩, hsub, hcont⟩,
        fun t ⟨h1, h2, hlt⟩ ↦ ⟨hsub h1, hsub h2, hmono h1 h2 hlt⟩⟩
    · rintro ⟨hv, uv, ⟨⟨hux, hxv⟩, hsub, hcont⟩, hall⟩
      exact ⟨hv, uv 0, uv 1, hux, hxv, hsub, hcont,
        fun t₁ h1 t₂ h2 hlt ↦ (hall ![t₁, t₂] ⟨h1, h2, hlt⟩).2.2⟩
  have hG_dec_def : (Set.univ : Set M).Definable₁ L G_dec := by
    have huxv : (Set.univ : Set M).Definable L
        { w : (Fin 1 ⊕ Fin 2) → M | w (Sum.inr 0) < w (Sum.inl 0) ∧ w (Sum.inl 0) < w (Sum.inr 1) } :=
      (definable_lt L (Sum.inr 0) (Sum.inl 0)).inter (definable_lt L (Sum.inl 0) (Sum.inr 1))
    have hAntiAll : (Set.univ : Set M).Definable L
        { w : (Fin 1 ⊕ Fin 2) → M | ∀ t : Fin 2 → M,
          t 0 ∈ Ioo (w (Sum.inr 0)) (w (Sum.inr 1)) ∧ t 1 ∈ Ioo (w (Sum.inr 0)) (w (Sum.inr 1)) ∧ t 0 < t 1 →
          t 1 ∈ I ∧ t 0 ∈ I ∧ f (t 1) < f (t 0) } := by
      have hIn := (((definable_lt L (M := M) (α := (Fin 1 ⊕ Fin 2) ⊕ Fin 2) (Sum.inl (Sum.inr 0)) (Sum.inr 0)).inter
        (definable_lt L (M := M) (Sum.inr 0) (Sum.inl (Sum.inr 1)))).inter
        ((definable_lt L (M := M) (Sum.inl (Sum.inr 0)) (Sum.inr 1)).inter
          (definable_lt L (M := M) (Sum.inr 1) (Sum.inl (Sum.inr 1))))).inter
        (definable_lt L (M := M) (Sum.inr 0) (Sum.inr 1))
      have hLt := hf.definable_apply_lt_apply (α := (Fin 1 ⊕ Fin 2) ⊕ Fin 2) (Sum.inr 1) (Sum.inr 0)
      have h := definable_forall (definable_imp hIn hLt)
      convert h using 1; ext w
      simp only [I, Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr, mem_Ioo,
        and_assoc]
    have hEx := definable_exists ((huxv.inter hCont_def).inter hAntiAll)
    refine definable₁_of_definable ((definable_mem_interval L (α := Fin 1) 0 lo hi).inter hEx) fun v ↦ ?_
    simp only [G_dec, I, Set.mem_inter_iff, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨hv, u, v', hux, hxv, hsub, hcont, hanti⟩
      exact ⟨hv, ![u, v'], ⟨⟨hux, hxv⟩, hsub, hcont⟩,
        fun t ⟨h1, h2, hlt⟩ ↦ ⟨hsub h2, hsub h1, hanti h1 h2 hlt⟩⟩
    · rintro ⟨hv, uv, ⟨⟨hux, hxv⟩, hsub, hcont⟩, hall⟩
      exact ⟨hv, uv 0, uv 1, hux, hxv, hsub, hcont,
        fun t₁ h1 t₂ h2 hlt ↦ (hall ![t₁, t₂] ⟨h1, h2, hlt⟩).2.2⟩
  -- `E₀ = I \ (G_const ∪ G_inc ∪ G_dec)` is finite (else a subinterval contradicts
  -- `exists_subinterval_monotone_continuous`).
  let E₀ : Set M := I \ (G_const ∪ G_inc ∪ G_dec)
  have hE₀_fin : E₀.Finite := by
    by_contra hInf
    have hE₀_def : (Set.univ : Set M).Definable₁ L E₀ :=
      definable₁_sdiff (definable₁_mem_interval L lo hi)
        (definable₁_union (definable₁_union hG_const_def hG_inc_def) hG_dec_def)
    obtain ⟨a, b, hab, hSub⟩ := (presented_infinite_iff_exists_Ioo (hOM _ hE₀_def)).1 hInf
    obtain ⟨c, d, hcd, hcd_ab, hCont, hCase⟩ :=
      exists_subinterval_monotone_continuous hOM hab (hf.restrict_Ioo fun x hx ↦ (hSub hx).1)
    obtain ⟨x, hx⟩ := exists_between hcd
    have hx_not : x ∉ G_const ∪ G_inc ∪ G_dec := (hSub (hcd_ab hx)).2
    have hcd_I : Ioo c d ⊆ I := fun t ht ↦ (hSub (hcd_ab ht)).1
    rcases hCase with hC | hInc | hDec
    · exact hx_not (Or.inl (Or.inl ⟨hcd_I hx, c, d, hx.1, hx.2, hcd_I, hC⟩))
    · exact hx_not (Or.inl (Or.inr ⟨hcd_I hx, c, d, hx.1, hx.2, hcd_I, hCont, hInc⟩))
    · exact hx_not (Or.inr ⟨hcd_I hx, c, d, hx.1, hx.2, hcd_I, hCont, hDec⟩)
  -- The three open sets `G_const, G_inc, G_dec` are pairwise disjoint!
  have hDisj_ci : Disjoint G_const G_inc := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    obtain ⟨_, u₁, v₁, hu₁, hv₁, _, hC⟩ := h1
    obtain ⟨_, u₂, v₂, hu₂, hv₂, _, _, hInc⟩ := h2
    obtain ⟨t, hxt, ht2⟩ := exists_between (lt_min hv₁ hv₂)
    have h1' : f x = f t := hC x ⟨hu₁, hv₁⟩ t ⟨hu₁.trans hxt, lt_of_lt_of_le ht2 (min_le_left _ _)⟩
    have h2' : f x < f t := hInc ⟨hu₂, hv₂⟩ ⟨hu₂.trans hxt, lt_of_lt_of_le ht2 (min_le_right _ _)⟩ hxt
    exact ne_of_lt h2' h1'
  have hDisj_cd : Disjoint G_const G_dec := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    obtain ⟨_, u₁, v₁, hu₁, hv₁, _, hC⟩ := h1
    obtain ⟨_, u₂, v₂, hu₂, hv₂, _, _, hDec⟩ := h2
    obtain ⟨t, hxt, ht2⟩ := exists_between (lt_min hv₁ hv₂)
    have h1' : f x = f t := hC x ⟨hu₁, hv₁⟩ t ⟨hu₁.trans hxt, lt_of_lt_of_le ht2 (min_le_left _ _)⟩
    have h2' : f t < f x := hDec ⟨hu₂, hv₂⟩ ⟨hu₂.trans hxt, lt_of_lt_of_le ht2 (min_le_right _ _)⟩ hxt
    exact ne_of_gt h2' h1'
  have hDisj_id : Disjoint G_inc G_dec := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    obtain ⟨_, u₁, v₁, hu₁, hv₁, _, _, hInc⟩ := h1
    obtain ⟨_, u₂, v₂, hu₂, hv₂, _, _, hDec⟩ := h2
    obtain ⟨t, hxt, ht2⟩ := exists_between (lt_min hv₁ hv₂)
    have h1' : f x < f t := hInc ⟨hu₁, hv₁⟩ ⟨hu₁.trans hxt, lt_of_lt_of_le ht2 (min_le_left _ _)⟩ hxt
    have h2' : f t < f x := hDec ⟨hu₂, hv₂⟩ ⟨hu₂.trans hxt, lt_of_lt_of_le ht2 (min_le_right _ _)⟩ hxt
    exact not_lt_of_gt h1' h2'
  refine ⟨hE₀_fin.toFinset, fun x hx ↦ (hE₀_fin.mem_toFinset.1 hx).1, fun c d hSub ↦ ?_⟩
  have hcd_I : Ioo c d ⊆ I := fun x hx ↦ (hSub hx).1
  have hcd_cov : Ioo c d ⊆ G_const ∪ G_inc ∪ G_dec := by
    intro x hx
    have hnot : x ∉ E₀ := fun hxE ↦ (hSub hx).2 (hE₀_fin.mem_toFinset.2 hxE)
    by_contra h
    exact hnot ⟨(hSub hx).1, h⟩
  -- Since `G_const, G_inc, G_dec` are open and pairwise disjoint, any open interval `Ioo c d`
  -- contained in their union lies entirely in ONE of them (by definable connectedness!).
  have hOne : Ioo c d ⊆ G_const ∨ Ioo c d ⊆ G_inc ∨ Ioo c d ⊆ G_dec := by
    by_cases hcd : c < d
    · -- Helper: if `S` is definable, `S ⊆ Ioo c d`, `S` is open in `Ioo c d`, and `Ioo c d \ S` is
      -- open in `Ioo c d`, then `S = ∅ ∨ S = Ioo c d`.
      have hConn : ∀ S : Set M, (Set.univ : Set M).Definable₁ L S → S ⊆ Ioo c d →
          (∀ x ∈ S, ∃ u v, u < x ∧ x < v ∧ Ioo u v ∩ Ioo c d ⊆ S) →
          (∀ x ∈ Ioo c d, x ∉ S → ∃ u v, u < x ∧ x < v ∧ Disjoint (Ioo u v ∩ Ioo c d) S) →
          S = ∅ ∨ S = Ioo c d := by
        intro S hS_def hS_sub hS_open hS_closed
        by_cases hne : S.Nonempty
        · right
          apply Subset.antisymm hS_sub
          intro y hy
          by_contra hy_not
          obtain ⟨x, hx⟩ := hne
          rcases lt_trichotomy x y with hxy | rfl | hyx
          · have hA_def : (Set.univ : Set M).Definable₁ L (S ∩ Iic y) :=
              definable₁_inter hS_def (definable₁_Iic L y)
            obtain ⟨s, hs⟩ := presented_exists_isLUB_of_bddAbove (hOM _ hA_def) ⟨x, hx, le_of_lt hxy⟩
              ⟨y, fun t ht ↦ ht.2⟩
            have hxs : x ≤ s := hs.1 ⟨hx, le_of_lt hxy⟩
            have hsy : s ≤ y := hs.2 fun t ht ↦ ht.2
            have hs_cd : s ∈ Ioo c d := ⟨lt_of_lt_of_le (hS_sub hx).1 hxs, lt_of_le_of_lt hsy hy.2⟩
            by_cases hsS : s ∈ S
            · have hsy' : s < y := lt_of_le_of_ne hsy fun h ↦ hy_not (h ▸ hsS)
              obtain ⟨u, v, hus, hsv, hsub⟩ := hS_open s hsS
              obtain ⟨t, hst, ht2⟩ := exists_between (lt_min hsy' hsv)
              have ht_cd : t ∈ Ioo c d := ⟨hs_cd.1.trans hst, (lt_of_lt_of_le ht2 (min_le_left _ _)).trans hy.2⟩
              have htS : t ∈ S := hsub ⟨⟨hus.trans hst, lt_of_lt_of_le ht2 (min_le_right _ _)⟩, ht_cd⟩
              exact not_le_of_gt hst (hs.1 ⟨htS, le_of_lt (lt_of_lt_of_le ht2 (min_le_left _ _))⟩)
            · have hxs' : x < s := lt_of_le_of_ne hxs fun h ↦ hsS (h ▸ hx)
              obtain ⟨u, v, hus, hsv, hdisj⟩ := hS_closed s hs_cd hsS
              have hub : max u x ∈ upperBounds (S ∩ Iic y) := by
                intro t ht
                by_contra hlt; push Not at hlt
                exact Set.disjoint_left.mp hdisj
                  ⟨⟨lt_of_le_of_lt (le_max_left _ _) hlt, lt_of_le_of_lt (hs.1 ht) hsv⟩, hS_sub ht.1⟩ ht.1
              exact not_le_of_gt (max_lt hus hxs') (hs.2 hub)
          · exact hy_not hx
          · have hA_def : (Set.univ : Set M).Definable₁ L (S ∩ Ici y) :=
              definable₁_inter hS_def (definable₁_Ici L y)
            obtain ⟨s, hs⟩ := presented_exists_isGLB_of_bddBelow (hOM _ hA_def) ⟨x, hx, le_of_lt hyx⟩
              ⟨y, fun t ht ↦ ht.2⟩
            have hys : y ≤ s := hs.2 fun t ht ↦ ht.2
            have hsx : s ≤ x := hs.1 ⟨hx, le_of_lt hyx⟩
            have hs_cd : s ∈ Ioo c d := ⟨lt_of_lt_of_le hy.1 hys, lt_of_le_of_lt hsx (hS_sub hx).2⟩
            by_cases hsS : s ∈ S
            · have hys' : y < s := lt_of_le_of_ne hys fun h ↦ hy_not (h ▸ hsS)
              obtain ⟨u, v, hus, hsv, hsub⟩ := hS_open s hsS
              obtain ⟨t, ht1, hts⟩ := exists_between (max_lt hys' hus)
              have ht_cd : t ∈ Ioo c d := ⟨hy.1.trans (lt_of_le_of_lt (le_max_left _ _) ht1), hts.trans hs_cd.2⟩
              have htS : t ∈ S := hsub ⟨⟨lt_of_le_of_lt (le_max_right _ _) ht1, hts.trans hsv⟩, ht_cd⟩
              exact not_le_of_gt hts (hs.1 ⟨htS, le_of_lt (lt_of_le_of_lt (le_max_left _ _) ht1)⟩)
            · have hsx' : s < x := lt_of_le_of_ne hsx fun h ↦ hsS (h ▸ hx)
              obtain ⟨u, v, hus, hsv, hdisj⟩ := hS_closed s hs_cd hsS
              have hlb : min v x ∈ lowerBounds (S ∩ Ici y) := by
                intro t ht
                by_contra hlt; push Not at hlt
                exact Set.disjoint_left.mp hdisj
                  ⟨⟨lt_of_lt_of_le hus (hs.1 ht), lt_of_lt_of_le hlt (min_le_left _ _)⟩, hS_sub ht.1⟩ ht.1
              exact not_le_of_gt (lt_min hsv hsx') (hs.2 hlb)
        · exact Or.inl (not_nonempty_iff_eq_empty.1 hne)
      have hG_const_open : ∀ x ∈ G_const, ∃ u v, u < x ∧ x < v ∧ Ioo u v ⊆ G_const := by
        rintro x ⟨_, u, v, hux, hxv, hsub, hC⟩
        exact ⟨u, v, hux, hxv, fun t ht ↦ ⟨hsub ht, u, v, ht.1, ht.2, hsub, hC⟩⟩
      have hG_inc_open : ∀ x ∈ G_inc, ∃ u v, u < x ∧ x < v ∧ Ioo u v ⊆ G_inc := by
        rintro x ⟨_, u, v, hux, hxv, hsub, hcont, hinc⟩
        exact ⟨u, v, hux, hxv, fun t ht ↦ ⟨hsub ht, u, v, ht.1, ht.2, hsub, hcont, hinc⟩⟩
      have hG_dec_open : ∀ x ∈ G_dec, ∃ u v, u < x ∧ x < v ∧ Ioo u v ⊆ G_dec := by
        rintro x ⟨_, u, v, hux, hxv, hsub, hcont, hdec⟩
        exact ⟨u, v, hux, hxv, fun t ht ↦ ⟨hsub ht, u, v, ht.1, ht.2, hsub, hcont, hdec⟩⟩
      have hC_alt := hConn (G_const ∩ Ioo c d) (definable₁_inter hG_const_def (definable₁_mem_Ioo L c d))
        inter_subset_right
        (fun x hx ↦ by
          obtain ⟨u, v, hux, hxv, hsub⟩ := hG_const_open x hx.1
          exact ⟨u, v, hux, hxv, fun t ht ↦ ⟨hsub ht.1, ht.2⟩⟩)
        (fun x hx hxnot ↦ by
          have h1 : x ∈ G_inc ∨ x ∈ G_dec := by
            rcases hcd_cov hx with (hC | hInc) | hDec
            · exact (hxnot ⟨hC, hx⟩).elim
            · exact Or.inl hInc
            · exact Or.inr hDec
          rcases h1 with hInc | hDec
          · obtain ⟨u, v, hux, hxv, hsub⟩ := hG_inc_open x hInc
            exact ⟨u, v, hux, hxv, Set.disjoint_left.mpr fun t ht htC ↦
              Set.disjoint_left.mp hDisj_ci htC.1 (hsub ht.1)⟩
          · obtain ⟨u, v, hux, hxv, hsub⟩ := hG_dec_open x hDec
            exact ⟨u, v, hux, hxv, Set.disjoint_left.mpr fun t ht htC ↦
              Set.disjoint_left.mp hDisj_cd htC.1 (hsub ht.1)⟩)
      rcases hC_alt with hC_emp | hC_all
      · have hI_alt := hConn (G_inc ∩ Ioo c d) (definable₁_inter hG_inc_def (definable₁_mem_Ioo L c d))
          inter_subset_right
          (fun x hx ↦ by
            obtain ⟨u, v, hux, hxv, hsub⟩ := hG_inc_open x hx.1
            exact ⟨u, v, hux, hxv, fun t ht ↦ ⟨hsub ht.1, ht.2⟩⟩)
          (fun x hx hxnot ↦ by
            have hDec : x ∈ G_dec := by
              rcases hcd_cov hx with (hC | hInc) | hDec
              · exfalso; exact Set.notMem_empty x (hC_emp ▸ ⟨hC, hx⟩)
              · exact (hxnot ⟨hInc, hx⟩).elim
              · exact hDec
            obtain ⟨u, v, hux, hxv, hsub⟩ := hG_dec_open x hDec
            exact ⟨u, v, hux, hxv, Set.disjoint_left.mpr fun t ht htI ↦
              Set.disjoint_left.mp hDisj_id htI.1 (hsub ht.1)⟩)
        rcases hI_alt with hI_emp | hI_all
        · right; right
          intro x hx
          rcases hcd_cov hx with (hC | hInc) | hDec
          · exact (Set.notMem_empty x (hC_emp ▸ ⟨hC, hx⟩)).elim
          · exact (Set.notMem_empty x (hI_emp ▸ ⟨hInc, hx⟩)).elim
          · exact hDec
        · right; left; exact fun x hx ↦ (hI_all ▸ hx).1
      · left; exact fun x hx ↦ (hC_all ▸ hx).1
    · left; intro x hx; exact (hcd (hx.1.trans hx.2)).elim
  rcases hOne with hC | hInc | hDec
  · have hConst : ∀ x ∈ Ioo c d, ∀ y ∈ Ioo c d, f x = f y :=
      const_of_locally_const hOM (hf.restrict_Ioo hcd_I) fun x hx ↦ by
        obtain ⟨_, u, v, hux, hxv, _, hloc⟩ := hC hx
        exact ⟨u, v, hux, hxv, fun t ht _ ↦ hloc t ht x ⟨hux, hxv⟩⟩
    refine ⟨?_, Or.inl hConst⟩
    intro x hx
    obtain ⟨_, u, v, hux, hxv, _, hloc⟩ := hC hx
    have hcont : ContinuousOn f (Ioo u v) :=
      continuousOn_const.congr fun t ht ↦ hloc t ht x ⟨hux, hxv⟩
    exact (hcont.continuousAt (Ioo_mem_nhds hux hxv)).continuousWithinAt
  · refine ⟨?_, Or.inr (Or.inl ?_)⟩
    · intro x hx
      obtain ⟨_, u, v, hux, hxv, _, hcont, _⟩ := hInc hx
      exact (hcont.continuousAt (Ioo_mem_nhds hux hxv)).continuousWithinAt
    · refine strictMonoOn_of_locally_inc hOM (hf.restrict_Ioo hcd_I) fun x hx ↦ ?_
      obtain ⟨_, u, v, hux, hxv, _, _, hloc⟩ := hInc hx
      exact ⟨u, v, hux, hxv, fun t ht _ ↦ hloc ⟨ht.1, ht.2.trans hxv⟩ ⟨hux, hxv⟩ ht.2,
        fun t ht _ ↦ hloc ⟨hux, hxv⟩ ⟨hux.trans ht.1, ht.2⟩ ht.1⟩
  · refine ⟨?_, Or.inr (Or.inr ?_)⟩
    · intro x hx
      obtain ⟨_, u, v, hux, hxv, _, hcont, _⟩ := hDec hx
      exact (hcont.continuousAt (Ioo_mem_nhds hux hxv)).continuousWithinAt
    · refine strictAntiOn_of_locally_dec hOM (hf.restrict_Ioo hcd_I) fun x hx ↦ ?_
      obtain ⟨_, u, v, hux, hxv, _, _, hloc⟩ := hDec hx
      exact ⟨u, v, hux, hxv, fun t ht _ ↦ hloc ⟨ht.1, ht.2.trans hxv⟩ ⟨hux, hxv⟩ ht.2,
        fun t ht _ ↦ hloc ⟨hux, hxv⟩ ⟨hux.trans ht.1, ht.2⟩ ht.1⟩

end Monotonicity

end HigherToposTheory.OMinimal
