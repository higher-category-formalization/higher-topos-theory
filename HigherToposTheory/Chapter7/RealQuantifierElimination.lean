module

public import HigherToposTheory.Chapter7.RealSignTable
public import HigherToposTheory.Chapter7.OMinimalTypeSpaceDimension
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Tarski–Seidenberg quantifier elimination over `ℝ` and o-minimality of `(ℝ, +, *, -, 0, 1, ≤)`

Uses the univariate sign-table engine in `HigherToposTheory.Chapter7.RealSignTable` to prove:
1. `cohen_hormander`: for any list `L` of polynomials in `ℝ[x₀, …, x_{n-1}][y]` and any target
   sign table `τ`, the locus `{ x : Fin n → ℝ | evalSignTable x L = τ }` is semialgebraic.
2. `exists_qfPoly_projection` (**Tarski–Seidenberg Projection Theorem**): the projection of a
   semialgebraic set in `ℝ^{n+1}` onto `ℝ^n` is semialgebraic.
3. `realORingLang`: the ordered-ring first-order language `(0, 1, -, +, *, ≤)` on `ℝ`, with
   `definable_iff_isSemialgebraic`, `real_isOMinimalStructure`, and `real_hasUniformFrontierBound`.
-/

@[expose] public section

open Set Topology TopologicalSpace Polynomial MvPolynomial FirstOrder Language
open HigherToposTheory.OMinimal HigherToposTheory.UnaryOMinimalTransfer
open scoped FirstOrder Polynomial

namespace HigherToposTheory.RealSemialgebraic

/-! ### Section 1: Quantifier-free polynomial formulas and semialgebraic sets -/

/-- Quantifier-free polynomial formulas in `n` real variables. -/
inductive QFPoly : ℕ → Type
  | eq0 {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : QFPoly n
  | pos {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : QFPoly n
  | top {n : ℕ} : QFPoly n
  | neg {n : ℕ} (φ : QFPoly n) : QFPoly n
  | and {n : ℕ} (φ ψ : QFPoly n) : QFPoly n

/-- Realization of a quantifier-free polynomial formula at `x : Fin n → ℝ`. -/
@[simp]
noncomputable def QFPoly.eval : ∀ {n : ℕ}, QFPoly n → (Fin n → ℝ) → Prop
  | _, .eq0 p, x => MvPolynomial.eval x p = 0
  | _, .pos p, x => 0 < MvPolynomial.eval x p
  | _, .top, _ => True
  | _, .neg φ, x => ¬ φ.eval x
  | _, .and φ ψ, x => φ.eval x ∧ ψ.eval x

/-- A subset `S ⊆ ℝ^n` is **semialgebraic** if it is defined by a quantifier-free polynomial
formula over `ℝ`. -/
def IsSemialgebraic {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ φ : QFPoly n, ∀ x : Fin n → ℝ, x ∈ S ↔ φ.eval x

theorem isSemialgebraic_univ {n : ℕ} : IsSemialgebraic (Set.univ : Set (Fin n → ℝ)) :=
  ⟨.top, fun _ ↦ by simp⟩

theorem isSemialgebraic_empty {n : ℕ} : IsSemialgebraic (∅ : Set (Fin n → ℝ)) :=
  ⟨.neg .top, fun _ ↦ by simp⟩

theorem IsSemialgebraic.compl {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S) :
    IsSemialgebraic Sᶜ := by
  obtain ⟨φ, hφ⟩ := hS
  exact ⟨.neg φ, fun x ↦ by simpa using not_congr (hφ x)⟩

theorem IsSemialgebraic.inter {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hS : IsSemialgebraic S) (hT : IsSemialgebraic T) : IsSemialgebraic (S ∩ T) := by
  obtain ⟨φ, hφ⟩ := hS
  obtain ⟨ψ, hψ⟩ := hT
  exact ⟨.and φ ψ, fun x ↦ by simpa using and_congr (hφ x) (hψ x)⟩

theorem IsSemialgebraic.union {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hS : IsSemialgebraic S) (hT : IsSemialgebraic T) : IsSemialgebraic (S ∪ T) := by
  have h := (hS.compl.inter hT.compl).compl
  rwa [← Set.compl_union, compl_compl] at h

theorem isSemialgebraic_biUnion {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Set (Fin n → ℝ))
    (hF : ∀ i ∈ s, IsSemialgebraic (F i)) :
    IsSemialgebraic (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isSemialgebraic_empty
  | @insert a s ha ih =>
    have hEq : (⋃ i ∈ insert a s, F i) = F a ∪ ⋃ i ∈ s, F i := by
      ext x; simp
    rw [hEq]
    exact (hF a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

theorem isSemialgebraic_biInter {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Set (Fin n → ℝ))
    (hF : ∀ i ∈ s, IsSemialgebraic (F i)) :
    IsSemialgebraic (⋂ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isSemialgebraic_univ
  | @insert a s ha ih =>
    have hEq : (⋂ i ∈ insert a s, F i) = F a ∩ ⋂ i ∈ s, F i := by
      ext x; simp
    rw [hEq]
    exact (hF a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

theorem isSemialgebraic_eq0 {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsSemialgebraic { x : Fin n → ℝ | MvPolynomial.eval x p = 0 } :=
  ⟨.eq0 p, fun _ ↦ by simp⟩

theorem isSemialgebraic_pos {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsSemialgebraic { x : Fin n → ℝ | 0 < MvPolynomial.eval x p } :=
  ⟨.pos p, fun _ ↦ by simp⟩

theorem isSemialgebraic_realSign {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (s : RealSign) :
    IsSemialgebraic { x : Fin n → ℝ | realSign (MvPolynomial.eval x p) = s } := by
  cases s with
  | eq0 =>
    convert isSemialgebraic_eq0 p using 1
    ext x; exact realSign_eq_eq0
  | gt0 =>
    convert isSemialgebraic_pos p using 1
    ext x; exact realSign_eq_gt0
  | lt0 =>
    convert isSemialgebraic_pos (-p) using 1
    ext x
    simp only [Set.mem_ofPred_eq, realSign_eq_lt0, map_neg, neg_pos]

theorem isSemialgebraic_preimage_rename {n m : ℕ} (f : Fin n → Fin m)
    {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S) :
    IsSemialgebraic { y : Fin m → ℝ | y ∘ f ∈ S } := by
  obtain ⟨φ, hφ⟩ := hS
  have hren : ∀ {k : ℕ} (ψ : QFPoly k) (g : Fin k → Fin m),
      ∃ ψ' : QFPoly m, ∀ y : Fin m → ℝ, ψ.eval (y ∘ g) ↔ ψ'.eval y := by
    intro k ψ
    induction ψ with
    | eq0 p =>
      intro g
      refine ⟨.eq0 (MvPolynomial.rename g p), fun y ↦ ?_⟩
      simp [QFPoly.eval, MvPolynomial.eval_rename]
    | pos p =>
      intro g
      refine ⟨.pos (MvPolynomial.rename g p), fun y ↦ ?_⟩
      simp [QFPoly.eval, MvPolynomial.eval_rename]
    | top => intro _; exact ⟨.top, fun _ ↦ by simp⟩
    | neg ψ ih =>
      intro g
      obtain ⟨ψ', hψ'⟩ := ih g
      exact ⟨.neg ψ', fun y ↦ by simpa using not_congr (hψ' y)⟩
    | and ψ₁ ψ₂ ih₁ ih₂ =>
      intro g
      obtain ⟨ψ₁', h₁⟩ := ih₁ g
      obtain ⟨ψ₂', h₂⟩ := ih₂ g
      exact ⟨.and ψ₁' ψ₂', fun y ↦ by simpa using and_congr (h₁ y) (h₂ y)⟩
  obtain ⟨ψ', hψ'⟩ := hren φ f
  exact ⟨ψ', fun y ↦ (hφ (y ∘ f)).trans (hψ' y)⟩

/-! ### Section 2: Evaluating coefficient-polynomial lists and Cohen–Hörmander measure -/

/-- Evaluate the coefficients of a list `L` of polynomials in `(MvPolynomial (Fin n) ℝ)[X]` at
`x : Fin n → ℝ`. -/
noncomputable def evalList {n : ℕ} (x : Fin n → ℝ)
    (L : List (Polynomial (MvPolynomial (Fin n) ℝ))) : List ℝ[X] :=
  L.map (Polynomial.map (MvPolynomial.eval x))

theorem evalList_length {n : ℕ} (x : Fin n → ℝ)
    (L : List (Polynomial (MvPolynomial (Fin n) ℝ))) :
    (evalList x L).length = L.length := List.length_map _

/-- Sign table of `evalList x L`, reindexed by `Fin L.length`. -/
noncomputable def evalSignTable {n : ℕ} (x : Fin n → ℝ)
    (L : List (Polynomial (MvPolynomial (Fin n) ℝ))) : List (Fin L.length → RealSign) :=
  (signTable (evalList x L)).map fun σ i ↦ σ (Fin.cast (evalList_length x L).symm i)

theorem evalSignTable_length_le {n : ℕ} (x : Fin n → ℝ)
    (L : List (Polynomial (MvPolynomial (Fin n) ℝ))) :
    (evalSignTable x L).length ≤ 2 * (L.map Polynomial.natDegree).sum + 1 := by
  have hsum : ((evalList x L).map Polynomial.natDegree).sum ≤ (L.map Polynomial.natDegree).sum := by
    induction L with
    | nil => simp [evalList]
    | cons p ps ih =>
      simp only [evalList, List.map_cons, List.sum_cons] at ih ⊢
      exact Nat.add_le_add Polynomial.natDegree_map_le ih
  have h1 := signTable_length_le (evalList x L)
  simp only [evalSignTable, List.length_map]
  omega

/-- The finite type of all lists over a finite type `α` of length at most `B`. -/
private theorem finite_lists_length_le {α : Type*} [Fintype α] (B : ℕ) :
    { l : List α | l.length ≤ B }.Finite := by
  induction B with
  | zero =>
    have hEq : { l : List α | l.length ≤ 0 } = {[]} := by
      ext l; simp [List.length_eq_zero_iff]
    rw [hEq]; exact Set.finite_singleton []
  | succ B ih =>
    have hEq : { l : List α | l.length ≤ B + 1 } =
        {[]} ∪ ⋃ a : α, (List.cons a) '' { l : List α | l.length ≤ B } := by
      ext l
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
        Set.mem_image]
      cases l with
      | nil => simp
      | cons a l' =>
        simp only [List.length_cons, Nat.add_le_add_iff_right, reduceCtorEq, false_or,
          List.cons.injEq]
        exact ⟨fun h ↦ ⟨a, l', h, rfl, rfl⟩, fun ⟨_, _, h, _, h2⟩ ↦ h2 ▸ h⟩
    rw [hEq]
    exact (Set.finite_singleton []).union (Set.finite_iUnion fun _ ↦ ih.image _)

/-- Maximum degree of polynomials in `L`. -/
noncomputable def maxDeg {R : Type*} [Semiring R] (L : List (Polynomial R)) : ℕ :=
  L.foldr (fun p acc ↦ max p.natDegree acc) 0

/-- Number of polynomials in `L` achieving `maxDeg L`. -/
noncomputable def countMaxDeg {R : Type*} [Semiring R] (L : List (Polynomial R)) : ℕ :=
  (L.filter fun p ↦ decide (p.natDegree = maxDeg L)).length

/-- Sum of degrees of polynomials in `L` with degree strictly less than `maxDeg L`. -/
noncomputable def sumDegBelowMax {R : Type*} [Semiring R] (L : List (Polynomial R)) : ℕ :=
  ((L.filter fun p ↦ decide (p.natDegree < maxDeg L)).map Polynomial.natDegree).sum

private theorem le_maxDeg_of_mem {R : Type*} [Semiring R] {L : List (Polynomial R)}
    {p : Polynomial R} (hp : p ∈ L) : p.natDegree ≤ maxDeg L := by
  induction L with
  | nil => exact absurd hp List.not_mem_nil
  | cons q qs ih =>
    simp only [maxDeg, List.foldr_cons]
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

private theorem maxDeg_le_iff {R : Type*} [Semiring R] {L : List (Polynomial R)} {d : ℕ} :
    maxDeg L ≤ d ↔ ∀ p ∈ L, p.natDegree ≤ d := by
  constructor
  · intro h p hp; exact (le_maxDeg_of_mem hp).trans h
  · intro h
    induction L with
    | nil => simp [maxDeg]
    | cons q qs ih =>
      simp only [maxDeg, List.foldr_cons]
      exact max_le (h q List.mem_cons_self) (ih fun p hp ↦ h p (List.mem_cons_of_mem _ hp))

private theorem exists_mem_maxDeg {R : Type*} [Semiring R] {L : List (Polynomial R)}
    (hpos : 1 ≤ maxDeg L) : ∃ i : Fin L.length, (L.get i).natDegree = maxDeg L := by
  induction L with
  | nil => simp [maxDeg] at hpos
  | cons q qs ih =>
    have hcons : maxDeg (q :: qs) = max q.natDegree (maxDeg qs) := rfl
    rw [hcons] at hpos ⊢
    by_cases hge : maxDeg qs ≤ q.natDegree
    · refine ⟨0, ?_⟩
      simp [max_eq_left hge]
    · push Not at hge
      have hpos' : 1 ≤ maxDeg qs := by omega
      obtain ⟨j, hj⟩ := ih hpos'
      refine ⟨j.succ, ?_⟩
      simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ, max_eq_right hge.le]
      exact hj

/-- Mapping a polynomial whose leading coefficient vanishes at `x` equals mapping its `eraseLead`. -/
private theorem map_eq_map_eraseLead {n : ℕ} {x : Fin n → ℝ}
    {p : Polynomial (MvPolynomial (Fin n) ℝ)}
    (h0 : MvPolynomial.eval x p.leadingCoeff = 0) :
    p.map (MvPolynomial.eval x) = p.eraseLead.map (MvPolynomial.eval x) := by
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.eraseLead_coeff]
  split_ifs with hk
  · subst hk
    rw [map_zero]
    exact h0
  · rfl

/-- When `eval x p.leadingCoeff ≠ 0`, mapping `p` preserves `natDegree` and `leadingCoeff`. -/
private theorem map_natDegree_eq_of_leadingCoeff_ne_zero {n : ℕ} {x : Fin n → ℝ}
    {p : Polynomial (MvPolynomial (Fin n) ℝ)}
    (hne : MvPolynomial.eval x p.leadingCoeff ≠ 0) :
    (p.map (MvPolynomial.eval x)).natDegree = p.natDegree ∧
    (p.map (MvPolynomial.eval x)).leadingCoeff = MvPolynomial.eval x p.leadingCoeff := by
  have hdeg : (p.map (MvPolynomial.eval x)).natDegree = p.natDegree :=
    le_antisymm Polynomial.natDegree_map_le
      (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hne))
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_map, Polynomial.leadingCoeff]

/-- Helper: replacing `p₀ :: rest` by its Cohen–Hörmander reduced list strictly reduces
`(maxDeg, countMaxDeg)` whenever `p₀.natDegree = maxDeg (p₀ :: rest) ≥ 1`. -/
private noncomputable def reducedList {R : Type*} [CommRing R] [DecidableEq (Polynomial R)]
    (p₀ : Polynomial R) (rest : List (Polynomial R)) : List (Polynomial R) :=
  p₀.derivative ::
    (pseudoModWithExp p₀ p₀.derivative).1 ::
    (rest ++
      rest.map fun q ↦ if q = 0 then 0 else (pseudoModWithExp p₀ q).1)

private theorem reducedList_measure_lt {n : ℕ}
    [DecidableEq (Polynomial (MvPolynomial (Fin n) ℝ))]
    (p₀ : Polynomial (MvPolynomial (Fin n) ℝ)) (rest : List (Polynomial (MvPolynomial (Fin n) ℝ)))
    (hp₀_max : p₀.natDegree = maxDeg (p₀ :: rest)) (hpos : 1 ≤ p₀.natDegree) :
    maxDeg (reducedList p₀ rest) < maxDeg (p₀ :: rest) ∨
    (maxDeg (reducedList p₀ rest) = maxDeg (p₀ :: rest) ∧
     countMaxDeg (reducedList p₀ rest) < countMaxDeg (p₀ :: rest)) := by
  set d := maxDeg (p₀ :: rest)
  have hderiv_lt : p₀.derivative.natDegree < d := by
    have := Polynomial.natDegree_derivative_le (p := p₀)
    omega
  have hrem_d_lt : (pseudoModWithExp p₀ p₀.derivative).1.natDegree < d := by
    by_cases hd0 : p₀.derivative = 0
    · exfalso
      have h1 : p₀.derivative.coeff (p₀.natDegree - 1) =
          (p₀.natDegree : MvPolynomial (Fin n) ℝ) * p₀.leadingCoeff := by
        rw [Polynomial.coeff_derivative]
        have h2 : p₀.natDegree - 1 + 1 = p₀.natDegree := by omega
        rw [h2, ← Polynomial.leadingCoeff, mul_comm, ← Nat.cast_add_one, h2]
      rw [hd0, Polynomial.coeff_zero] at h1
      have hp₀_nz : p₀ ≠ 0 := fun h ↦ by simp [h] at hpos
      have hlc_nz : p₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp₀_nz
      have hn_nz : (p₀.natDegree : MvPolynomial (Fin n) ℝ) ≠ 0 := fun h0 ↦ by
        have hv := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ (0 : ℝ))) h0
        simp only [map_natCast, map_zero, Nat.cast_eq_zero] at hv
        omega
      exact mul_ne_zero hn_nz hlc_nz h1.symm
    · rcases (pseudoModWithExp_spec p₀ p₀.derivative hd0).1 with h0 | hlt
      · rw [h0, Polynomial.natDegree_zero]; omega
      · exact hlt.trans hderiv_lt
  have hrem_q_lt : ∀ q ∈ rest, (if q = 0 then (0 : Polynomial (MvPolynomial (Fin n) ℝ)) else
      (pseudoModWithExp p₀ q).1).natDegree < d := by
    intro q hq
    split_ifs with hq0
    · rw [Polynomial.natDegree_zero]; omega
    · have hqle : q.natDegree ≤ d := le_maxDeg_of_mem (List.mem_cons_of_mem _ hq)
      rcases (pseudoModWithExp_spec p₀ q hq0).1 with h0 | hlt
      · rw [h0, Polynomial.natDegree_zero]; omega
      · exact lt_of_lt_of_le hlt hqle
  have hle_d : maxDeg (reducedList p₀ rest) ≤ d := by
    rw [maxDeg_le_iff]
    intro r hr
    simp only [reducedList, List.mem_cons, List.mem_append, List.mem_map] at hr
    rcases hr with rfl | rfl | hr | ⟨q, hq, rfl⟩
    · exact hderiv_lt.le
    · exact hrem_d_lt.le
    · exact le_maxDeg_of_mem (List.mem_cons_of_mem _ hr)
    · exact (hrem_q_lt q hq).le
  rcases lt_or_eq_of_le hle_d with hlt | heq
  · exact Or.inl hlt
  · right
    refine ⟨heq, ?_⟩
    dsimp only [countMaxDeg]
    rw [heq]
    set P : Polynomial (MvPolynomial (Fin n) ℝ) → Bool := fun p ↦ decide (p.natDegree = d)
    have hP_d : P p₀.derivative = false := decide_eq_false (Nat.ne_of_lt hderiv_lt)
    have hP_rd : P (pseudoModWithExp p₀ p₀.derivative).1 = false :=
      decide_eq_false (Nat.ne_of_lt hrem_d_lt)
    have hP_p0 : P p₀ = true := decide_eq_true hp₀_max
    have hmap_empty : (rest.map fun q ↦ if q = 0 then (0 : Polynomial (MvPolynomial (Fin n) ℝ)) else
        (pseudoModWithExp p₀ q).1).filter P = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr
      rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
      simp [P, Nat.ne_of_lt (hrem_q_lt q hq)]
    dsimp only [reducedList]
    rw [List.filter_cons, List.filter_cons, List.filter_append, hP_d, hP_rd, hmap_empty,
      List.append_nil, List.filter_cons, hP_p0]
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
    exact Nat.lt_succ_self _

/-- Filtering `List.finRange l.length` by `P (l[k])` and mapping `l[k]` recovers `l.filter P`. -/
private theorem map_filter_finRange {α : Type*} (l : List α) (P : α → Bool) :
    ((List.finRange l.length).filter fun k ↦ P (l[k.1]'k.2)).map (fun k ↦ l[k.1]'k.2) =
      l.filter P := by
  induction l with
  | nil => rfl
  | cons a l' ih =>
    simp only [List.length_cons, List.finRange_succ, List.filter_cons, Fin.val_zero,
      List.getElem_cons_zero]
    have htail : (((List.finRange l'.length).map Fin.succ).filter
        (fun k : Fin (l'.length + 1) ↦ P ((a :: l')[k.1]'k.2))).map
        (fun k : Fin (l'.length + 1) ↦ (a :: l')[k.1]'k.2) =
        ((List.finRange l'.length).filter fun k ↦ P (l'[k.1]'k.2)).map
        (fun k ↦ l'[k.1]'k.2) := by
      rw [List.filter_map, List.map_map]; rfl
    by_cases hPa : P a = true <;> simp [hPa, htail, ih]

/-- Length of `l.filter P` equals the length of `(List.finRange l.length).filter (fun i ↦ P (l.get i))`. -/
private theorem length_filter_eq_finRange {α : Type*} (l : List α) (P : α → Bool) :
    (l.filter P).length = ((List.finRange l.length).filter fun i ↦ P (l.get i)).length := by
  rw [← map_filter_finRange l P, List.length_map]
  rfl

/-- Sum of degrees below `d` in a polynomial list equals the `Finset` sum over `Fin l.length`. -/
private theorem sum_filter_natDegree_eq_sum {R : Type*} [Semiring R] (d : ℕ)
    (l : List (Polynomial R)) :
    ((l.filter fun p ↦ decide (p.natDegree < d)).map Polynomial.natDegree).sum =
      ∑ i : Fin l.length, if (l.get i).natDegree < d then (l.get i).natDegree else 0 := by
  induction l with
  | nil => simp
  | cons a l' ih =>
    rw [List.filter_cons]
    have hsum : (∑ i : Fin (a :: l').length,
        if ((a :: l').get i).natDegree < d then ((a :: l').get i).natDegree else 0) =
        (if a.natDegree < d then a.natDegree else 0) +
        ∑ i : Fin l'.length, if (l'.get i).natDegree < d then (l'.get i).natDegree else 0 := by
      change (∑ i : Fin (l'.length + 1),
        if ((a :: l').get i).natDegree < d then ((a :: l').get i).natDegree else 0) = _
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsum, ← ih]
    by_cases ha : a.natDegree < d <;> simp [ha]

/-- Extract the sign table of a sublist `sub` from the sign table of a larger list `big` via
`compressTable`: if two evaluations `big_f, big_g` have matching sign tables and matching
zero/nonzero patterns on `sub`, then `signTable sub_f` matches `signTable sub_g` AND their
corresponding sorted roots of `sub` match! -/
private theorem signTable_sublist_eq_of_big_eq
    {big_f big_g : List ℝ[X]} (hlen_big : big_f.length = big_g.length)
    (htbl_big : signTable big_f =
      (signTable big_g).map fun σ i ↦ σ (Fin.cast (by simp [hlen_big]) i))
    {sub_f sub_g : List ℝ[X]} (hlen_sub : sub_f.length = sub_g.length)
    (idx : Fin sub_f.length → Fin big_f.length)
    (hidx_f : ∀ i, sub_f.get i = big_f.get (idx i))
    (hidx_g : ∀ i, sub_g.get (Fin.cast hlen_sub i) =
      big_g.get (Fin.cast hlen_big (idx i)))
    (hnz_sub : ∀ i : Fin sub_f.length,
      sub_f.get i ≠ 0 ↔ sub_g.get (Fin.cast hlen_sub i) ≠ 0) :
    signTable sub_f =
      (signTable sub_g).map (fun σ i ↦ σ (Fin.cast hlen_sub i)) ∧
    ∃ (e : Fin (sortedList (allRoots sub_f)).length → Fin (sortedList (allRoots big_f)).length),
      ∀ (j : Fin (sortedList (allRoots sub_f)).length)
        (hjg : j.1 < (sortedList (allRoots sub_g)).length)
        (hebg : (e j).1 < (sortedList (allRoots big_g)).length),
        (sortedList (allRoots sub_f))[j.1]'j.2 =
          (sortedList (allRoots big_f))[(e j).1]'(e j).2 ∧
        (sortedList (allRoots sub_g))[j.1]'hjg =
          (sortedList (allRoots big_g))[(e j).1]'hebg := by
  classical
  have hsub_f : allRoots sub_f ⊆ allRoots big_f := by
    intro r hr
    obtain ⟨q, hq, hqnz, hqr⟩ := mem_allRoots_iff.mp hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
    rw [hidx_f i] at hqnz hqr
    exact mem_allRoots_iff.mpr ⟨big_f.get (idx i), List.get_mem _ _, hqnz, hqr⟩
  have hsub_g : allRoots sub_g ⊆ allRoots big_g := by
    intro r hr
    obtain ⟨q, hq, hqnz, hqr⟩ := mem_allRoots_iff.mp hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
    let i' : Fin sub_f.length := Fin.cast hlen_sub.symm i
    have hi : i = Fin.cast hlen_sub i' := by ext; rfl
    rw [hi, hidx_g i'] at hqnz hqr
    exact mem_allRoots_iff.mpr ⟨big_g.get (Fin.cast hlen_big (idx i')), List.get_mem _ _, hqnz, hqr⟩
  -- Project `signTableAt` by restricting each column along `idx`!
  have hproj_mk : ∀ (fs : List ℝ[X]) (gs : List ℝ[X]) (ι : Fin fs.length → Fin gs.length)
      (_h : ∀ i, fs.get i = gs.get (ι i)) (pts : List ℝ) (lo : Option ℝ),
      mkSignTable fs pts lo = (mkSignTable gs pts lo).map (fun σ i ↦ σ (ι i)) := by
    intro fs gs ι h pts
    induction pts with
    | nil =>
      intro lo
      simp only [mkSignTable, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      funext i; dsimp only [evalSigns]; rw [h i]
    | cons x xs ih =>
      intro lo
      simp only [mkSignTable, List.map_cons, List.cons.injEq, ih (some x), and_true]
      exact ⟨funext fun i ↦ by dsimp only [evalSigns]; rw [h i],
             funext fun i ↦ by dsimp only [evalSigns]; rw [h i]⟩
  have hAt_f : signTableAt (allRoots big_f) sub_f =
      (signTable big_f).map (fun σ i ↦ σ (idx i)) :=
    hproj_mk sub_f big_f idx hidx_f (sortedList (allRoots big_f)) none
  have hAt_g : signTableAt (allRoots big_g) sub_g =
      (signTable big_g).map (fun σ i ↦ σ (Fin.cast hlen_big (idx (Fin.cast hlen_sub.symm i)))) :=
    hproj_mk sub_g big_g (fun i ↦ Fin.cast hlen_big (idx (Fin.cast hlen_sub.symm i)))
      (fun i ↦ by simpa using hidx_g (Fin.cast hlen_sub.symm i)) (sortedList (allRoots big_g)) none
  have hAt_eq : signTableAt (allRoots big_f) sub_f =
      (signTableAt (allRoots big_g) sub_g).map (fun σ i ↦ σ (Fin.cast hlen_sub i)) := by
    rw [hAt_f, hAt_g, htbl_big, List.map_map, List.map_map]
    congr 1
  -- Part 1: Compress both sides via `compressTable_signTableAt`!
  have hpart1 : signTable sub_f =
      (signTable sub_g).map (fun σ i ↦ σ (Fin.cast hlen_sub i)) := by
    rw [← compressTable_signTableAt hsub_f, ← compressTable_signTableAt hsub_g, hAt_eq]
    have hcomp_map : ∀ L : List (Fin sub_g.length → RealSign),
        compressTable (fun i : Fin sub_f.length ↦ decide (sub_f.get i ≠ 0))
          (L.map fun σ i ↦ σ (Fin.cast hlen_sub i)) =
        (compressTable (fun i : Fin sub_g.length ↦ decide (sub_g.get i ≠ 0)) L).map
          (fun σ i ↦ σ (Fin.cast hlen_sub i)) := by
      intro L
      induction hlen_l : L.length using Nat.strong_induction_on generalizing L with
      | ind n ih =>
        cases L with
        | nil => rfl
        | cons c₀ l' =>
          cases l' with
          | nil => rfl
          | cons p rest =>
            have ih' := ih rest.length (by simp [← hlen_l]) rest rfl
            simp only [List.map_cons, compressTable]
            have hiff : (∃ i : Fin sub_f.length, decide (sub_f.get i ≠ 0) = true ∧
                p (Fin.cast hlen_sub i) = .eq0) ↔
                (∃ i : Fin sub_g.length, decide (sub_g.get i ≠ 0) = true ∧ p i = .eq0) := by
              constructor
              · rintro ⟨i, hi1, hi2⟩
                exact ⟨Fin.cast hlen_sub i, decide_eq_true ((hnz_sub i).mp (of_decide_eq_true hi1)), hi2⟩
              · rintro ⟨i, hi1, hi2⟩
                let i' : Fin sub_f.length := Fin.cast hlen_sub.symm i
                have hi : i = Fin.cast hlen_sub i' := by ext; rfl
                exact ⟨i', decide_eq_true ((hnz_sub i').mpr (hi ▸ of_decide_eq_true hi1)),
                  by simpa [i'] using hi2⟩
            by_cases hex : ∃ i : Fin sub_g.length, decide (sub_g.get i ≠ 0) = true ∧ p i = .eq0
            · rw [ite_eq_left (hiff.mpr hex), ite_eq_left hex, List.map_cons, List.map_cons, ih']
            · rw [ite_eq_right (fun h ↦ hex (hiff.mp h)), ite_eq_right hex, ih']
    exact hcomp_map (signTableAt (allRoots big_g) sub_g)
  refine ⟨hpart1, ?_⟩
  -- Part 2: Every root in `sortedList (allRoots sub_f)` is a filtered element of `sortedList (allRoots big_f)`
  -- at the exact same index as `sortedList (allRoots sub_g)` inside `sortedList (allRoots big_g)`!
  have hlen_big_pts : (sortedList (allRoots big_f)).length = (sortedList (allRoots big_g)).length := by
    have h := congrArg List.length htbl_big
    simp only [signTable_length, List.length_map, sortedList_length] at h ⊢; omega
  -- Helper: odd entries of `mkSignTable` are evaluations at `pts[k]`!
  have hget_odd : ∀ (fs : List ℝ[X]) (pts : List ℝ) (lo : Option ℝ) (k : ℕ) (hk : k < pts.length),
      (mkSignTable fs pts lo)[2 * k + 1]'(by rw [mkSignTable_length]; omega) =
        evalSigns fs (pts[k]'hk) := by
    intro fs pts
    induction pts with
    | nil => intro _ k hk; exact (Nat.not_lt_zero k hk).elim
    | cons x xs ih =>
      intro lo k hk
      cases k with
      | zero => rfl
      | succ k' =>
        simp only [mkSignTable, show 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 from by omega,
          List.getElem_cons_succ]
        exact ih (some x) k' (Nat.lt_of_succ_lt_succ hk)
  -- Membership of the `k`-th root of `big_f` in `allRoots sub_f` matches `big_g` in `allRoots sub_g`!
  have hmem_match : ∀ (k : ℕ) (hkf : k < (sortedList (allRoots big_f)).length)
      (hkg : k < (sortedList (allRoots big_g)).length),
      ((sortedList (allRoots big_f))[k]'hkf ∈ allRoots sub_f) ↔
      ((sortedList (allRoots big_g))[k]'hkg ∈ allRoots sub_g) := by
    intro k hkf hkg
    have hcol := congrArg (fun L ↦ L[2 * k + 1]?) htbl_big
    have h1 : (signTable big_f)[2 * k + 1]? =
        some (evalSigns big_f ((sortedList (allRoots big_f))[k]'hkf)) := by
      rw [List.getElem?_eq_getElem (by rw [signTable_length, ← sortedList_length]; omega)]
      congr 1; exact hget_odd big_f (sortedList (allRoots big_f)) none k hkf
    have h2 : ((signTable big_g).map fun σ i ↦ σ (Fin.cast hlen_big i))[2 * k + 1]? =
        some (fun i ↦ evalSigns big_g ((sortedList (allRoots big_g))[k]'hkg)
          (Fin.cast hlen_big i)) := by
      rw [List.getElem?_map,
        List.getElem?_eq_getElem (by rw [signTable_length, ← sortedList_length]; omega)]
      simp only [Option.map_some, Option.some.injEq]
      funext i; exact congrFun (hget_odd big_g (sortedList (allRoots big_g)) none k hkg) (Fin.cast hlen_big i)
    rw [h1, h2, Option.some.injEq] at hcol
    constructor
    · intro h
      obtain ⟨q, hq, hqnz, hqr⟩ := mem_allRoots_iff.mp h
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
      have h0 : evalSigns big_f ((sortedList (allRoots big_f))[k]'hkf) (idx i) = .eq0 := by
        dsimp only [evalSigns]; rw [← hidx_f i, realSign_eq_eq0]; exact hqr
      have h0' := congrFun hcol (idx i)
      rw [h0] at h0'
      have hqr' : (sub_g.get (Fin.cast hlen_sub i)).eval ((sortedList (allRoots big_g))[k]'hkg) = 0 := by
        rw [hidx_g i]
        exact realSign_eq_eq0.mp h0'.symm
      exact mem_allRoots_iff.mpr ⟨sub_g.get (Fin.cast hlen_sub i), List.get_mem _ _,
        (hnz_sub i).mp hqnz, hqr'⟩
    · intro h
      obtain ⟨q, hq, hqnz, hqr⟩ := mem_allRoots_iff.mp h
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
      let i' : Fin sub_f.length := Fin.cast hlen_sub.symm i
      have hi : i = Fin.cast hlen_sub i' := by ext; rfl
      have h0' : evalSigns big_g ((sortedList (allRoots big_g))[k]'hkg)
          (Fin.cast hlen_big (idx i')) = .eq0 := by
        dsimp only [evalSigns]; rw [← hidx_g i', ← hi, realSign_eq_eq0]; exact hqr
      have h0 := congrFun hcol (idx i')
      rw [h0'] at h0
      have hqr' : (sub_f.get i').eval ((sortedList (allRoots big_f))[k]'hkf) = 0 := by
        rw [hidx_f i']
        exact realSign_eq_eq0.mp h0
      exact mem_allRoots_iff.mpr ⟨sub_f.get i', List.get_mem _ _,
        (hnz_sub i').mpr (hi ▸ hqnz), hqr'⟩
  -- Build the matching index list `idxs : List (Fin (sortedList (allRoots big_f)).length)`!
  let idxs := (List.finRange (sortedList (allRoots big_f)).length).filter fun k ↦
    decide ((sortedList (allRoots big_f))[k.1]'k.2 ∈ allRoots sub_f)
  have hmap_f : idxs.map (fun k ↦ (sortedList (allRoots big_f))[k.1]'k.2) =
      sortedList (allRoots sub_f) := by
    rw [map_filter_finRange (sortedList (allRoots big_f)) (fun x ↦ decide (x ∈ allRoots sub_f))]
    apply list_eq_of_perm_pairwise_lt
    · refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun x ↦ ?_
      · exact ((sortedList_pairwise _).filter _).imp ne_of_lt
      · exact (sortedList_pairwise _).imp ne_of_lt
      · simp only [List.mem_filter, mem_sortedList_iff, decide_eq_true_eq, and_iff_right_iff_imp]
        exact fun hx ↦ hsub_f hx
    · exact (sortedList_pairwise _).filter _
    · exact sortedList_pairwise _
  have hmap_g : idxs.map (fun k ↦ (sortedList (allRoots big_g))[k.1]'(hlen_big_pts ▸ k.2)) =
      sortedList (allRoots sub_g) := by
    have hidxs_g : idxs.map (Fin.cast hlen_big_pts) =
        (List.finRange (sortedList (allRoots big_g)).length).filter fun k ↦
          decide ((sortedList (allRoots big_g))[k.1]'k.2 ∈ allRoots sub_g) := by
      have hfr : (List.finRange (sortedList (allRoots big_f)).length).map (Fin.cast hlen_big_pts) =
          List.finRange (sortedList (allRoots big_g)).length := by
        apply List.ext_getElem (by simp [hlen_big_pts])
        intro i h1 h2; ext; simp
      rw [← hfr, List.filter_map]
      congr 1
      apply List.filter_congr
      intro k _
      simp only [Function.comp_apply, Fin.val_cast, decide_eq_decide]
      exact hmem_match k.1 k.2 (hlen_big_pts ▸ k.2)
    have h1 : idxs.map (fun k ↦ (sortedList (allRoots big_g))[k.1]'(hlen_big_pts ▸ k.2)) =
        (idxs.map (Fin.cast hlen_big_pts)).map (fun k ↦ (sortedList (allRoots big_g))[k.1]'k.2) := by
      rw [List.map_map]; rfl
    rw [h1, hidxs_g,
      map_filter_finRange (sortedList (allRoots big_g)) (fun x ↦ decide (x ∈ allRoots sub_g))]
    apply list_eq_of_perm_pairwise_lt
    · refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun x ↦ ?_
      · exact ((sortedList_pairwise _).filter _).imp ne_of_lt
      · exact (sortedList_pairwise _).imp ne_of_lt
      · simp only [List.mem_filter, mem_sortedList_iff, decide_eq_true_eq, and_iff_right_iff_imp]
        exact fun hx ↦ hsub_g hx
    · exact (sortedList_pairwise _).filter _
    · exact sortedList_pairwise _
  have hlen_idxs : idxs.length = (sortedList (allRoots sub_f)).length := by
    rw [← hmap_f, List.length_map]
  refine ⟨fun j ↦ idxs[j.1]'(hlen_idxs.symm ▸ j.2), fun j hjg hebg ↦ ?_⟩
  constructor
  · have h := congrArg (fun l ↦ l[j.1]?) hmap_f
    rw [List.getElem?_map, List.getElem?_eq_getElem (hlen_idxs.symm ▸ j.2),
      List.getElem?_eq_getElem j.2] at h
    exact (Option.some.inj h).symm
  · have h := congrArg (fun l ↦ l[j.1]?) hmap_g
    rw [List.getElem?_map, List.getElem?_eq_getElem (hlen_idxs.symm ▸ j.2),
      List.getElem?_eq_getElem hjg] at h
    exact (Option.some.inj h).symm

/-! ### Section 3: Cohen–Hörmander Sign-Table Theorem -/

/-- **Cohen–Hörmander Sign-Table Theorem:**
For any list `L` of polynomials in `ℝ[x₀, …, x_{n-1}][y]` and any target sign table `τ`, the locus
`{ x : Fin n → ℝ | evalSignTable x L = τ }` is semialgebraic. -/
theorem cohen_hormander {n : ℕ} :
    ∀ (L : List (Polynomial (MvPolynomial (Fin n) ℝ))) (τ : List (Fin L.length → RealSign)),
      IsSemialgebraic { x : Fin n → ℝ | evalSignTable x L = τ } := by
  classical
  -- Three-level nested strong induction on `(maxDeg L, countMaxDeg L, sumDegBelowMax L)`.
  have hind : ∀ (d : ℕ) (c : ℕ) (s : ℕ)
      (L : List (Polynomial (MvPolynomial (Fin n) ℝ))),
      maxDeg L ≤ d →
      (maxDeg L = d → countMaxDeg L ≤ c) →
      (maxDeg L = d → countMaxDeg L = c → sumDegBelowMax L ≤ s) →
      ∀ τ : List (Fin L.length → RealSign),
        IsSemialgebraic { x : Fin n → ℝ | evalSignTable x L = τ } := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih_d =>
      intro c
      induction c using Nat.strong_induction_on with
      | ind c ih_c =>
        intro s
        induction s using Nat.strong_induction_on with
        | ind s ih_s =>
          intro L hd hc hs τ
          by_cases hd0 : maxDeg L = 0
          · -- Base case: every polynomial in `L` is constant (`natDegree = 0`).
            have hconst : ∀ p ∈ L, p = Polynomial.C (p.coeff 0) := fun p hp ↦
              Polynomial.eq_C_of_natDegree_eq_zero
                (Nat.eq_zero_of_le_zero (hd0 ▸ le_maxDeg_of_mem hp))
            have htbl_const : ∀ x : Fin n → ℝ,
                evalSignTable x L =
                  [fun i : Fin L.length ↦ realSign (MvPolynomial.eval x ((L.get i).coeff 0))] := by
              intro x
              have hroots : allRoots (evalList x L) = ∅ := by
                apply Finset.eq_empty_iff_forall_notMem.mpr
                intro r hr
                obtain ⟨q, hq, hqnz, hqr⟩ := mem_allRoots_iff.mp hr
                rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
                rw [hconst p hp, Polynomial.map_C] at hqnz hqr
                rw [Polynomial.eval_C] at hqr
                exact hqnz (by rw [hqr, map_zero])
              have hs0 : sortedList (allRoots (evalList x L)) = [] := by
                rw [← List.length_eq_zero_iff, sortedList_length, hroots, Finset.card_empty]
              rw [evalSignTable, signTable, signTableAt, hs0]
              simp only [mkSignTable, List.map_cons, List.map_nil, List.cons.injEq, and_true]
              funext i
              have hget_i : (evalList x L).get (Fin.cast (evalList_length x L).symm i) =
                  (L.get i).map (MvPolynomial.eval x) := by
                simp only [evalList, List.get_eq_getElem, List.getElem_map]; rfl
              dsimp only [evalSigns]
              rw [hget_i, hconst (L.get i) (List.get_mem _ _)]
              simp
            cases τ with
            | nil =>
              convert isSemialgebraic_empty (n := n) using 1
              ext x; simp [htbl_const x]
            | cons σ tail =>
              cases tail with
              | cons _ _ =>
                convert isSemialgebraic_empty (n := n) using 1
                ext x; simp [htbl_const x]
              | nil =>
                have hEq : { x : Fin n → ℝ | evalSignTable x L = [σ] } =
                    ⋂ i ∈ (Finset.univ : Finset (Fin L.length)),
                      { x : Fin n → ℝ | realSign (MvPolynomial.eval x ((L.get i).coeff 0)) = σ i } := by
                  ext x
                  simp only [Set.mem_ofPred_eq, htbl_const x, List.cons.injEq, and_true,
                    Set.mem_iInter, Finset.mem_univ, true_imp_iff, funext_iff]
                rw [hEq]
                exact isSemialgebraic_biInter _ _ fun i _ ↦ isSemialgebraic_realSign _ _
          · -- Inductive case: `1 ≤ maxDeg L`.
            have hmax_pos : 1 ≤ maxDeg L := Nat.pos_of_ne_zero hd0
            -- Split over the subset `S ⊆ Fin L.length` of polynomials with `natDegree ≥ 1`
            -- whose leading coefficient vanishes at `x`.
            let degPos : Finset (Fin L.length) := Finset.univ.filter fun i ↦ 1 ≤ (L.get i).natDegree
            let E (S : Finset (Fin L.length)) : Set (Fin n → ℝ) :=
              ⋂ i ∈ degPos,
                if i ∈ S then { x | MvPolynomial.eval x (L.get i).leadingCoeff = 0 }
                else { x | MvPolynomial.eval x (L.get i).leadingCoeff ≠ 0 }
            have hE_sa : ∀ S : Finset (Fin L.length), IsSemialgebraic (E S) := fun S ↦
              isSemialgebraic_biInter degPos _ fun i _ ↦ by
                split_ifs
                · exact isSemialgebraic_eq0 _
                · exact (isSemialgebraic_eq0 _).compl
            have hE_cover : ∀ x : Fin n → ℝ, ∃ S ∈ degPos.powerset, x ∈ E S := by
              intro x
              let S := degPos.filter fun i ↦ MvPolynomial.eval x (L.get i).leadingCoeff = 0
              refine ⟨S, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
              simp only [E, Set.mem_iInter]
              intro i hi
              split_ifs with h
              · exact (Finset.mem_filter.mp h).2
              · intro h0; exact h (Finset.mem_filter.mpr ⟨hi, h0⟩)
            have hdecomp : { x : Fin n → ℝ | evalSignTable x L = τ } =
                ⋃ S ∈ degPos.powerset, (E S ∩ { x : Fin n → ℝ | evalSignTable x L = τ }) := by
              ext x
              simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
              exact ⟨fun h ↦ let ⟨S, hS, hxS⟩ := hE_cover x; ⟨S, hS, hxS, h⟩,
                fun ⟨_, _, _, h⟩ ↦ h⟩
            rw [hdecomp]
            refine isSemialgebraic_biUnion _ _ fun S hS_pow ↦ ?_
            have hS_sub : S ⊆ degPos := Finset.mem_powerset.mp hS_pow
            by_cases hS_ne : S.Nonempty
            · -- Case 1: `S ≠ ∅` — replace every `i ∈ S` by `eraseLead`!
              let L' : List (Polynomial (MvPolynomial (Fin n) ℝ)) :=
                List.ofFn fun i : Fin L.length ↦
                  if i ∈ S then (L.get i).eraseLead else L.get i
              have hlen' : L'.length = L.length := by simp [L']
              have hget' : ∀ i : Fin L.length,
                  L'.get (Fin.cast hlen'.symm i) =
                    if i ∈ S then (L.get i).eraseLead else L.get i := by
                intro i; simp [L']
              -- For `x ∈ E S`, `evalList x L' = evalList x L`.
              have heval_eq : ∀ x ∈ E S, evalList x L' = evalList x L := by
                intro x hx
                apply List.ext_getElem (by simp [evalList, hlen'])
                intro k hk1 hk2
                simp only [evalList, List.getElem_map]
                have hgetk : L'[k]' (by simp [evalList] at hk1; exact hk1) =
                    if (⟨k, by simp [evalList] at hk2; exact hk2⟩ : Fin L.length) ∈ S then
                      (L.get ⟨k, by simp [evalList] at hk2; exact hk2⟩).eraseLead
                    else L.get ⟨k, by simp [evalList] at hk2; exact hk2⟩ := by
                  simp [L']
                rw [hgetk]
                split_ifs with hmem
                · have hi_dp : (⟨k, by simp [evalList] at hk2; exact hk2⟩ : Fin L.length) ∈ degPos :=
                    hS_sub hmem
                  have hx_i := Set.mem_iInter₂.mp hx _ hi_dp
                  rw [ite_eq_left hmem] at hx_i
                  exact (map_eq_map_eraseLead hx_i).symm
                · rfl
              have htbl_eq : ∀ x ∈ E S,
                  evalSignTable x L =
                    (evalSignTable x L').map (fun σ i ↦ σ (Fin.cast hlen'.symm i)) := by
                intro x hx
                simp only [evalSignTable, List.map_map]
                have hst_eq : ∀ (a b : List ℝ[X]) (h : a = b),
                    signTable a = (signTable b).map
                      (fun σ i ↦ σ (Fin.cast (congrArg List.length h) i)) := by
                  rintro a _ rfl; simp
                rw [hst_eq _ _ (heval_eq x hx).symm, List.map_map]
                rfl
              -- Verify `L'` has strictly smaller `(maxDeg, countMaxDeg, sumDegBelowMax)`!
              have hdeg_le_i : ∀ i : Fin L.length,
                  (L'.get (Fin.cast hlen'.symm i)).natDegree ≤ (L.get i).natDegree := by
                intro i; rw [hget' i]; split_ifs
                · exact (Polynomial.eraseLead_natDegree_le _).trans (Nat.sub_le _ _)
                · exact le_rfl
              have hdeg_lt_S : ∀ i ∈ S,
                  (L'.get (Fin.cast hlen'.symm i)).natDegree < (L.get i).natDegree := by
                intro i hi
                rw [hget' i, ite_eq_left hi]
                have h1 : 1 ≤ (L.get i).natDegree := (Finset.mem_filter.mp (hS_sub hi)).2
                exact Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero (L.get i) |>.elim
                  id (fun h0 ↦ by rw [h0, Polynomial.natDegree_zero]; omega)
              have hmax_le : maxDeg L' ≤ maxDeg L := by
                rw [maxDeg_le_iff]
                intro p hp
                obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
                have := hdeg_le_i (Fin.cast hlen' i)
                have hcast : Fin.cast hlen'.symm (Fin.cast hlen' i) = i := by ext; rfl
                rw [hcast] at this
                exact this.trans (le_maxDeg_of_mem (List.get_mem _ _))
              -- Apply IH according to which component of `(maxDeg, countMaxDeg, sumDegBelowMax)` drops!
              have hL'_sa : IsSemialgebraic
                  { x : Fin n → ℝ | evalSignTable x L' =
                    τ.map (fun σ i ↦ σ (Fin.cast hlen' i)) } := by
                rcases lt_or_eq_of_le (hmax_le.trans hd) with hlt_d | heq_d
                · exact ih_d (maxDeg L') hlt_d (countMaxDeg L') (sumDegBelowMax L') L'
                    le_rfl (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl) _
                · have hmax_eq : maxDeg L' = maxDeg L := le_antisymm hmax_le (by omega)
                  have hd_eq : maxDeg L = d := by omega
                  -- Compare `countMaxDeg L'` vs `countMaxDeg L`:
                  have hcnt_le : ∀ (P : Fin L.length → Bool) (Q : Fin L.length → Bool),
                      (∀ i, P i = true → Q i = true) →
                      ((List.finRange L.length).filter P).length ≤
                        ((List.finRange L.length).filter Q).length := by
                    intro P Q hPQ
                    have hgen : ∀ (l : List (Fin L.length)),
                        (l.filter P).length ≤ (l.filter Q).length := by
                      intro l
                      induction l with
                      | nil => simp
                      | cons a l' ih =>
                        simp only [List.filter_cons]
                        cases hPa : P a
                        · simp only [Bool.false_eq_true, ↓reduceIte]
                          cases Q a <;> simp [ih, Nat.le_succ_of_le]
                        · rw [hPQ a hPa]; simp [ih]
                    exact hgen _
                  have hcnt_lt : ∀ (P Q : Fin L.length → Bool),
                      (∀ i, P i = true → Q i = true) →
                      (∃ i, P i = false ∧ Q i = true) →
                      ((List.finRange L.length).filter P).length <
                        ((List.finRange L.length).filter Q).length := by
                    intro P Q hPQ ⟨i₀, hP0, hQ0⟩
                    have hgen : ∀ (l : List (Fin L.length)), i₀ ∈ l →
                        (l.filter P).length < (l.filter Q).length := by
                      intro l hi
                      induction l with
                      | nil => exact absurd hi List.not_mem_nil
                      | cons a l' ih =>
                        simp only [List.filter_cons]
                        rcases List.mem_cons.mp hi with rfl | hmem
                        · rw [hP0, hQ0]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
                          have hle : (l'.filter P).length ≤ (l'.filter Q).length := by
                            clear ih; induction l' with
                            | nil => simp
                            | cons b bs ih' =>
                              simp only [List.filter_cons]
                              cases hPb : P b
                              · cases Q b <;> simp [ih', Nat.le_succ_of_le]
                              · rw [hPQ b hPb]; simp [ih']
                          omega
                        · have hlt' := ih hmem
                          cases hPa : P a
                          · cases Q a <;> simp <;> omega
                          · rw [hPQ a hPa]; simp; omega
                    exact hgen _ (List.mem_finRange i₀)
                  have hcnt_L : countMaxDeg L =
                      ((List.finRange L.length).filter fun i ↦ decide ((L.get i).natDegree = d)).length := by
                    simp only [countMaxDeg, hd_eq]
                    exact length_filter_eq_finRange L _
                  have hcnt_L' : countMaxDeg L' =
                      ((List.finRange L.length).filter fun i ↦
                        decide ((L'.get (Fin.cast hlen'.symm i)).natDegree = d)).length := by
                    simp only [countMaxDeg, heq_d]
                    rw [length_filter_eq_finRange L']
                    have hfr : (List.finRange L.length).map (Fin.cast hlen'.symm) =
                        List.finRange L'.length := by
                      apply List.ext_getElem (by simp [hlen'])
                      intro i h1 h2; ext; simp
                    rw [← hfr, List.filter_map, List.length_map]
                    rfl
                  have hP_imp_Q : ∀ i : Fin L.length,
                      decide ((L'.get (Fin.cast hlen'.symm i)).natDegree = d) = true →
                      decide ((L.get i).natDegree = d) = true := by
                    intro i hi
                    have h1 := of_decide_eq_true hi
                    have h2 := hdeg_le_i i
                    have h3 : (L.get i).natDegree ≤ d := hd_eq ▸ le_maxDeg_of_mem (List.get_mem _ _)
                    exact decide_eq_true (by omega)
                  by_cases hS_max : ∃ i ∈ S, (L.get i).natDegree = d
                  · obtain ⟨i₀, hi₀S, hi₀d⟩ := hS_max
                    have hlt_c : countMaxDeg L' < c := by
                      have hlt1 : countMaxDeg L' < countMaxDeg L := by
                        rw [hcnt_L', hcnt_L]
                        exact hcnt_lt _ _ hP_imp_Q
                          ⟨i₀, decide_eq_false (by have := hdeg_lt_S i₀ hi₀S; omega),
                            decide_eq_true hi₀d⟩
                      exact lt_of_lt_of_le hlt1 (hc hd_eq)
                    exact ih_c (countMaxDeg L') hlt_c (sumDegBelowMax L') L'
                      heq_d.le (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl) _
                  · push Not at hS_max
                    -- No `i ∈ S` has degree `d`, so every `i ∈ S` has degree `< d`, hence
                    -- `countMaxDeg L' = countMaxDeg L` and `sumDegBelowMax L' < sumDegBelowMax L`!
                    have hcnt_eq : countMaxDeg L' = countMaxDeg L := by
                      rw [hcnt_L', hcnt_L]
                      congr 1
                      apply List.filter_congr
                      intro i _
                      by_cases hiS : i ∈ S
                      · have h1 := hS_max i hiS
                        have h2 := hdeg_lt_S i hiS
                        have hle_d : (L.get i).natDegree ≤ d :=
                          hd_eq ▸ le_maxDeg_of_mem (List.get_mem _ _)
                        have h3 : (L'.get (Fin.cast hlen'.symm i)).natDegree ≠ d := by omega
                        rw [decide_eq_false h3, decide_eq_false h1]
                      · rw [hget' i, ite_eq_right hiS]
                    have hsum_L : sumDegBelowMax L =
                        ∑ i : Fin L.length, if (L.get i).natDegree < d then (L.get i).natDegree else 0 := by
                      simp only [sumDegBelowMax, hd_eq]
                      exact sum_filter_natDegree_eq_sum d L
                    have hsum_L' : sumDegBelowMax L' =
                        ∑ i : Fin L.length,
                          if (L'.get (Fin.cast hlen'.symm i)).natDegree < d then
                            (L'.get (Fin.cast hlen'.symm i)).natDegree else 0 := by
                      simp only [sumDegBelowMax, heq_d]
                      rw [sum_filter_natDegree_eq_sum d L']
                      refine Fintype.sum_equiv (finCongr hlen') _ _ fun i ↦ ?_
                      have hcast : Fin.cast hlen'.symm (finCongr hlen' i) = i := by ext; rfl
                      rw [hcast]
                    obtain ⟨i₀, hi₀S⟩ := hS_ne
                    have hi₀_lt_d : (L.get i₀).natDegree < d := by
                      have hle : (L.get i₀).natDegree ≤ d := hd_eq ▸ le_maxDeg_of_mem (List.get_mem _ _)
                      exact lt_of_le_of_ne hle (hS_max i₀ hi₀S)
                    have hsum_lt : sumDegBelowMax L' < sumDegBelowMax L := by
                      rw [hsum_L', hsum_L]
                      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
                      · by_cases hiS : i ∈ S
                        · have hlt_i := hdeg_lt_S i hiS
                          have h1 : (L.get i).natDegree < d :=
                            lt_of_le_of_ne (hd_eq ▸ le_maxDeg_of_mem (List.get_mem _ _)) (hS_max i hiS)
                          rw [ite_eq_left (hlt_i.trans h1), ite_eq_left h1]
                          exact hlt_i.le
                        · rw [hget' i, ite_eq_right hiS]
                      · have hlt_0 := hdeg_lt_S i₀ hi₀S
                        rw [ite_eq_left (hlt_0.trans hi₀_lt_d), ite_eq_left hi₀_lt_d]
                        exact hlt_0
                    rcases lt_or_eq_of_le (hc hd_eq) with hlt_c | heq_c
                    · exact ih_c (countMaxDeg L') (hcnt_eq ▸ hlt_c) (sumDegBelowMax L') L'
                        heq_d.le (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl) _
                    · exact ih_s (sumDegBelowMax L') (lt_of_lt_of_le hsum_lt (hs hd_eq heq_c)) L'
                        heq_d.le (fun _ ↦ by omega) (fun _ _ ↦ le_rfl) _
              have hEq_S : E S ∩ { x : Fin n → ℝ | evalSignTable x L = τ } =
                  E S ∩ { x : Fin n → ℝ | evalSignTable x L' =
                    τ.map (fun σ i ↦ σ (Fin.cast hlen' i)) } := by
                ext x
                simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
                constructor
                · rintro ⟨hx, h1⟩
                  refine ⟨hx, ?_⟩
                  rw [← h1, htbl_eq x hx, List.map_map]
                  have hid : ((fun σ i ↦ σ (Fin.cast hlen' i)) ∘
                      (fun (σ : Fin L'.length → RealSign) i ↦ σ (Fin.cast hlen'.symm i))) = id := by
                    funext σ i; simp
                  rw [hid, List.map_id]
                · rintro ⟨hx, h2⟩
                  refine ⟨hx, ?_⟩
                  rw [htbl_eq x hx, h2, List.map_map]
                  have hid : ((fun (σ : Fin L'.length → RealSign) i ↦ σ (Fin.cast hlen'.symm i)) ∘
                      (fun σ i ↦ σ (Fin.cast hlen' i))) = id := by
                    funext σ i; simp
                  rw [hid, List.map_id]
              rw [hEq_S]
              exact (hE_sa S).inter hL'_sa
            · -- Case 2: `S = ∅` — EVERY polynomial in `L` of degree `≥ 1` has NONZERO leading coeff!
              have hS_empty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS_ne
              have hlc_nz : ∀ x ∈ E S, ∀ i : Fin L.length, 1 ≤ (L.get i).natDegree →
                  MvPolynomial.eval x (L.get i).leadingCoeff ≠ 0 := by
                intro x hx i hi
                have hx_i := Set.mem_iInter₂.mp hx i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
                simpa [hS_empty] using hx_i
              -- Pick an index `i₀` achieving `maxDeg L ≥ 1`, and permute `i₀` to the head `p₀ :: rest`.
              obtain ⟨i₀, hi₀_max⟩ := exists_mem_maxDeg hmax_pos
              let p₀ := L.get i₀
              let rest := L.eraseIdx i₀.1
              have hlen_pr : (p₀ :: rest).length = L.length := by
                have hi0 := i₀.2
                simp only [List.length_cons, rest, List.length_eraseIdx_of_lt hi0]
                omega
              -- Bijection `perm : Fin L.length ≃ Fin (p₀ :: rest).length` sending `i₀ ↦ 0`.
              let permFun : Fin L.length → Fin (p₀ :: rest).length := fun i ↦
                if h1 : i.1 < i₀.1 then ⟨i.1 + 1, by have := i.2; omega⟩
                else if h2 : i.1 = i₀.1 then ⟨0, by simp⟩
                else ⟨i.1, by have := i.2; omega⟩
              let permInv : Fin (p₀ :: rest).length → Fin L.length := fun j ↦
                if h0 : j.1 = 0 then i₀
                else if h1 : j.1 ≤ i₀.1 then ⟨j.1 - 1, by have := i₀.2; omega⟩
                else ⟨j.1, by have hj : j.1 < (p₀ :: rest).length := j.2; omega⟩
              have hperm_get : ∀ i : Fin L.length, (p₀ :: rest).get (permFun i) = L.get i := by
                intro i
                dsimp only [permFun]
                split_ifs with h1 h2
                · simp only [List.get_eq_getElem, List.getElem_cons_succ, rest]
                  rw [List.getElem_eraseIdx]
                  simp [h1]
                · have hi_eq : i = i₀ := Fin.ext h2
                  subst hi_eq; rfl
                · have hgt : i₀.1 < i.1 := by omega
                  have hidx : (⟨i.1, by have := i.2; omega⟩ : Fin (p₀ :: rest).length) =
                      Fin.succ ⟨i.1 - 1, by simp [rest, List.length_eraseIdx_of_lt i₀.2]; have := i.2; omega⟩ :=
                    Fin.ext (by simp; omega)
                  rw [hidx]
                  simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ, rest]
                  rw [List.getElem_eraseIdx]
                  split_ifs with hlt
                  · omega
                  · congr 1; omega
              have hperm_inv : ∀ j : Fin (p₀ :: rest).length, permFun (permInv j) = j := by
                intro j; ext
                by_cases h0 : j.1 = 0
                · simp only [permInv, dite_eq_left h0, permFun, lt_irrefl, ↓reduceDIte, h0]
                · by_cases h1 : j.1 ≤ i₀.1
                  · have hlt : j.1 - 1 < i₀.1 := by omega
                    simp only [permInv, dite_eq_right h0, dite_eq_left h1, permFun,
                      dite_eq_left hlt]
                    omega
                  · have hnotlt : ¬ j.1 < i₀.1 := by omega
                    have hne : ¬ j.1 = i₀.1 := by omega
                    simp only [permInv, dite_eq_right h0, dite_eq_right h1, permFun,
                      dite_eq_right hnotlt, dite_eq_right hne]
              have hperm_left : ∀ i : Fin L.length, permInv (permFun i) = i := by
                intro i; ext
                by_cases h1 : i.1 < i₀.1
                · have hne0 : ¬ i.1 + 1 = 0 := by omega
                  have hle : i.1 + 1 ≤ i₀.1 := by omega
                  simp only [permFun, dite_eq_left h1, permInv, dite_eq_right hne0, dite_eq_left hle]
                  omega
                · by_cases h2 : i.1 = i₀.1
                  · simp only [permFun, dite_eq_right h1, permInv, ↓reduceDIte, h2]
                  · have hne0 : ¬ i.1 = 0 := by omega
                    have hnotle : ¬ i.1 ≤ i₀.1 := by omega
                    simp only [permFun, dite_eq_right h1, dite_eq_right h2, permInv,
                      dite_eq_right hne0, dite_eq_right hnotle]
              have hperm_L : (p₀ :: rest).Perm L := by
                have hsplit : L = L.take i₀.1 ++ L.get i₀ :: L.drop (i₀.1 + 1) := by
                  simp
                have herase : rest = L.take i₀.1 ++ L.drop (i₀.1 + 1) :=
                  List.eraseIdx_eq_take_drop_succ L i₀.1
                rw [herase]
                conv_rhs => rw [hsplit]
                exact List.perm_middle.symm
              -- Same `maxDeg` and `countMaxDeg` for `p₀ :: rest` and `L`!
              have hmax_pr : maxDeg (p₀ :: rest) = maxDeg L := by
                apply le_antisymm
                · rw [maxDeg_le_iff]; intro p hp; exact le_maxDeg_of_mem (hperm_L.mem_iff.mp hp)
                · rw [maxDeg_le_iff]; intro p hp; exact le_maxDeg_of_mem (hperm_L.mem_iff.mpr hp)
              have hcnt_pr : countMaxDeg (p₀ :: rest) = countMaxDeg L := by
                simp only [countMaxDeg, hmax_pr]
                exact (hperm_L.filter _).length_eq
              -- Build the Cohen–Hörmander reduced list `L_red := reducedList p₀ rest`!
              let L_red := reducedList p₀ rest
              have hred_lt : maxDeg L_red < maxDeg (p₀ :: rest) ∨
                  (maxDeg L_red = maxDeg (p₀ :: rest) ∧ countMaxDeg L_red < countMaxDeg (p₀ :: rest)) :=
                reducedList_measure_lt p₀ rest (hmax_pr.symm ▸ hi₀_max) (hi₀_max.symm ▸ hmax_pos)
              -- By IH, every sign table `τ_red` of `L_red` has a semialgebraic locus!
              have hred_sa : ∀ τ_red : List (Fin L_red.length → RealSign),
                  IsSemialgebraic { x : Fin n → ℝ | evalSignTable x L_red = τ_red } := by
                intro τ_red
                rcases hred_lt with hlt_max | ⟨heq_max, hlt_cnt⟩
                · exact ih_d (maxDeg L_red) (lt_of_lt_of_le (hmax_pr ▸ hlt_max) hd)
                    (countMaxDeg L_red) (sumDegBelowMax L_red) L_red
                    le_rfl (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl) τ_red
                · rcases lt_or_eq_of_le hd with hlt_d | heq_d
                  · exact ih_d (maxDeg L_red) (by omega)
                      (countMaxDeg L_red) (sumDegBelowMax L_red) L_red
                      le_rfl (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl) τ_red
                  · exact ih_c (countMaxDeg L_red) (lt_of_lt_of_le (hcnt_pr ▸ hlt_cnt) (hc heq_d))
                      (sumDegBelowMax L_red) L_red
                      (by omega) (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl) τ_red
              -- **Key Determinism Step:** On `E S`, `(evalSignTable x L_red, leadSigns x)`
              -- uniquely determines `evalSignTable x L`!
              let leadSigns (x : Fin n → ℝ) : Fin (p₀ :: rest).length → RealSign :=
                fun i ↦ realSign (MvPolynomial.eval x ((p₀ :: rest).get i).leadingCoeff)
              have hdet : ∀ x ∈ E S, ∀ y ∈ E S,
                  evalSignTable x L_red = evalSignTable y L_red →
                  leadSigns x = leadSigns y →
                  evalSignTable x L = evalSignTable y L := by
                intro x hx y hy hred_eq hls_eq
                -- First prove `signTable (evalList x (p₀ :: rest)) = signTable (evalList y (p₀ :: rest))`.
                have hp₀_deg : 1 ≤ p₀.natDegree := hi₀_max.symm ▸ hmax_pos
                have hp₀_lc_x : MvPolynomial.eval x p₀.leadingCoeff ≠ 0 := hlc_nz x hx i₀ hp₀_deg
                have hp₀_lc_y : MvPolynomial.eval y p₀.leadingCoeff ≠ 0 := hlc_nz y hy i₀ hp₀_deg
                have hdeg_x := map_natDegree_eq_of_leadingCoeff_ne_zero hp₀_lc_x
                have hdeg_y := map_natDegree_eq_of_leadingCoeff_ne_zero hp₀_lc_y
                have hderiv_map_x : (p₀.map (MvPolynomial.eval x)).derivative =
                    p₀.derivative.map (MvPolynomial.eval x) := Polynomial.derivative_map p₀ (MvPolynomial.eval x)
                have hderiv_map_y : (p₀.map (MvPolynomial.eval y)).derivative =
                    p₀.derivative.map (MvPolynomial.eval y) := Polynomial.derivative_map p₀ (MvPolynomial.eval y)
                -- Helper: for any `q ∈ p₀ :: rest`, `q_x = 0 ↔ q_y = 0` and `realSign (eval x q.leadingCoeff) = realSign (eval y q.leadingCoeff)`!
                have hq_nz_iff : ∀ j : Fin rest.length,
                    (rest.get j).map (MvPolynomial.eval x) ≠ 0 ↔
                    (rest.get j).map (MvPolynomial.eval y) ≠ 0 := by
                  intro j
                  have hls_j := congrFun hls_eq j.succ
                  dsimp only [leadSigns] at hls_j
                  have hget_succ : (p₀ :: rest).get j.succ = rest.get j := rfl
                  rw [hget_succ] at hls_j
                  by_cases hdeg1 : 1 ≤ (rest.get j).natDegree
                  · have hpi : rest.get j = L.get (permInv j.succ) := by
                      have h1 := hperm_get (permInv j.succ)
                      rw [hperm_inv j.succ] at h1
                      exact h1
                    have h1x : MvPolynomial.eval x (rest.get j).leadingCoeff ≠ 0 := by
                      rw [hpi]; exact hlc_nz x hx (permInv j.succ) (hpi ▸ hdeg1)
                    have h1y : MvPolynomial.eval y (rest.get j).leadingCoeff ≠ 0 := by
                      rw [hpi]; exact hlc_nz y hy (permInv j.succ) (hpi ▸ hdeg1)
                    have hdx := (map_natDegree_eq_of_leadingCoeff_ne_zero h1x).1
                    have hdy := (map_natDegree_eq_of_leadingCoeff_ne_zero h1y).1
                    exact ⟨fun _ h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdy; omega,
                           fun _ h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdx; omega⟩
                  · have h0deg : (rest.get j).natDegree = 0 := by omega
                    have hC : rest.get j = Polynomial.C ((rest.get j).leadingCoeff) := by
                      rw [Polynomial.leadingCoeff, h0deg]
                      exact Polynomial.eq_C_of_natDegree_eq_zero h0deg
                    conv_lhs => rw [hC, Polynomial.map_C]
                    conv_rhs => rw [hC, Polynomial.map_C]
                    simp only [ne_eq, Polynomial.C_eq_zero]
                    rw [← realSign_eq_eq0, ← realSign_eq_eq0, hls_j]
                -- Extract matching sign table and root correspondence for `p₀' :: rest` inside `L_red`!
                have hL_red_len : L_red.length = 2 + 2 * rest.length := by
                  change (p₀.derivative :: (pseudoModWithExp p₀ p₀.derivative).1 ::
                    (rest ++ rest.map fun q ↦ if q = 0 then 0 else (pseudoModWithExp p₀ q).1)).length = _
                  simp only [List.length_cons, List.length_append, List.length_map]
                  omega
                have hred_st : signTable (evalList x L_red) =
                    (signTable (evalList y L_red)).map
                      (fun σ i ↦ σ (Fin.cast (by simp [evalList]) i)) := by
                  have h1 := congrArg (List.map fun (σ : Fin L_red.length → RealSign)
                    (i : Fin (evalList x L_red).length) ↦ σ (Fin.cast (evalList_length x L_red) i)) hred_eq
                  simp only [evalSignTable, List.map_map] at h1
                  have hl : ((fun (σ : Fin L_red.length → RealSign) (i : Fin (evalList x L_red).length) ↦
                      σ (Fin.cast (evalList_length x L_red) i)) ∘
                      (fun σ i ↦ σ (Fin.cast (evalList_length x L_red).symm i))) = id := by
                    funext σ i; simp
                  rw [hl, List.map_id] at h1
                  exact h1
                let idxSub : Fin ((p₀.map (MvPolynomial.eval x)).derivative :: evalList x rest).length →
                    Fin (evalList x L_red).length := fun i ↦
                  Fin.cases ⟨0, by rw [evalList_length, hL_red_len]; omega⟩
                    (fun j ↦ ⟨j.1 + 2, by
                      have h1 := evalList_length x L_red
                      have h2 := evalList_length x rest
                      have hj := j.2
                      omega⟩) i
                have hsub_len : ((p₀.map (MvPolynomial.eval x)).derivative :: evalList x rest).length =
                    ((p₀.map (MvPolynomial.eval y)).derivative :: evalList y rest).length := by
                  simp [evalList]
                have hsub_res := signTable_sublist_eq_of_big_eq (by simp [evalList] : (evalList x L_red).length = (evalList y L_red).length)
                  hred_st hsub_len idxSub
                  (fun i ↦ by
                    cases i using Fin.cases with
                    | zero =>
                      change (p₀.map (MvPolynomial.eval x)).derivative =
                        (L_red.map (Polynomial.map (MvPolynomial.eval x)))[0]'(by rw [List.length_map, hL_red_len]; omega)
                      rw [List.getElem_map]
                      exact hderiv_map_x
                    | succ j =>
                      have hj : j.1 < rest.length := by simpa [evalList] using j.2
                      change (evalList x rest)[j.1]'j.2 =
                        (evalList x L_red)[j.1 + 2]'(by have := evalList_length x L_red; omega)
                      simp only [evalList, L_red, reducedList, List.map_cons, List.map_append,
                        List.getElem_cons_succ]
                      rw [List.getElem_append_left (by simp [hj])])
                  (fun i ↦ by
                    cases i using Fin.cases with
                    | zero =>
                      change (p₀.map (MvPolynomial.eval y)).derivative =
                        (L_red.map (Polynomial.map (MvPolynomial.eval y)))[0]'(by rw [List.length_map, hL_red_len]; omega)
                      rw [List.getElem_map]
                      exact hderiv_map_y
                    | succ j =>
                      have hj : j.1 < rest.length := by simpa [evalList] using j.2
                      change (evalList y rest)[j.1]'(by simpa [evalList] using hj) =
                        (evalList y L_red)[j.1 + 2]'(by have := evalList_length y L_red; omega)
                      simp only [evalList, L_red, reducedList, List.map_cons, List.map_append,
                        List.getElem_cons_succ]
                      rw [List.getElem_append_left (by simp [hj])])
                  (fun i ↦ by
                    cases i using Fin.cases with
                    | zero =>
                      have hdx_nz : (p₀.map (MvPolynomial.eval x)).derivative ≠ 0 := by
                        intro h0
                        have h1 := Polynomial.coeff_derivative (p₀.map (MvPolynomial.eval x)) (p₀.natDegree - 1)
                        have h2 : p₀.natDegree - 1 + 1 = p₀.natDegree := by omega
                        rw [h0, Polynomial.coeff_zero, h2, ← hdeg_x.1, ← Polynomial.leadingCoeff,
                          hdeg_x.2, mul_comm, ← Nat.cast_add_one, hdeg_x.1, h2] at h1
                        have hn : (p₀.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                        exact mul_ne_zero hn hp₀_lc_x h1.symm
                      have hdy_nz : (p₀.map (MvPolynomial.eval y)).derivative ≠ 0 := by
                        intro h0
                        have h1 := Polynomial.coeff_derivative (p₀.map (MvPolynomial.eval y)) (p₀.natDegree - 1)
                        have h2 : p₀.natDegree - 1 + 1 = p₀.natDegree := by omega
                        rw [h0, Polynomial.coeff_zero, h2, ← hdeg_y.1, ← Polynomial.leadingCoeff,
                          hdeg_y.2, mul_comm, ← Nat.cast_add_one, hdeg_y.1, h2] at h1
                        have hn : (p₀.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                        exact mul_ne_zero hn hp₀_lc_y h1.symm
                      exact ⟨fun _ ↦ hdy_nz, fun _ ↦ hdx_nz⟩
                    | succ j =>
                      have hj : j.1 < rest.length := by simpa [evalList] using j.2
                      change (evalList x rest)[j.1]'j.2 ≠ 0 ↔
                        (evalList y rest)[j.1]'(by simpa [evalList] using hj) ≠ 0
                      simp only [evalList, List.getElem_map]
                      exact hq_nz_iff ⟨j.1, hj⟩)
                obtain ⟨hsub_tbl, eIdx, heIdx⟩ := hsub_res
                -- Now check that at every root `w_j` of `p₀'_x :: rest_x` vs `w'_j` of `p₀'_y :: rest_y`,
                -- `realSign (p₀_x.eval w_j) = realSign (p₀_y.eval w'_j)` using `pseudoModWithExp_spec`!
                have hget_odd : ∀ (fs : List ℝ[X]) (pts : List ℝ) (lo : Option ℝ) (k : ℕ) (hk : k < pts.length),
                    (mkSignTable fs pts lo)[2 * k + 1]'(by rw [mkSignTable_length]; omega) =
                      evalSigns fs (pts[k]'hk) := by
                  intro fs pts
                  induction pts with
                  | nil => intro _ k hk; exact (Nat.not_lt_zero k hk).elim
                  | cons a xs ih =>
                    intro lo k hk
                    cases k with
                    | zero => rfl
                    | succ k' =>
                      simp only [mkSignTable, show 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 from by omega,
                        List.getElem_cons_succ]
                      exact ih (some a) k' (Nat.lt_of_succ_lt_succ hk)
                have hroot_p₀ : ∀ (j : ℕ)
                    (hjf : j < (sortedList (allRoots ((p₀.map (MvPolynomial.eval x)).derivative :: evalList x rest))).length)
                    (hjg : j < (sortedList (allRoots ((p₀.map (MvPolynomial.eval y)).derivative :: evalList y rest))).length),
                    realSign ((p₀.map (MvPolynomial.eval x)).eval
                      ((sortedList (allRoots ((p₀.map (MvPolynomial.eval x)).derivative :: evalList x rest)))[j]'hjf)) =
                    realSign ((p₀.map (MvPolynomial.eval y)).eval
                      ((sortedList (allRoots ((p₀.map (MvPolynomial.eval y)).derivative :: evalList y rest)))[j]'hjg)) := by
                  intro j hjf hjg
                  let k := eIdx ⟨j, hjf⟩
                  have hbig_len : (sortedList (allRoots (evalList x L_red))).length =
                      (sortedList (allRoots (evalList y L_red))).length := by
                    have h := congrArg List.length hred_st
                    simp only [signTable_length, List.length_map, sortedList_length] at h ⊢; omega
                  have hkg : k.1 < (sortedList (allRoots (evalList y L_red))).length := hbig_len ▸ k.2
                  obtain ⟨hwf_eq, hwg_eq⟩ := heIdx ⟨j, hjf⟩ hjg hkg
                  set wf := (sortedList (allRoots (evalList x L_red)))[k.1]'k.2
                  set wg := (sortedList (allRoots (evalList y L_red)))[k.1]'hkg
                  rw [hwf_eq, hwg_eq]
                  -- Signs of all entries of `L_red` at `wf` and `wg` are IDENTICAL!
                  have hcol_red : ∀ m : Fin L_red.length,
                      realSign (((L_red.get m).map (MvPolynomial.eval x)).eval wf) =
                      realSign (((L_red.get m).map (MvPolynomial.eval y)).eval wg) := by
                    intro m
                    have hcol := congrArg (fun l ↦ l[2 * k.1 + 1]?) hred_st
                    have h1 : (signTable (evalList x L_red))[2 * k.1 + 1]? =
                        some (evalSigns (evalList x L_red) wf) := by
                      rw [List.getElem?_eq_getElem (by rw [signTable_length, ← sortedList_length]; omega)]
                      congr 1; exact hget_odd _ _ none k.1 k.2
                    have hlen_xy : (evalList x L_red).length = (evalList y L_red).length := by
                      simp [evalList]
                    have h2 : ((signTable (evalList y L_red)).map
                        fun σ (i : Fin (evalList x L_red).length) ↦ σ (Fin.cast hlen_xy i))[2 * k.1 + 1]? =
                        some (fun i ↦ evalSigns (evalList y L_red) wg (Fin.cast hlen_xy i)) := by
                      rw [List.getElem?_map,
                        List.getElem?_eq_getElem (by rw [signTable_length, ← sortedList_length]; omega)]
                      simp only [Option.map_some, Option.some.injEq]
                      funext i
                      exact congrFun (hget_odd _ _ none k.1 hkg) (Fin.cast hlen_xy i)
                    rw [h1, h2, Option.some.injEq] at hcol
                    have hm := congrFun hcol (Fin.cast (evalList_length x L_red).symm m)
                    have hgx : (evalList x L_red).get (Fin.cast (evalList_length x L_red).symm m) =
                        (L_red.get m).map (MvPolynomial.eval x) := by
                      simp only [evalList, List.get_eq_getElem, List.getElem_map]; rfl
                    have hgy : (evalList y L_red).get (Fin.cast hlen_xy (Fin.cast (evalList_length x L_red).symm m)) =
                        (L_red.get m).map (MvPolynomial.eval y) := by
                      simp only [evalList, List.get_eq_getElem, List.getElem_map]; rfl
                    dsimp only [evalSigns] at hm
                    rwa [hgx, hgy] at hm
                  -- Now `wf ∈ allRoots (p₀'_x :: rest_x)`, so either `p₀'_x(wf) = 0` or `q_x(wf) = 0` for some `q ∈ rest`!
                  have hwf_mem : wf ∈ allRoots ((p₀.map (MvPolynomial.eval x)).derivative :: evalList x rest) := by
                    rw [← hwf_eq]; exact (mem_sortedList_iff _ _).mp (List.getElem_mem _)
                  obtain ⟨q0, hq0_mem, hq0_nz, hq0_r⟩ := mem_allRoots_iff.mp hwf_mem
                  rcases List.mem_cons.mp hq0_mem with rfl | hq0_rest
                  · -- `p₀'_x(wf) = 0`! Use `pseudoModWithExp p₀ p₀.derivative` (at index `1` of `L_red`)!
                    have hdp₀_nz : p₀.derivative ≠ 0 := by
                      intro h0; rw [h0, Polynomial.map_zero] at hderiv_map_x; exact hq0_nz hderiv_map_x
                    have hrem_spec := (pseudoModWithExp_spec p₀ p₀.derivative hdp₀_nz).2
                    obtain ⟨Q, hQ⟩ := hrem_spec
                    set r := (pseudoModWithExp p₀ p₀.derivative).1
                    set e := (pseudoModWithExp p₀ p₀.derivative).2
                    have hrel_x : (MvPolynomial.eval x p₀.derivative.leadingCoeff) ^ e *
                        (p₀.map (MvPolynomial.eval x)).eval wf =
                        (r.map (MvPolynomial.eval x)).eval wf := by
                      have hm := congrArg (fun P ↦ (P.map (MvPolynomial.eval x)).eval wf) hQ
                      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
                        Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_add,
                        Polynomial.eval_pow, Polynomial.eval_C, map_pow,
                        ← hderiv_map_x, hq0_r, mul_zero, zero_add] at hm
                      exact hm
                    have hdp_y_r : (p₀.map (MvPolynomial.eval y)).derivative.eval wg = 0 := by
                      have h0 := hcol_red ⟨0, by omega⟩
                      have hget0 : L_red.get ⟨0, by omega⟩ = p₀.derivative := rfl
                      rw [hget0, ← hderiv_map_x, ← hderiv_map_y, hq0_r, realSign_eq_eq0.mpr rfl] at h0
                      exact realSign_eq_eq0.mp h0.symm
                    have hrel_y : (MvPolynomial.eval y p₀.derivative.leadingCoeff) ^ e *
                        (p₀.map (MvPolynomial.eval y)).eval wg =
                        (r.map (MvPolynomial.eval y)).eval wg := by
                      have hm := congrArg (fun P ↦ (P.map (MvPolynomial.eval y)).eval wg) hQ
                      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
                        Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_add,
                        Polynomial.eval_pow, Polynomial.eval_C, map_pow,
                        ← hderiv_map_y, hdp_y_r, mul_zero, zero_add] at hm
                      exact hm
                    -- Leading coeff of `p₀.derivative` is `p₀.natDegree * p₀.leadingCoeff`!
                    have hdlc : ∀ z : Fin n → ℝ,
                        MvPolynomial.eval z p₀.derivative.leadingCoeff =
                          (p₀.natDegree : ℝ) * MvPolynomial.eval z p₀.leadingCoeff := by
                      intro z
                      have h1 : p₀.derivative.natDegree = p₀.natDegree - 1 := by
                        apply le_antisymm (Polynomial.natDegree_derivative_le p₀)
                        apply Polynomial.le_natDegree_of_ne_zero
                        rw [Polynomial.coeff_derivative]
                        have h2 : p₀.natDegree - 1 + 1 = p₀.natDegree := by omega
                        rw [h2, ← Polynomial.leadingCoeff, mul_comm, ← Nat.cast_add_one, h2]
                        have hn : (p₀.natDegree : MvPolynomial (Fin n) ℝ) ≠ 0 := fun h0 ↦ by
                          have hv := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ (0 : ℝ))) h0
                          simp only [map_natCast, map_zero, Nat.cast_eq_zero] at hv
                          omega
                        exact mul_ne_zero hn (Polynomial.leadingCoeff_ne_zero.mpr (fun h ↦ by simp [h] at hp₀_deg))
                      rw [Polynomial.leadingCoeff, h1, Polynomial.coeff_derivative]
                      have h2 : p₀.natDegree - 1 + 1 = p₀.natDegree := by omega
                      rw [h2, ← Polynomial.leadingCoeff, map_mul, map_add, map_natCast, map_one,
                        mul_comm, ← Nat.cast_add_one, h2]
                    have hdlc_nz : MvPolynomial.eval x p₀.derivative.leadingCoeff ≠ 0 := by
                      rw [hdlc]
                      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hp₀_lc_x
                    have hdlc_eq : realSign (MvPolynomial.eval x p₀.derivative.leadingCoeff) =
                        realSign (MvPolynomial.eval y p₀.derivative.leadingCoeff) := by
                      rw [hdlc, hdlc, realSign_mul, realSign_mul]
                      congr 1; exact congrFun hls_eq 0
                    have hr_eq : realSign ((r.map (MvPolynomial.eval x)).eval wf) =
                        realSign ((r.map (MvPolynomial.eval y)).eval wg) := by
                      have hget1 : L_red.get ⟨1, by omega⟩ = r := rfl
                      simpa only [hget1] using hcol_red ⟨1, by omega⟩
                    exact realSign_eq_of_mul_eq (pow_ne_zero e hdlc_nz)
                      (realSign_pow_eq hdlc_eq e) (by rw [hrel_x, hrel_y]; exact hr_eq)
                  · -- `q_x(wf) = 0` for some `q = rest.get m`! Use `pseudoModWithExp p₀ q`!
                    obtain ⟨m, hm_eq⟩ := List.mem_iff_get.mp hq0_rest
                    let m' : Fin rest.length := Fin.cast (evalList_length x rest) m
                    set q := rest.get m'
                    have hq0_eq : q0 = q.map (MvPolynomial.eval x) := by
                      rw [← hm_eq, List.get_eq_getElem]
                      exact List.getElem_map (Polynomial.map (MvPolynomial.eval x))
                    rw [hq0_eq] at hq0_nz hq0_r
                    have hq_nz : q ≠ 0 := fun h ↦ hq0_nz (by simp [h])
                    obtain ⟨Q, hQ⟩ := (pseudoModWithExp_spec p₀ q hq_nz).2
                    set r := (pseudoModWithExp p₀ q).1
                    set e := (pseudoModWithExp p₀ q).2
                    have hrel_x : (MvPolynomial.eval x q.leadingCoeff) ^ e *
                        (p₀.map (MvPolynomial.eval x)).eval wf =
                        (r.map (MvPolynomial.eval x)).eval wf := by
                      have hm := congrArg (fun P ↦ (P.map (MvPolynomial.eval x)).eval wf) hQ
                      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
                        Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_add,
                        Polynomial.eval_pow, Polynomial.eval_C, map_pow,
                        hq0_r, mul_zero, zero_add] at hm
                      exact hm
                    have hq_y_r : (q.map (MvPolynomial.eval y)).eval wg = 0 := by
                      have h0 := hcol_red ⟨m'.1 + 2, by have := m'.2; omega⟩
                      have hget_m : L_red.get ⟨m'.1 + 2, by have := m'.2; omega⟩ = q := by
                        rw [List.get_eq_getElem]
                        have haux : ∀ (l₁ l₂ : List (Polynomial (MvPolynomial (Fin n) ℝ)))
                            (a b : Polynomial (MvPolynomial (Fin n) ℝ)) (j : ℕ) (hj : j < l₁.length),
                            (a :: b :: (l₁ ++ l₂))[j + 2]'(by simp; omega) = l₁[j]'hj := by
                          intro l₁ l₂ a b j hj
                          simp only [List.getElem_cons_succ, List.getElem_append_left hj]
                        exact haux rest _ p₀.derivative (pseudoModWithExp p₀ p₀.derivative).1 m'.1 m'.2
                      rw [hget_m, hq0_r, realSign_eq_eq0.mpr rfl] at h0
                      exact realSign_eq_eq0.mp h0.symm
                    have hrel_y : (MvPolynomial.eval y q.leadingCoeff) ^ e *
                        (p₀.map (MvPolynomial.eval y)).eval wg =
                        (r.map (MvPolynomial.eval y)).eval wg := by
                      have hm := congrArg (fun P ↦ (P.map (MvPolynomial.eval y)).eval wg) hQ
                      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
                        Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_add,
                        Polynomial.eval_pow, Polynomial.eval_C, map_pow,
                        hq_y_r, mul_zero, zero_add] at hm
                      exact hm
                    have hqlc_nz : MvPolynomial.eval x q.leadingCoeff ≠ 0 := by
                      by_cases hdeg1 : 1 ≤ q.natDegree
                      · have hpi : q = L.get (permInv m'.succ) := by
                          have h1 := hperm_get (permInv m'.succ)
                          rw [hperm_inv m'.succ] at h1
                          exact h1
                        rw [hpi]; exact hlc_nz x hx (permInv m'.succ) (hpi ▸ hdeg1)
                      · have h0deg : q.natDegree = 0 := by omega
                        have hC : q = Polynomial.C q.leadingCoeff := by
                          rw [Polynomial.leadingCoeff, h0deg]
                          exact Polynomial.eq_C_of_natDegree_eq_zero h0deg
                        intro h0
                        rw [hC, Polynomial.map_C, h0, map_zero] at hq0_nz
                        exact hq0_nz rfl
                    have hqlc_eq : realSign (MvPolynomial.eval x q.leadingCoeff) =
                        realSign (MvPolynomial.eval y q.leadingCoeff) :=
                      congrFun hls_eq m'.succ
                    have hr_eq : realSign ((r.map (MvPolynomial.eval x)).eval wf) =
                        realSign ((r.map (MvPolynomial.eval y)).eval wg) := by
                      have hidx_r : rest.length + 2 + m'.1 < L_red.length := by
                        have := m'.2; omega
                      have h0 := hcol_red ⟨rest.length + 2 + m'.1, hidx_r⟩
                      have hget_r : L_red.get ⟨rest.length + 2 + m'.1, hidx_r⟩ = r := by
                        rw [List.get_eq_getElem]
                        have haux : ∀ (l₁ l₂ : List (Polynomial (MvPolynomial (Fin n) ℝ)))
                            (a b : Polynomial (MvPolynomial (Fin n) ℝ)) (j : ℕ) (hj : j < l₂.length),
                            (a :: b :: (l₁ ++ l₂))[l₁.length + 2 + j]'(by simp; omega) = l₂[j]'hj := by
                          intro l₁ l₂ a b j hj
                          have h1 : l₁.length + 2 + j = (l₁.length + j) + 2 := by omega
                          simp only [h1, List.getElem_cons_succ]
                          rw [List.getElem_append_right (by omega)]
                          congr 1; omega
                        have hmap_len : (rest.map fun q' ↦ if q' = 0 then 0 else
                            (pseudoModWithExp p₀ q').1).length = rest.length := List.length_map _
                        have h2 := haux rest (rest.map fun q' ↦ if q' = 0 then 0 else
                            (pseudoModWithExp p₀ q').1) p₀.derivative (pseudoModWithExp p₀ p₀.derivative).1
                            m'.1 (hmap_len.symm ▸ m'.2)
                        have h3 : L_red[rest.length + 2 + m'.1]'hidx_r =
                            (rest.map fun q' ↦ if q' = 0 then 0 else
                              (pseudoModWithExp p₀ q').1)[m'.1]'(hmap_len.symm ▸ m'.2) := h2
                        rw [h3, List.getElem_map]
                        change (if q = 0 then 0 else (pseudoModWithExp p₀ q).1) = r
                        rw [ite_eq_right hq_nz]
                      rwa [hget_r] at h0
                    exact realSign_eq_of_mul_eq (pow_ne_zero e hqlc_nz)
                      (realSign_pow_eq hqlc_eq e) (by rw [hrel_x, hrel_y]; exact hr_eq)
                -- Apply the Univariate Determinism Lemma!
                have hst_pr := signTable_eq_of_deriv_and_root_signs_eq
                  (hdeg_x.1.symm ▸ hp₀_deg) (hdeg_y.1.symm ▸ hp₀_deg)
                  (by simp [evalList] : (evalList x rest).length = (evalList y rest).length)
                  (fun i ↦ by
                    have hi : i.1 < rest.length := by simpa [evalList] using i.2
                    change (evalList x rest)[i.1]'i.2 ≠ 0 ↔
                      (evalList y rest)[i.1]'(by simpa [evalList] using hi) ≠ 0
                    simp only [evalList, List.getElem_map]
                    exact hq_nz_iff ⟨i.1, hi⟩)
                  hsub_tbl hroot_p₀
                -- Finally transfer `signTable (evalList · (p₀ :: rest))` back to `evalSignTable · L`!
                have htr : ∀ z : Fin n → ℝ,
                    evalSignTable z L =
                      (signTable (evalList z (p₀ :: rest))).map
                        (fun σ i ↦ σ (Fin.cast (evalList_length z (p₀ :: rest)).symm (permFun i))) := by
                  intro z
                  have hroots_eq : allRoots (evalList z L) = allRoots (evalList z (p₀ :: rest)) := by
                    ext r
                    simp only [mem_allRoots_iff, evalList, List.mem_map]
                    exact ⟨fun ⟨q, ⟨p, hp, hpeq⟩, h1, h2⟩ ↦
                        ⟨q, ⟨p, hperm_L.mem_iff.mpr hp, hpeq⟩, h1, h2⟩,
                      fun ⟨q, ⟨p, hp, hpeq⟩, h1, h2⟩ ↦
                        ⟨q, ⟨p, hperm_L.mem_iff.mp hp, hpeq⟩, h1, h2⟩⟩
                  have hmk : ∀ (pts : List ℝ) (lo : Option ℝ),
                      (mkSignTable (evalList z L) pts lo).map
                        (fun σ i ↦ σ (Fin.cast (evalList_length z L).symm i)) =
                      (mkSignTable (evalList z (p₀ :: rest)) pts lo).map
                        (fun σ i ↦ σ (Fin.cast (evalList_length z (p₀ :: rest)).symm (permFun i))) := by
                    intro pts
                    have hget_z : ∀ i : Fin L.length,
                        (evalList z L).get (Fin.cast (evalList_length z L).symm i) =
                        (evalList z (p₀ :: rest)).get
                          (Fin.cast (evalList_length z (p₀ :: rest)).symm (permFun i)) := by
                      intro i
                      have h1 : (evalList z L).get (Fin.cast (evalList_length z L).symm i) =
                          (L.get i).map (MvPolynomial.eval z) := by
                        simp only [evalList, List.get_eq_getElem, List.getElem_map]; rfl
                      have h2 : (evalList z (p₀ :: rest)).get
                            (Fin.cast (evalList_length z (p₀ :: rest)).symm (permFun i)) =
                          ((p₀ :: rest).get (permFun i)).map (MvPolynomial.eval z) := by
                        simp only [evalList, List.get_eq_getElem, List.getElem_map]; rfl
                      rw [h1, h2, hperm_get i]
                    induction pts with
                    | nil =>
                      intro lo
                      simp only [mkSignTable, List.map_cons, List.map_nil, List.cons.injEq, and_true]
                      funext i; dsimp only [evalSigns]; rw [hget_z i]
                    | cons a xs ih =>
                      intro lo
                      simp only [mkSignTable, List.map_cons, List.cons.injEq, ih (some a), and_true]
                      exact ⟨funext fun i ↦ by dsimp only [evalSigns]; rw [hget_z i],
                             funext fun i ↦ by dsimp only [evalSigns]; rw [hget_z i]⟩
                  rw [evalSignTable, signTable, signTableAt, signTable, signTableAt, hroots_eq]
                  exact hmk (sortedList (allRoots (evalList z (p₀ :: rest)))) none
                rw [htr x, htr y]
                have hst_pr' : signTable (evalList x (p₀ :: rest)) =
                    (signTable (evalList y (p₀ :: rest))).map
                      (fun σ i ↦ σ (Fin.cast (by simp [evalList]) i)) := hst_pr
                rw [hst_pr', List.map_map]
                rfl
              -- Conclude: `E S ∩ { x | evalSignTable x L = τ }` is a finite union of
              -- `E S ∩ { x | evalSignTable x L_red = τ_red ∧ leadSigns x = s }`!
              let B : ℕ := 2 * (L_red.map Polynomial.natDegree).sum + 1
              let allPairs : Finset (List (Fin L_red.length → RealSign) × (Fin (p₀ :: rest).length → RealSign)) :=
                (finite_lists_length_le B).toFinset ×ˢ Finset.univ
              let goodPairs := allPairs.filter fun p ↦
                ∃ x ∈ E S, evalSignTable x L_red = p.1 ∧ leadSigns x = p.2 ∧ evalSignTable x L = τ
              have hEq_good : E S ∩ { x : Fin n → ℝ | evalSignTable x L = τ } =
                  ⋃ p ∈ goodPairs,
                    (E S ∩ { x | evalSignTable x L_red = p.1 } ∩ { x | leadSigns x = p.2 }) := by
                ext x
                simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop,
                  goodPairs, Finset.mem_filter, allPairs, Finset.mem_product, Set.Finite.mem_toFinset,
                  Finset.mem_univ, and_true]
                constructor
                · rintro ⟨hx, hτ⟩
                  refine ⟨(evalSignTable x L_red, leadSigns x),
                    ⟨evalSignTable_length_le x L_red, ⟨x, hx, rfl, rfl, hτ⟩⟩, ⟨hx, rfl⟩, rfl⟩
                · rintro ⟨p, ⟨_, ⟨y, hy, hy1, hy2, hyτ⟩⟩, ⟨hx, hx1⟩, hx2⟩
                  exact ⟨hx, (hdet x hx y hy (hx1.trans hy1.symm) (hx2.trans hy2.symm)).trans hyτ⟩
              rw [hEq_good]
              refine isSemialgebraic_biUnion goodPairs _ fun p _ ↦ ?_
              have hls_sa : IsSemialgebraic { x : Fin n → ℝ | leadSigns x = p.2 } := by
                have hEq : { x : Fin n → ℝ | leadSigns x = p.2 } =
                    ⋂ i ∈ (Finset.univ : Finset (Fin (p₀ :: rest).length)),
                      { x | realSign (MvPolynomial.eval x ((p₀ :: rest).get i).leadingCoeff) = p.2 i } := by
                  ext x; simp [leadSigns, funext_iff]
                rw [hEq]
                exact isSemialgebraic_biInter _ _ fun i _ ↦ isSemialgebraic_realSign _ _
              exact ((hE_sa S).inter (hred_sa p.1)).inter hls_sa
  intro L τ
  exact hind (maxDeg L) (countMaxDeg L) (sumDegBelowMax L) L le_rfl (fun _ ↦ le_rfl)
    (fun _ _ ↦ le_rfl) τ

/-! ### Section 4: Tarski–Seidenberg Projection Theorem -/

/-- Equivalence between `Fin (n + 1)` and `Option (Fin n)` placing `Fin.last n` at `none`. -/
def finSnocOptionEquiv (n : ℕ) : Fin (n + 1) ≃ Option (Fin n) where
  toFun := Fin.lastCases none some
  invFun := Option.elim' (Fin.last n) Fin.castSucc
  left_inv i := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  right_inv o := by cases o <;> simp

/-- Convert a multivariate polynomial in `n + 1` variables to a univariate polynomial in the last
variable over `MvPolynomial (Fin n) ℝ`. -/
noncomputable def mvPolyToUnivar {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ) :
    Polynomial (MvPolynomial (Fin n) ℝ) :=
  MvPolynomial.optionEquivLeft ℝ (Fin n) (MvPolynomial.rename (finSnocOptionEquiv n) p)

theorem eval_mvPolyToUnivar {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ)
    (x : Fin n → ℝ) (y : ℝ) :
    ((mvPolyToUnivar p).map (MvPolynomial.eval x)).eval y =
      MvPolynomial.eval (Fin.snoc x y) p := by
  rw [mvPolyToUnivar]
  have h1 : ∀ q : MvPolynomial (Option (Fin n)) ℝ,
      ((MvPolynomial.optionEquivLeft ℝ (Fin n) q).map (MvPolynomial.eval x)).eval y =
        MvPolynomial.eval (Option.elim' y x) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.optionEquivLeft_C]
    | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | mul_X p₁ o ih =>
      cases o with
      | none => simp [MvPolynomial.optionEquivLeft_X_none, ih]
      | some i => simp [MvPolynomial.optionEquivLeft_X_some, ih]
  rw [h1, MvPolynomial.eval_rename]
  congr 2
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [finSnocOptionEquiv]

/-- Collect all polynomials occurring in a `QFPoly n`. -/
@[simp]
def QFPoly.polys : ∀ {n : ℕ}, QFPoly n → List (MvPolynomial (Fin n) ℝ)
  | _, .eq0 p => [p]
  | _, .pos p => [p]
  | _, .top => []
  | _, .neg φ => φ.polys
  | _, .and φ ψ => φ.polys ++ ψ.polys

/-- Truth of `φ : QFPoly n` depends only on the signs of all polynomials in `φ.polys`. -/
private theorem QFPoly.eval_eq_of_signs_eq {n : ℕ} (φ : QFPoly n)
    {x y : Fin n → ℝ}
    (h : ∀ p ∈ φ.polys, realSign (MvPolynomial.eval x p) = realSign (MvPolynomial.eval y p)) :
    φ.eval x ↔ φ.eval y := by
  induction φ with
  | eq0 p =>
    have hp := h p (by simp)
    simp only [QFPoly.eval, ← realSign_eq_eq0, hp]
  | pos p =>
    have hp := h p (by simp)
    simp only [QFPoly.eval, ← realSign_eq_gt0, hp]
  | top => simp
  | neg ψ ih =>
    simpa using not_congr (ih fun p hp ↦ h p (by simpa using hp))
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simpa using and_congr
      (ih₁ fun p hp ↦ h p (by simp [hp]))
      (ih₂ fun p hp ↦ h p (by simp [hp]))

/-- **Tarski–Seidenberg Projection Theorem:**
For any semialgebraic subset `S ⊆ ℝ^{n+1}`, its projection `{ x : Fin n → ℝ | ∃ y, Fin.snoc x y ∈ S }`
onto `ℝ^n` is semialgebraic. -/
theorem exists_qfPoly_projection {n : ℕ} {S : Set (Fin (n + 1) → ℝ)} (hS : IsSemialgebraic S) :
    IsSemialgebraic { x : Fin n → ℝ | ∃ y : ℝ, Fin.snoc x y ∈ S } := by
  classical
  obtain ⟨φ, hφ⟩ := hS
  let L : List (Polynomial (MvPolynomial (Fin n) ℝ)) := φ.polys.map mvPolyToUnivar
  let B : ℕ := 2 * (L.map Polynomial.natDegree).sum + 1
  let allTables := (finite_lists_length_le (α := Fin L.length → RealSign) B).toFinset
  let goodTables := allTables.filter fun τ ↦
    ∃ x : Fin n → ℝ, evalSignTable x L = τ ∧ ∃ y : ℝ, φ.eval (Fin.snoc x y)
  have hEq : { x : Fin n → ℝ | ∃ y : ℝ, Fin.snoc x y ∈ S } =
      ⋃ τ ∈ goodTables, { x : Fin n → ℝ | evalSignTable x L = τ } := by
    ext x
    simp only [Set.mem_ofPred_eq, hφ, Set.mem_iUnion, exists_prop, goodTables, Finset.mem_filter,
      allTables, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨evalSignTable x L, ⟨evalSignTable_length_le x L, ⟨x, rfl, y, hy⟩⟩, rfl⟩
    · rintro ⟨τ, ⟨_, ⟨x', hx'τ, y', hy'⟩⟩, hxτ⟩
      have hst_eq : evalSignTable x L = evalSignTable x' L := hxτ.trans hx'τ.symm
      -- `y'` realizes some column `σ ∈ evalSignTable x' L = evalSignTable x L`!
      let σ : Fin L.length → RealSign := fun i ↦
        realSign (((L.get i).map (MvPolynomial.eval x')).eval y')
      have hσ_mem' : σ ∈ evalSignTable x' L := by
        have hmem : (fun i : Fin (evalList x' L).length ↦
            realSign (((evalList x' L).get i).eval y')) ∈ signTable (evalList x' L) :=
          (mem_signTable_iff _ _).mpr ⟨y', rfl⟩
        simp only [evalSignTable, List.mem_map]
        refine ⟨_, hmem, funext fun i ↦ ?_⟩
        change realSign (((evalList x' L)[i.1]'(by simp [evalList])).eval y') =
          realSign (((L[i.1]'i.2).map (MvPolynomial.eval x')).eval y')
        simp only [evalList, List.getElem_map]
      rw [← hst_eq] at hσ_mem'
      simp only [evalSignTable, List.mem_map] at hσ_mem'
      obtain ⟨σ₀, hσ₀_mem, hσ₀_eq⟩ := hσ_mem'
      obtain ⟨y, hy_signs⟩ := (mem_signTable_iff (evalList x L) σ₀).mp hσ₀_mem
      refine ⟨y, (QFPoly.eval_eq_of_signs_eq φ ?_).mpr hy'⟩
      intro p hp
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hp
      let i : Fin L.length := ⟨k.1, by simp [L]⟩
      have h1 := congrFun hσ₀_eq i
      have h2 := congrFun hy_signs (Fin.cast (evalList_length x L).symm i)
      rw [← h2] at h1
      have h1' : realSign (((L.get i).map (MvPolynomial.eval x)).eval y) =
          realSign (((L.get i).map (MvPolynomial.eval x')).eval y') := by
        have hget : (evalList x L).get (Fin.cast (evalList_length x L).symm i) =
            (L.get i).map (MvPolynomial.eval x) := by
          change (evalList x L)[i.1]'(by simp [evalList]) = (L[i.1]'i.2).map (MvPolynomial.eval x)
          simp only [evalList, List.getElem_map]
        simpa only [evalSigns, hget, σ] using h1
      have hL_i : L.get i = mvPolyToUnivar (φ.polys.get k) := by simp [L, i]
      rw [hL_i, eval_mvPolyToUnivar, eval_mvPolyToUnivar] at h1'
      exact h1'
  rw [hEq]
  exact isSemialgebraic_biUnion goodTables _ fun τ _ ↦ cohen_hormander L τ

/-! ### Section 5: Ordered-ring language `realORingLang` and o-minimality of `ℝ` -/

/-- Function symbols of the ordered-ring language `(0, 1, -, +, *)`. -/
inductive ORingFunc : ℕ → Type
  | zero : ORingFunc 0
  | one : ORingFunc 0
  | neg : ORingFunc 1
  | add : ORingFunc 2
  | mul : ORingFunc 2

/-- Relation symbols of the ordered-ring language: a single binary `≤`. -/
inductive ORingRel : ℕ → Type
  | le : ORingRel 2

/-- The first-order language of ordered rings `(0, 1, -, +, *, ≤)`. -/
def realORingLang : Language.{0, 0} where
  Functions := ORingFunc
  Relations := ORingRel

instance : realORingLang.IsOrdered where
  leSymb := ORingRel.le

/-- Standard ordered-ring structure on `ℝ`. -/
instance realORingStructure : realORingLang.Structure ℝ where
  funMap
    | .zero, _ => (0 : ℝ)
    | .one, _ => (1 : ℝ)
    | .neg, v => -(v 0)
    | .add, v => v 0 + v 1
    | .mul, v => v 0 * v 1
  RelMap
    | .le, v => v 0 ≤ v 1

instance : realORingLang.OrderedStructure ℝ where
  relMap_leSymb _ := Iff.rfl

/-- Every term in `realORingLang[[ℝ]]` over `Fin n` evaluates as a real multivariate polynomial. -/
private theorem term_realize_eq_mvPolynomial {n : ℕ}
    (t : realORingLang[[(Set.univ : Set ℝ)]].Term (Fin n)) :
    ∃ p : MvPolynomial (Fin n) ℝ, ∀ x : Fin n → ℝ, t.realize x = MvPolynomial.eval x p := by
  induction t with
  | var i => exact ⟨MvPolynomial.X i, fun x ↦ by simp⟩
  | @func l f ts ih =>
    cases f with
    | inl f =>
      cases f with
      | zero => exact ⟨0, fun x ↦ by simp only [map_zero]; rfl⟩
      | one => exact ⟨1, fun x ↦ by simp only [map_one]; rfl⟩
      | neg =>
        obtain ⟨p, hp⟩ := ih 0
        exact ⟨-p, fun x ↦ by
          simp only [map_neg]
          exact congrArg Neg.neg (hp x)⟩
      | add =>
        obtain ⟨p₁, h₁⟩ := ih 0
        obtain ⟨p₂, h₂⟩ := ih 1
        exact ⟨p₁ + p₂, fun x ↦ by
          simp only [map_add]
          exact congrArg₂ HAdd.hAdd (h₁ x) (h₂ x)⟩
      | mul =>
        obtain ⟨p₁, h₁⟩ := ih 0
        obtain ⟨p₂, h₂⟩ := ih 1
        exact ⟨p₁ * p₂, fun x ↦ by
          simp only [map_mul]
          exact congrArg₂ HMul.hMul (h₁ x) (h₂ x)⟩
    | inr c =>
      cases l with
      | zero =>
        exact ⟨MvPolynomial.C (c : (Set.univ : Set ℝ)).1, fun x ↦ by
          simp only [MvPolynomial.eval_C]; rfl⟩
      | succ _ => exact c.elim

/-- Every `realORingLang[[ℝ]]`-bounded formula defines a semialgebraic set. -/
private theorem boundedFormula_isSemialgebraic :
    ∀ {m k : ℕ} (φ : realORingLang[[(Set.univ : Set ℝ)]].BoundedFormula (Fin m) k),
      IsSemialgebraic { z : Fin (m + k) → ℝ |
        φ.Realize (fun i : Fin m ↦ z ⟨i.1, by omega⟩) (fun j : Fin k ↦ z ⟨m + j.1, by omega⟩) }
  | m, k, .falsum => by
    convert isSemialgebraic_empty (n := m + k) using 1
    ext z; simp [BoundedFormula.Realize]
  | m, k, .equal t₁ t₂ => by
    let e : Fin m ⊕ Fin k ≃ Fin (m + k) := finSumFinEquiv
    obtain ⟨p₁, h₁⟩ := term_realize_eq_mvPolynomial (t₁.relabel e)
    obtain ⟨p₂, h₂⟩ := term_realize_eq_mvPolynomial (t₂.relabel e)
    convert isSemialgebraic_eq0 (p₁ - p₂) using 1
    ext z
    have hcomp : z ∘ e = Sum.elim (fun i : Fin m ↦ z ⟨i.1, by omega⟩)
        (fun j : Fin k ↦ z ⟨m + j.1, by omega⟩) := by
      funext u; cases u <;> simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, e,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] <;> congr 1
    have ht1 : t₁.realize (Sum.elim (fun i : Fin m ↦ z ⟨i.1, by omega⟩)
        (fun j : Fin k ↦ z ⟨m + j.1, by omega⟩)) = MvPolynomial.eval z p₁ := by
      rw [← h₁ z, Term.realize_relabel, hcomp]
    have ht2 : t₂.realize (Sum.elim (fun i : Fin m ↦ z ⟨i.1, by omega⟩)
        (fun j : Fin k ↦ z ⟨m + j.1, by omega⟩)) = MvPolynomial.eval z p₂ := by
      rw [← h₂ z, Term.realize_relabel, hcomp]
    change (t₁.realize _ = t₂.realize _) ↔ MvPolynomial.eval z (p₁ - p₂) = 0
    rw [ht1, ht2, map_sub, sub_eq_zero]
  | m, k, .rel r ts => by
    cases r with
    | inr r => exact r.elim
    | inl r =>
      cases r with
      | le =>
        let e : Fin m ⊕ Fin k ≃ Fin (m + k) := finSumFinEquiv
        obtain ⟨p₀, h₀⟩ := term_realize_eq_mvPolynomial ((ts 0).relabel e)
        obtain ⟨p₁, h₁⟩ := term_realize_eq_mvPolynomial ((ts 1).relabel e)
        convert (isSemialgebraic_pos (p₀ - p₁)).compl using 1
        ext z
        have hcomp : z ∘ e = Sum.elim (fun i : Fin m ↦ z ⟨i.1, by omega⟩)
            (fun j : Fin k ↦ z ⟨m + j.1, by omega⟩) := by
          funext u; cases u <;> simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, e,
            finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] <;> congr 1
        have ht0 : (ts 0).realize (Sum.elim (fun i : Fin m ↦ z ⟨i.1, by omega⟩)
            (fun j : Fin k ↦ z ⟨m + j.1, by omega⟩)) = MvPolynomial.eval z p₀ := by
          rw [← h₀ z, Term.realize_relabel, hcomp]
        have ht1 : (ts 1).realize (Sum.elim (fun i : Fin m ↦ z ⟨i.1, by omega⟩)
            (fun j : Fin k ↦ z ⟨m + j.1, by omega⟩)) = MvPolynomial.eval z p₁ := by
          rw [← h₁ z, Term.realize_relabel, hcomp]
        change ((ts 0).realize _ ≤ (ts 1).realize _) ↔ ¬ (0 < MvPolynomial.eval z (p₀ - p₁))
        rw [ht0, ht1, map_sub, not_lt, sub_nonpos]
  | m, k, .imp φ₁ φ₂ => by
    have h₁ := boundedFormula_isSemialgebraic φ₁
    have h₂ := boundedFormula_isSemialgebraic φ₂
    convert h₁.compl.union h₂ using 1
    ext z; simp [imp_iff_not_or]
  | m, k, .all φ => by
    have hφ := boundedFormula_isSemialgebraic φ
    have hproj := exists_qfPoly_projection hφ.compl
    convert hproj.compl using 1
    ext z
    have hsnoc : ∀ y : ℝ,
        (fun i : Fin m ↦ Fin.snoc (α := fun _ ↦ ℝ) z y (⟨i.1, by have := i.2; omega⟩ : Fin (m + k + 1))) =
          (fun i : Fin m ↦ z ⟨i.1, by have := i.2; omega⟩) ∧
        (fun j : Fin (k + 1) ↦ Fin.snoc (α := fun _ ↦ ℝ) z y (⟨m + j.1, by have := j.2; omega⟩ : Fin (m + k + 1))) =
          Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin k ↦ z ⟨m + j.1, by have := j.2; omega⟩) y := by
      intro y
      constructor
      · funext i
        have hi : i.1 < m + k := by have := i.2; omega
        have : (⟨i.1, by omega⟩ : Fin (m + k + 1)) = Fin.castSucc ⟨i.1, hi⟩ := rfl
        rw [this, Fin.snoc_castSucc]
      · funext j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · have : (⟨m + (Fin.last k).1, by omega⟩ : Fin (m + k + 1)) = Fin.last (m + k) :=
            Fin.ext (by simp)
          rw [this, Fin.snoc_last, Fin.snoc_last]
        · have hj : m + j'.1 < m + k := by have := j'.2; omega
          have : (⟨m + j'.castSucc.1, by omega⟩ : Fin (m + k + 1)) =
              Fin.castSucc ⟨m + j'.1, hj⟩ := rfl
          rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [Set.mem_ofPred_eq, BoundedFormula.realize_all, Set.mem_compl_iff]
    change (∀ a : ℝ, _) ↔ ¬ (∃ y : ℝ, ¬ _)
    push Not
    constructor
    · intro h y; have ⟨h1, h2⟩ := hsnoc y; show φ.Realize _ _; rw [h1, h2]; exact h y
    · intro h y; have ⟨h1, h2⟩ := hsnoc y; have hy : φ.Realize _ _ := h y; rwa [h1, h2] at hy

/-- Every multivariate polynomial over `ℝ` is realized by a `realORingLang[[ℝ]]`-term. -/
private theorem mvPolynomial_exists_term {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ∃ t : realORingLang[[(Set.univ : Set ℝ)]].Term (Fin n),
      ∀ x : Fin n → ℝ, t.realize x = MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨(realORingLang.con (⟨a, trivial⟩ : (Set.univ : Set ℝ))).term, fun x ↦ ?_⟩
    rw [Term.realize_con, MvPolynomial.eval_C]
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨t₁, h₁⟩ := ih₁
    obtain ⟨t₂, h₂⟩ := ih₂
    refine ⟨Term.func (Sum.inl ORingFunc.add) ![t₁, t₂], fun x ↦ ?_⟩
    simp only [map_add]
    change t₁.realize x + t₂.realize x = MvPolynomial.eval x p₁ + MvPolynomial.eval x p₂
    rw [h₁, h₂]
  | mul_X p₁ i ih =>
    obtain ⟨t₁, h₁⟩ := ih
    refine ⟨Term.func (Sum.inl ORingFunc.mul) ![t₁, Term.var i], fun x ↦ ?_⟩
    simp only [map_mul, MvPolynomial.eval_X]
    change t₁.realize x * x i = MvPolynomial.eval x p₁ * x i
    rw [h₁]

/-- **Tarski–Seidenberg Quantifier Elimination over `ℝ`:**
A subset `S ⊆ ℝ^n` is first-order definable with real parameters in `realORingLang` if and only
if it is semialgebraic (`IsSemialgebraic S`). -/
theorem definable_iff_isSemialgebraic {n : ℕ} {S : Set (Fin n → ℝ)} :
    (Set.univ : Set ℝ).Definable realORingLang S ↔ IsSemialgebraic S := by
  constructor
  · rintro ⟨φ, hφ⟩
    have h := boundedFormula_isSemialgebraic (m := n) (k := 0) φ
    convert h using 1
    ext z
    have h1 : (fun i : Fin n ↦ z ⟨i.1, by omega⟩) = z := funext fun _ ↦ rfl
    have h2 : (fun j : Fin 0 ↦ z ⟨n + j.1, by omega⟩) = default := funext fun j ↦ Fin.elim0 j
    change z ∈ S ↔ BoundedFormula.Realize φ
      (fun i : Fin n ↦ z ⟨i.1, by omega⟩) (fun j : Fin 0 ↦ z ⟨n + j.1, by omega⟩)
    rw [h1, h2, hφ, Set.mem_ofPred_eq, Formula.Realize]
    exact Iff.of_eq (congrArg (BoundedFormula.Realize φ z) (Subsingleton.elim _ _))
  · rintro ⟨φ, hφ⟩
    have hdef : ∀ ψ : QFPoly n,
        (Set.univ : Set ℝ).Definable realORingLang { x : Fin n → ℝ | ψ.eval x } := by
      intro ψ
      induction ψ with
      | eq0 p =>
        obtain ⟨t, ht⟩ := mvPolynomial_exists_term p
        let zt : realORingLang[[(Set.univ : Set ℝ)]].Term (Fin n ⊕ Fin 0) :=
          Term.func (Sum.inl (ORingFunc.zero : realORingLang.Functions 0)) Fin.elim0
        refine ⟨Term.bdEqual (t.relabel Sum.inl) zt, ?_⟩
        ext x
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, QFPoly.eval, Formula.Realize,
          BoundedFormula.realize_bdEqual, Term.realize_relabel]
        have h1 : ∀ d : Fin 0 → ℝ, Term.realize (Sum.elim x d ∘ Sum.inl) t = MvPolynomial.eval x p := fun d ↦ by
          have hcomp : Sum.elim x d ∘ Sum.inl = x := funext fun _ ↦ rfl
          rw [hcomp, ht]
        have h2 : ∀ d : Fin 0 → ℝ, Term.realize (Sum.elim x d) zt = 0 := fun _ ↦ rfl
        rw [h1 _, h2 _]
      | pos p =>
        obtain ⟨t, ht⟩ := mvPolynomial_exists_term p
        let zt : realORingLang[[(Set.univ : Set ℝ)]].Term (Fin n ⊕ Fin 0) :=
          Term.func (Sum.inl (ORingFunc.zero : realORingLang.Functions 0)) Fin.elim0
        let leSym : realORingLang[[(Set.univ : Set ℝ)]].Relations 2 :=
          Sum.inl (ORingRel.le : realORingLang.Relations 2)
        refine ⟨∼(BoundedFormula.rel leSym ![t.relabel Sum.inl, zt]), ?_⟩
        ext x
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, QFPoly.eval, Formula.Realize,
          BoundedFormula.realize_not]
        have hrel : ∀ d : Fin 0 → ℝ,
            (BoundedFormula.rel leSym ![t.relabel Sum.inl, zt]).Realize x d ↔
              MvPolynomial.eval x p ≤ 0 := fun d ↦ by
          change (t.relabel Sum.inl).realize (Sum.elim x d) ≤ (0 : ℝ) ↔ _
          rw [Term.realize_relabel]
          have hcomp : Sum.elim x d ∘ Sum.inl = x := funext fun _ ↦ rfl
          rw [hcomp, ht]
        rw [hrel _, not_le]
      | top =>
        refine ⟨∼BoundedFormula.falsum, ?_⟩
        ext x; simp [Formula.Realize, BoundedFormula.Realize]
      | neg ψ ih =>
        convert ih.compl using 1
        ext x; simp
      | and ψ₁ ψ₂ ih₁ ih₂ =>
        convert ih₁.inter ih₂ using 1
        ext x; simp
    convert hdef φ using 1
    ext x; exact hφ x

/-- **O-minimality of the real ordered field:** `(ℝ, +, *, -, 0, 1, ≤)` is an o-minimal structure. -/
theorem real_isOMinimalStructure : IsOMinimalStructure realORingLang ℝ := by
  classical
  intro s hs
  have hs_sa : IsSemialgebraic { v : Fin 1 → ℝ | v 0 ∈ s } :=
    definable_iff_isSemialgebraic.mp hs
  obtain ⟨φ, hφ⟩ := hs_sa
  let ps : List ℝ[X] := φ.polys.map fun p ↦
    (mvPolyToUnivar (n := 0) p).map (MvPolynomial.eval Fin.elim0)
  let R := allRoots ps
  let k := R.card
  let a : Fin k ↪o ℝ := R.orderEmbOfFin rfl
  let loOpt (j : Fin (k + 1)) : Option ℝ :=
    if h0 : j.1 = 0 then none else some (a ⟨j.1 - 1, by omega⟩)
  let hiOpt (j : Fin (k + 1)) : Option ℝ :=
    if hlt : j.1 < k then some (a ⟨j.1, hlt⟩) else none
  let allPieces : Finset (Piece ℝ) :=
    (Finset.univ.image fun i : Fin k ↦ Piece.point (a i)) ∪
    (Finset.univ.image fun j : Fin (k + 1) ↦ Piece.interval (loOpt j) (hiOpt j))
  have hconst : ∀ q ∈ allPieces, ∀ x ∈ q.carrier, ∀ y ∈ q.carrier, x ∈ s ↔ y ∈ s := by
    intro q hq x hx y hy
    rcases Finset.mem_union.mp hq with hpt | hint
    · rcases Finset.mem_image.mp hpt with ⟨i, _, rfl⟩
      have hx' : x = a i := hx
      have hy' : y = a i := hy
      rw [hx', hy']
    · rcases Finset.mem_image.mp hint with ⟨j, _, rfl⟩
      have hx_s : x ∈ s ↔ φ.eval (Fin.snoc (α := fun _ ↦ ℝ) Fin.elim0 x) := by
        have h := hφ (Fin.snoc (α := fun _ ↦ ℝ) Fin.elim0 x)
        change Fin.snoc (α := fun _ ↦ ℝ) Fin.elim0 x (Fin.last 0) ∈ s ↔ _ at h
        rwa [Fin.snoc_last] at h
      have hy_s : y ∈ s ↔ φ.eval (Fin.snoc (α := fun _ ↦ ℝ) Fin.elim0 y) := by
        have h := hφ (Fin.snoc (α := fun _ ↦ ℝ) Fin.elim0 y)
        change Fin.snoc (α := fun _ ↦ ℝ) Fin.elim0 y (Fin.last 0) ∈ s ↔ _ at h
        rwa [Fin.snoc_last] at h
      rw [hx_s, hy_s]
      apply QFPoly.eval_eq_of_signs_eq φ
      intro p hp
      let f : ℝ[X] := (mvPolyToUnivar (n := 0) p).map (MvPolynomial.eval Fin.elim0)
      have hf_mem : f ∈ ps := List.mem_map.mpr ⟨p, hp, rfl⟩
      rw [← eval_mvPolyToUnivar p Fin.elim0 x, ← eval_mvPolyToUnivar p Fin.elim0 y]
      change realSign (f.eval x) = realSign (f.eval y)
      by_cases hf0 : f = 0
      · rw [hf0, Polynomial.eval_zero, Polynomial.eval_zero]
      · apply realSign_eval_eq_of_no_roots
        intro t ⟨ht1, ht2⟩ hft
        have htR : t ∈ R := mem_allRoots_iff.mpr ⟨f, hf_mem, hf0, hft⟩
        have htR' : t ∈ (R : Set ℝ) := htR
        rw [← Finset.range_orderEmbOfFin R rfl] at htR'
        obtain ⟨r, rfl⟩ := htR'
        by_cases hrj : r.1 < j.1
        · have h0 : j.1 ≠ 0 := by omega
          have hlo : loOpt j = some (a ⟨j.1 - 1, by omega⟩) := by simp only [loOpt, dite_eq_right h0]
          have hle : a r ≤ a ⟨j.1 - 1, by omega⟩ := a.monotone (Fin.mk_le_mk.mpr (by omega))
          have hxlo : a ⟨j.1 - 1, by omega⟩ < x := by
            rw [hlo] at hx; cases hhi : hiOpt j <;> rw [hhi] at hx; exact hx; exact hx.1
          have hylo : a ⟨j.1 - 1, by omega⟩ < y := by
            rw [hlo] at hy; cases hhi : hiOpt j <;> rw [hhi] at hy; exact hy; exact hy.1
          exact not_lt_of_ge ht1 (lt_of_le_of_lt hle (lt_min hxlo hylo))
        · have hjlt : j.1 < k := by omega
          have hhi : hiOpt j = some (a ⟨j.1, hjlt⟩) := by simp only [hiOpt, dite_eq_left hjlt]
          have hle : a ⟨j.1, hjlt⟩ ≤ a r := a.monotone (Fin.mk_le_mk.mpr (by omega))
          have hxhi : x < a ⟨j.1, hjlt⟩ := by
            rw [hhi] at hx; cases hlo : loOpt j <;> rw [hlo] at hx; exact hx; exact hx.2
          have hyhi : y < a ⟨j.1, hjlt⟩ := by
            rw [hhi] at hy; cases hlo : loOpt j <;> rw [hlo] at hy; exact hy; exact hy.2
          exact not_lt_of_ge ht2 (lt_of_lt_of_le (max_lt hxhi hyhi) hle)
  have hcover : ∀ x : ℝ, ∃ q ∈ allPieces, x ∈ q.carrier := by
    intro x
    by_cases hxR : x ∈ R
    · have hxR' : x ∈ (R : Set ℝ) := hxR
      rw [← Finset.range_orderEmbOfFin R rfl] at hxR'
      obtain ⟨i, hi⟩ := hxR'
      exact ⟨Piece.point (a i),
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hi.symm⟩
    · let below := Finset.univ.filter fun i : Fin k ↦ a i < x
      let j : Fin (k + 1) := ⟨below.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ below)⟩
      have hbelow_iff : ∀ i : Fin k, i ∈ below ↔ i.1 < j.1 := by
        intro i
        have hdown : ∀ i₁ i₂ : Fin k, i₁.1 ≤ i₂.1 → i₂ ∈ below → i₁ ∈ below := fun i₁ i₂ hle h2 ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_le_of_lt (a.monotone hle) (Finset.mem_filter.mp h2).2⟩
        constructor
        · intro hi
          have hsub : Finset.univ.filter (fun t : Fin k ↦ t.1 ≤ i.1) ⊆ below :=
            fun t ht ↦ hdown t i (Finset.mem_filter.mp ht).2 hi
          have hle := Finset.card_le_card hsub
          have hcard : (Finset.univ.filter (fun t : Fin k ↦ t.1 ≤ i.1)).card = i.1 + 1 := by
            have hbi : Finset.univ.filter (fun t : Fin k ↦ t.1 ≤ i.1) =
                (Finset.range (i.1 + 1)).attach.image fun t ↦ ⟨t.1, by
                  have := Finset.mem_range.mp t.2; omega⟩ := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              constructor
              · intro ht; exact ⟨t.1, by omega, rfl⟩
              · rintro ⟨u, hu, heq⟩; have := congrArg Fin.val heq; dsimp at this; omega
            rw [hbi, Finset.card_image_of_injective _ (fun u v h ↦ by
              ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
          dsimp only [j]; omega
        · intro hlt
          by_contra hi
          have hsub : below ⊆ Finset.univ.filter (fun t : Fin k ↦ t.1 < i.1) := by
            intro t ht
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hge; push Not at hge
            exact hi (hdown i t hge ht)
          have hle := Finset.card_le_card hsub
          have hcard : (Finset.univ.filter (fun t : Fin k ↦ t.1 < i.1)).card = i.1 := by
            have hbi : Finset.univ.filter (fun t : Fin k ↦ t.1 < i.1) =
                (Finset.range i.1).attach.image fun t ↦ ⟨t.1, by
                  have := Finset.mem_range.mp t.2; omega⟩ := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              constructor
              · intro ht; exact ⟨t.1, ht, rfl⟩
              · rintro ⟨u, hu, heq⟩; have := congrArg Fin.val heq; dsimp at this; omega
            rw [hbi, Finset.card_image_of_injective _ (fun u v h ↦ by
              ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
          dsimp only [j] at hlt; omega
      refine ⟨Piece.interval (loOpt j) (hiOpt j),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)), ?_⟩
      have hlo_lt : ∀ h0 : j.1 ≠ 0, a ⟨j.1 - 1, by omega⟩ < x := fun h0 ↦
        (Finset.mem_filter.mp ((hbelow_iff ⟨j.1 - 1, by omega⟩).mpr (by dsimp; omega))).2
      have hhi_gt : ∀ hlt : j.1 < k, x < a ⟨j.1, hlt⟩ := fun hlt ↦ by
        have hnot : ¬ a ⟨j.1, hlt⟩ < x := fun hc ↦ by
          have := (hbelow_iff ⟨j.1, hlt⟩).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
          dsimp at this; omega
        have hne : a ⟨j.1, hlt⟩ ≠ x := fun hc ↦
          hxR (hc ▸ Finset.orderEmbOfFin_mem R rfl ⟨j.1, hlt⟩)
        exact lt_of_le_of_ne (not_lt.mp hnot) hne.symm
      by_cases h0 : j.1 = 0 <;> by_cases hlt : j.1 < k
      · simp only [loOpt, hiOpt, dite_eq_left h0, dite_eq_left hlt, Piece.carrier, Set.mem_Iio]
        exact hhi_gt hlt
      · simp only [loOpt, hiOpt, dite_eq_left h0, dite_eq_right hlt, Piece.carrier, Set.mem_univ]
      · simp only [loOpt, hiOpt, dite_eq_right h0, dite_eq_left hlt, Piece.carrier, Set.mem_Ioo]
        exact ⟨hlo_lt h0, hhi_gt hlt⟩
      · simp only [loOpt, hiOpt, dite_eq_right h0, dite_eq_right hlt, Piece.carrier, Set.mem_Ioi]
        exact hlo_lt h0
  refine ⟨allPieces.filter fun q ↦ q.carrier ⊆ s, ?_⟩
  ext x
  simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop]
  constructor
  · intro hx
    obtain ⟨q, hq, hxq⟩ := hcover x
    exact ⟨q, ⟨hq, fun y hy ↦ (hconst q hq x hxq y hy).mp hx⟩, hxq⟩
  · rintro ⟨q, ⟨_, hsub⟩, hxq⟩
    exact hsub hxq

/-- **Uniform Frontier Bound on `ℝ`:** Every definable family `A ⊆ ℝ^m × ℝ` has uniformly bounded
1D fiber frontier size, bounded directly by the total `y`-degree of its semialgebraic polynomials. -/
theorem real_hasUniformFrontierBound : HasUniformFrontierBound realORingLang ℝ := by
  intro m A hA
  have hA_snoc : (Set.univ : Set ℝ).Definable realORingLang
      { z : Fin (m + 1) → ℝ | (Fin.init z, z (Fin.last m)) ∈ A } := by
    refine definable_iff_snoc.mpr ?_
    convert hA using 1
    ext v; simp [Fin.init_snoc, Fin.snoc_last]
  obtain ⟨φ, hφ⟩ := definable_iff_isSemialgebraic.mp hA_snoc
  let L : List (Polynomial (MvPolynomial (Fin m) ℝ)) := φ.polys.map mvPolyToUnivar
  refine ⟨(L.map Polynomial.natDegree).sum, fun x ↦ ?_⟩
  have hsub : frontier { y : ℝ | (x, y) ∈ A } ⊆ (allRoots (evalList x L) : Set ℝ) := by
    intro y hy
    by_contra hy_not
    -- Since `y ∉ allRoots (evalList x L)`, there is an open interval `Ioo u v ∋ y` disjoint
    -- from `allRoots (evalList x L)`, on which membership in `{ t | (x, t) ∈ A }` is constant!
    have hclosed : IsClosed (allRoots (evalList x L) : Set ℝ) :=
      (allRoots (evalList x L)).finite_toSet.isClosed
    have hnhds : (allRoots (evalList x L) : Set ℝ)ᶜ ∈ 𝓝 y :=
      hclosed.isOpen_compl.mem_nhds hy_not
    obtain ⟨u, v, ⟨hu, hv⟩, huv⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
    have hconst : ∀ t ∈ Ioo u v, (x, t) ∈ A ↔ (x, y) ∈ A := by
      intro t ht
      have ht_iff : (x, t) ∈ A ↔ φ.eval (Fin.snoc x t) := by
        simpa using hφ (Fin.snoc x t)
      have hy_iff : (x, y) ∈ A ↔ φ.eval (Fin.snoc x y) := by
        simpa using hφ (Fin.snoc x y)
      rw [ht_iff, hy_iff]
      apply QFPoly.eval_eq_of_signs_eq φ
      intro p hp
      rw [← eval_mvPolyToUnivar p x t, ← eval_mvPolyToUnivar p x y]
      set f := (mvPolyToUnivar p).map (MvPolynomial.eval x)
      by_cases hf0 : f = 0
      · rw [hf0, Polynomial.eval_zero, Polynomial.eval_zero]
      · apply realSign_eval_eq_of_no_roots
        intro w ⟨hw1, hw2⟩ hfw
        have hw_Ioo : w ∈ Ioo u v :=
          ⟨lt_of_lt_of_le (lt_min ht.1 hu) hw1, lt_of_le_of_lt hw2 (max_lt ht.2 hv)⟩
        have hw_mem : w ∈ allRoots (evalList x L) :=
          mem_allRoots_iff.mpr ⟨f, List.mem_map.mpr ⟨mvPolyToUnivar p,
            List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩, hf0, hfw⟩
        exact huv hw_Ioo hw_mem
    by_cases hyA : (x, y) ∈ A
    · have hsub_A : Ioo u v ⊆ { t : ℝ | (x, t) ∈ A } := fun t ht ↦ (hconst t ht).mpr hyA
      have hint : y ∈ interior { t : ℝ | (x, t) ∈ A } :=
        mem_interior.mpr ⟨Ioo u v, hsub_A, isOpen_Ioo, ⟨hu, hv⟩⟩
      exact hy.2 hint
    · have hsub_Ac : Ioo u v ⊆ { t : ℝ | (x, t) ∈ A }ᶜ := fun t ht hA' ↦ hyA ((hconst t ht).mp hA')
      obtain ⟨w, hw_Ioo, hwA⟩ := mem_closure_iff.mp hy.1 (Ioo u v) isOpen_Ioo ⟨hu, hv⟩
      exact hsub_Ac hw_Ioo hwA
  calc (frontier { y : ℝ | (x, y) ∈ A }).ncard
      ≤ ((allRoots (evalList x L) : Set ℝ)).ncard :=
        Set.ncard_le_ncard hsub (allRoots (evalList x L)).finite_toSet
    _ = (allRoots (evalList x L)).card := Set.ncard_coe_finset _
    _ ≤ ((evalList x L).map Polynomial.natDegree).sum := allRoots_card_le _
    _ ≤ (L.map Polynomial.natDegree).sum := by
        clear hsub
        induction L with
        | nil => simp [evalList]
        | cons p ps ih =>
          simp only [evalList, List.map_cons, List.sum_cons] at ih ⊢
          exact Nat.add_le_add Polynomial.natDegree_map_le ih

end HigherToposTheory.RealSemialgebraic
