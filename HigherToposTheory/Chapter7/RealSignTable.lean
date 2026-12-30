module

public import Mathlib.Analysis.Polynomial.Order
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Univariate real polynomial sign tables, pseudo-division, and Cohen–Hörmander determinism

This module provides the univariate real-algebraic core for Tarski–Seidenberg quantifier
elimination over `ℝ`:

1. `RealSign` (`lt0`, `eq0`, `gt0`) and `realSign : ℝ → RealSign`.
2. `allRoots fs`, `mkSignTable fs pts lo`, `signTableAt R fs`, `signTable fs`, and
   `mem_signTable_iff` / `signTable_length_le`.
3. Combinatorial sign-table compression `compressTable` and `compressTable_signTableAt`.
4. Ring-theoretic polynomial pseudo-division `pseudoModWithExp` over any commutative ring `R`.
5. The Cohen–Hörmander univariate determinism lemma `signTable_eq_of_reduced_eq`: if two lists
   of real polynomials `f₀ :: rest_f` and `g₀ :: rest_g` (`deg f₀ = deg g₀ ≥ 1`) have matching
   zero/nonzero patterns, matching leading-coefficient signs, and matching reduced sign tables
   (for `f₀'`, `rest`, and pseudo-remainders), then `signTable (f₀ :: rest_f) = signTable (g₀ :: rest_g)`.
-/

@[expose] public section

open Set Polynomial
open scoped Polynomial

namespace HigherToposTheory.RealSemialgebraic

/-! ### Section 1: Signs of real numbers -/

/-- Three-valued sign of a real number. -/
inductive RealSign : Type
  | lt0
  | eq0
  | gt0
  deriving DecidableEq

instance : Fintype RealSign where
  elems := {.lt0, .eq0, .gt0}
  complete := fun x ↦ by cases x <;> simp

/-- The sign of a real number. -/
noncomputable def realSign (x : ℝ) : RealSign :=
  if x < 0 then .lt0 else if x = 0 then .eq0 else .gt0

theorem realSign_eq_lt0 {x : ℝ} : realSign x = .lt0 ↔ x < 0 := by
  unfold realSign
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨(fun h ↦ by cases h), fun h ↦ absurd h h1⟩
  · exact ⟨(fun h ↦ by cases h), fun h ↦ absurd h h1⟩

theorem realSign_eq_eq0 {x : ℝ} : realSign x = .eq0 ↔ x = 0 := by
  unfold realSign
  split_ifs with h1 h2
  · exact ⟨(fun h ↦ by cases h), fun h ↦ by linarith⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · exact ⟨(fun h ↦ by cases h), fun h ↦ absurd h h2⟩

theorem realSign_eq_gt0 {x : ℝ} : realSign x = .gt0 ↔ 0 < x := by
  unfold realSign
  split_ifs with h1 h2
  · exact ⟨(fun h ↦ by cases h), fun h ↦ by linarith⟩
  · exact ⟨(fun h ↦ by cases h), fun h ↦ by linarith⟩
  · exact ⟨fun _ ↦ lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2), fun _ ↦ rfl⟩

/-- Sign multiplication. -/
def RealSign.mul : RealSign → RealSign → RealSign
  | .eq0, _ => .eq0
  | _, .eq0 => .eq0
  | .gt0, s => s
  | .lt0, .gt0 => .lt0
  | .lt0, .lt0 => .gt0

theorem realSign_mul (x y : ℝ) : realSign (x * y) = (realSign x).mul (realSign y) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [realSign_eq_lt0.mpr hx, realSign_eq_lt0.mpr hy,
      realSign_eq_gt0.mpr (mul_pos_of_neg_of_neg hx hy)]; rfl
  · rw [mul_zero, realSign_eq_eq0.mpr rfl]; cases realSign x <;> rfl
  · rw [realSign_eq_lt0.mpr hx, realSign_eq_gt0.mpr hy,
      realSign_eq_lt0.mpr (mul_neg_of_neg_of_pos hx hy)]; rfl
  · simp [realSign_eq_eq0.mpr rfl, RealSign.mul]
  · simp [realSign_eq_eq0.mpr rfl, RealSign.mul]
  · simp [realSign_eq_eq0.mpr rfl, RealSign.mul]
  · rw [realSign_eq_gt0.mpr hx, realSign_eq_lt0.mpr hy,
      realSign_eq_lt0.mpr (mul_neg_of_pos_of_neg hx hy)]; rfl
  · rw [mul_zero, realSign_eq_eq0.mpr rfl]; cases realSign x <;> rfl
  · rw [realSign_eq_gt0.mpr hx, realSign_eq_gt0.mpr hy,
      realSign_eq_gt0.mpr (mul_pos hx hy)]; rfl

theorem realSign_eq_of_mul_eq {a b x y : ℝ} (ha : a ≠ 0)
    (hab : realSign a = realSign b) (hxy : realSign (a * x) = realSign (b * y)) :
    realSign x = realSign y := by
  rw [realSign_mul, realSign_mul, ← hab] at hxy
  cases hsa : realSign a with
  | eq0 => exact absurd (realSign_eq_eq0.mp hsa) ha
  | gt0 =>
    rw [hsa] at hxy
    cases hx : realSign x <;> cases hy : realSign y <;> simp [hx, hy, RealSign.mul] at hxy ⊢
  | lt0 =>
    rw [hsa] at hxy
    cases hx : realSign x <;> cases hy : realSign y <;> simp [hx, hy, RealSign.mul] at hxy ⊢

theorem realSign_pow_eq {a b : ℝ} (hab : realSign a = realSign b) :
    ∀ e : ℕ, realSign (a ^ e) = realSign (b ^ e)
  | 0 => by simp
  | k + 1 => by rw [pow_succ', pow_succ', realSign_mul, realSign_mul, hab, realSign_pow_eq hab k]

/-- If a real polynomial has no root on `[min a b, max a b]`, its values at `a` and `b` have the
same sign. -/
theorem realSign_eval_eq_of_no_roots {f : ℝ[X]} {a b : ℝ}
    (hno : ∀ t ∈ Icc (min a b) (max a b), f.eval t ≠ 0) :
    realSign (f.eval a) = realSign (f.eval b) := by
  have hne_a : f.eval a ≠ 0 := hno a ⟨min_le_left a b, le_max_left a b⟩
  have hne_b : f.eval b ≠ 0 := hno b ⟨min_le_right a b, le_max_right a b⟩
  by_contra hne
  have hopp : (f.eval a < 0 ∧ 0 < f.eval b) ∨ (0 < f.eval a ∧ f.eval b < 0) := by
    rcases lt_or_gt_of_ne hne_a with ha | ha <;> rcases lt_or_gt_of_ne hne_b with hb | hb
    · exact absurd ((realSign_eq_lt0.mpr ha).trans (realSign_eq_lt0.mpr hb).symm) hne
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact absurd ((realSign_eq_gt0.mpr ha).trans (realSign_eq_gt0.mpr hb).symm) hne
  have h0_mem : (0 : ℝ) ∈ Icc (min (f.eval (min a b)) (f.eval (max a b)))
      (max (f.eval (min a b)) (f.eval (max a b))) := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab]
      rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(min_le_left _ _).trans h1.le, h2.le.trans (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans h2.le, h1.le.trans (le_max_left _ _)⟩
    · rw [min_eq_right hba, max_eq_left hba]
      rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(min_le_right _ _).trans h1.le, h2.le.trans (le_max_left _ _)⟩
      · exact ⟨(min_le_left _ _).trans h2.le, h1.le.trans (le_max_right _ _)⟩
  have hmem : (0 : ℝ) ∈ (fun t ↦ f.eval t) '' Icc (min a b) (max a b) := by
    rcases le_total (f.eval (min a b)) (f.eval (max a b)) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at h0_mem
      exact intermediate_value_Icc min_le_max (Polynomial.continuous f).continuousOn h0_mem
    · rw [min_eq_right hle, max_eq_left hle] at h0_mem
      exact intermediate_value_Icc' min_le_max (Polynomial.continuous f).continuousOn h0_mem
  obtain ⟨t, ht, hft⟩ := hmem
  exact hno t ht hft

/-! ### Section 2: Sorted roots, sign tables, and compression -/

/-- All distinct real roots of all nonzero polynomials in `fs`. -/
noncomputable def allRoots (fs : List ℝ[X]) : Finset ℝ := by
  classical
  exact fs.foldr (fun f acc ↦ if f = 0 then acc else f.roots.toFinset ∪ acc) ∅

theorem mem_allRoots_iff {fs : List ℝ[X]} {x : ℝ} :
    x ∈ allRoots fs ↔ ∃ f ∈ fs, f ≠ 0 ∧ f.eval x = 0 := by
  classical
  induction fs with
  | nil => simp [allRoots]
  | cons f fs ih =>
    simp only [allRoots, List.foldr_cons]
    by_cases hf : f = 0
    · simp only [hf, ↓reduceIte, List.mem_cons]
      rw [show (fs.foldr (fun f acc ↦ if f = 0 then acc else f.roots.toFinset ∪ acc) ∅) =
        allRoots fs from rfl, ih]
      exact ⟨fun ⟨g, hg, hgnz, hgx⟩ ↦ ⟨g, Or.inr hg, hgnz, hgx⟩,
        fun ⟨g, hg, hgnz, hgx⟩ ↦ by
          rcases hg with rfl | hg
          · exact absurd rfl hgnz
          · exact ⟨g, hg, hgnz, hgx⟩⟩
    · simp only [hf, ↓reduceIte, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hf,
        Polynomial.IsRoot.def, List.mem_cons]
      rw [show (fs.foldr (fun f acc ↦ if f = 0 then acc else f.roots.toFinset ∪ acc) ∅) =
        allRoots fs from rfl, ih]
      constructor
      · rintro (hfx | ⟨g, hg, hgnz, hgx⟩)
        · exact ⟨f, Or.inl rfl, hf, hfx⟩
        · exact ⟨g, Or.inr hg, hgnz, hgx⟩
      · rintro ⟨g, rfl | hg, hgnz, hgx⟩
        · exact Or.inl hgx
        · exact Or.inr ⟨g, hg, hgnz, hgx⟩

theorem allRoots_card_le (fs : List ℝ[X]) :
    (allRoots fs).card ≤ (fs.map Polynomial.natDegree).sum := by
  classical
  induction fs with
  | nil => simp [allRoots]
  | cons f fs ih =>
    simp only [allRoots, List.foldr_cons, List.map_cons, List.sum_cons]
    split_ifs with hf
    · exact ih.trans (Nat.le_add_left _ _)
    · calc (f.roots.toFinset ∪ allRoots fs).card
          ≤ f.roots.toFinset.card + (allRoots fs).card := Finset.card_union_le _ _
        _ ≤ f.roots.card + (fs.map Polynomial.natDegree).sum :=
            Nat.add_le_add (Multiset.toFinset_card_le _) ih
        _ ≤ f.natDegree + (fs.map Polynomial.natDegree).sum :=
            Nat.add_le_add_right (Polynomial.card_roots' f) _

/-- Sorted strictly increasing list of elements of a `Finset ℝ`. -/
noncomputable def sortedList (R : Finset ℝ) : List ℝ :=
  List.ofFn (R.orderEmbOfFin rfl)

theorem sortedList_length (R : Finset ℝ) : (sortedList R).length = R.card := by
  simp [sortedList]

/-- Two strictly increasing lists that are permutations of each other are equal. -/
theorem list_eq_of_perm_pairwise_lt :
    ∀ {l₁ l₂ : List ℝ}, l₁.Perm l₂ → l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => absurd hp.length_eq (by simp)
  | _ :: _, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: t₁, b :: t₂, hp, h1, h2 => by
    have ha_le : a ≤ b := by
      have hb_mem : b ∈ a :: t₁ := hp.mem_iff.mpr List.mem_cons_self
      rcases List.mem_cons.mp hb_mem with rfl | hmem
      · exact le_rfl
      · exact ((List.pairwise_cons.mp h1).1 b hmem).le
    have hb_le : b ≤ a := by
      have ha_mem : a ∈ b :: t₂ := hp.mem_iff.mp List.mem_cons_self
      rcases List.mem_cons.mp ha_mem with rfl | hmem
      · exact le_rfl
      · exact ((List.pairwise_cons.mp h2).1 a hmem).le
    have hab : a = b := le_antisymm ha_le hb_le
    subst hab
    rw [list_eq_of_perm_pairwise_lt hp.cons_inv (List.pairwise_cons.mp h1).2
      (List.pairwise_cons.mp h2).2]

theorem mem_sortedList_iff (R : Finset ℝ) (x : ℝ) : x ∈ sortedList R ↔ x ∈ R := by
  simp only [sortedList, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem R rfl i
  · intro hx
    have hx' : x ∈ (R : Set ℝ) := hx
    rw [← Finset.range_orderEmbOfFin R rfl] at hx'
    exact hx'

theorem sortedList_pairwise (R : Finset ℝ) : (sortedList R).Pairwise (· < ·) := by
  rw [sortedList, List.pairwise_iff_getElem]
  intro i j hi hj hlt
  simp only [List.getElem_ofFn]
  exact (R.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hlt)

/-- Sign vector of `fs : List ℝ[X]` at a real point `y`. -/
noncomputable def evalSigns (fs : List ℝ[X]) (y : ℝ) : Fin fs.length → RealSign :=
  fun i ↦ realSign ((fs.get i).eval y)

/-- Sample point strictly between `lo` (or `-∞`) and `hi` (or `+∞`). -/
noncomputable def midPt : Option ℝ → Option ℝ → ℝ
  | none, none => 0
  | none, some b => b - 1
  | some a, none => a + 1
  | some a, some b => (a + b) / 2

theorem midPt_gt_lo {lo hi : Option ℝ} {a : ℝ} (hlo : lo = some a)
    (hlt : ∀ b, hi = some b → a < b) : a < midPt lo hi := by
  subst hlo
  cases hi with
  | none => dsimp [midPt]; linarith
  | some b => have := hlt b rfl; dsimp [midPt]; linarith

theorem midPt_lt_hi {lo hi : Option ℝ} {b : ℝ} (hhi : hi = some b)
    (hlt : ∀ a, lo = some a → a < b) : midPt lo hi < b := by
  subst hhi
  cases lo with
  | none => dsimp [midPt]; linarith
  | some a => have := hlt a rfl; dsimp [midPt]; linarith

/-- Sign table of `fs : List ℝ[X]` built recursively from a sorted list of partition points `pts`
with lower bound `lo`. Always has length `2 * pts.length + 1`, alternating interval columns and
point columns. -/
noncomputable def mkSignTable (fs : List ℝ[X]) :
    List ℝ → Option ℝ → List (Fin fs.length → RealSign)
  | [], lo => [evalSigns fs (midPt lo none)]
  | x :: xs, lo =>
      evalSigns fs (midPt lo (some x)) ::
      evalSigns fs x ::
      mkSignTable fs xs (some x)

theorem mkSignTable_length (fs : List ℝ[X]) :
    ∀ (pts : List ℝ) (lo : Option ℝ), (mkSignTable fs pts lo).length = 2 * pts.length + 1
  | [], _ => rfl
  | _ :: xs, lo => by
    simp only [mkSignTable, List.length_cons, mkSignTable_length fs xs (some _)]
    omega

/-- Sign table of `fs` at a finite set `R : Finset ℝ`. -/
noncomputable def signTableAt (R : Finset ℝ) (fs : List ℝ[X]) : List (Fin fs.length → RealSign) :=
  mkSignTable fs (sortedList R) none

/-- Canonical sign table of `fs : List ℝ[X]`, sampled at `allRoots fs`. -/
noncomputable def signTable (fs : List ℝ[X]) : List (Fin fs.length → RealSign) :=
  signTableAt (allRoots fs) fs

theorem signTable_length (fs : List ℝ[X]) :
    (signTable fs).length = 2 * (allRoots fs).card + 1 := by
  simp [signTable, signTableAt, mkSignTable_length, sortedList_length]

theorem signTable_length_le (fs : List ℝ[X]) :
    (signTable fs).length ≤ 2 * (fs.map Polynomial.natDegree).sum + 1 := by
  rw [signTable_length]
  have := allRoots_card_le fs; omega

theorem evalSigns_eq_of_no_roots {fs : List ℝ[X]} {u v : ℝ}
    (hno : ∀ r ∈ allRoots fs, r ∉ Icc (min u v) (max u v)) :
    evalSigns fs u = evalSigns fs v := by
  funext i
  by_cases hf : fs.get i = 0
  · dsimp only [evalSigns]; rw [hf, Polynomial.eval_zero, Polynomial.eval_zero]
  · apply realSign_eval_eq_of_no_roots
    intro t ht hft
    exact hno t (mem_allRoots_iff.mpr ⟨fs.get i, List.get_mem fs i, hf, hft⟩) ht

theorem mem_mkSignTable_iff (fs : List ℝ[X]) :
    ∀ (pts : List ℝ) (lo : Option ℝ),
      pts.Pairwise (· < ·) →
      (∀ x ∈ pts, ∀ a, lo = some a → a < x) →
      (∀ r ∈ allRoots fs, (∀ a, lo = some a → a < r) → r ∈ pts) →
      ∀ σ : Fin fs.length → RealSign,
        σ ∈ mkSignTable fs pts lo ↔
          ∃ y : ℝ, (∀ a, lo = some a → a < y) ∧ evalSigns fs y = σ
  | [], lo, _, _, hall, σ => by
    simp only [mkSignTable, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨midPt lo none, fun a ha ↦ midPt_gt_lo ha (fun _ h ↦ by cases h), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      symm
      apply evalSigns_eq_of_no_roots
      intro r hr ⟨hr1, _⟩
      have hgt : ∀ a, lo = some a → a < r := fun a ha ↦
        lt_of_lt_of_le (lt_min (midPt_gt_lo ha (fun _ h ↦ by cases h)) (hy a ha)) hr1
      exact List.not_mem_nil (hall r hr hgt)
  | x :: xs, lo, hpw, hlo, hall, σ => by
    have hpw_xs : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hx_lt : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hpw).1
    have hall_xs : ∀ r ∈ allRoots fs, (∀ a, some x = some a → a < r) → r ∈ xs := by
      intro r hr hgt
      have hxr : x < r := hgt x rfl
      have hlo_r : ∀ a, lo = some a → a < r := fun a ha ↦
        (hlo x (List.mem_cons_self) a ha).trans hxr
      rcases List.mem_cons.mp (hall r hr hlo_r) with rfl | hmem
      · exact absurd hxr (lt_irrefl r)
      · exact hmem
    have hih := mem_mkSignTable_iff fs xs (some x) hpw_xs
      (fun y hy a ha ↦ by cases ha; exact hx_lt y hy) hall_xs σ
    simp only [mkSignTable, List.mem_cons, hih]
    constructor
    · rintro (rfl | rfl | ⟨y, hy, rfl⟩)
      · exact ⟨midPt lo (some x), fun a ha ↦ midPt_gt_lo ha (fun b hb ↦ by
          cases hb; exact hlo x List.mem_cons_self a ha), rfl⟩
      · exact ⟨x, fun a ha ↦ hlo x List.mem_cons_self a ha, rfl⟩
      · exact ⟨y, fun a ha ↦ (hlo x List.mem_cons_self a ha).trans (hy x rfl), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rcases lt_trichotomy y x with hlt | rfl | hgt
      · left
        symm
        apply evalSigns_eq_of_no_roots
        intro r hr ⟨hr1, hr2⟩
        have hlo_r : ∀ a, lo = some a → a < r := fun a ha ↦
          lt_of_lt_of_le (lt_min (midPt_gt_lo ha (fun b hb ↦ by
            cases hb; exact hlo x List.mem_cons_self a ha)) (hy a ha)) hr1
        have hr_lt_x : r < x := lt_of_le_of_lt hr2
          (max_lt (midPt_lt_hi rfl (fun a ha ↦ hlo x List.mem_cons_self a ha)) hlt)
        rcases List.mem_cons.mp (hall r hr hlo_r) with rfl | hmem
        · exact lt_irrefl r hr_lt_x
        · exact lt_asymm hr_lt_x (hx_lt r hmem)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨y, (fun a ha ↦ by cases ha; exact hgt), rfl⟩)

/-- The columns of `signTable fs` are precisely the sign vectors realized by `fs` over `ℝ`. -/
theorem mem_signTable_iff (fs : List ℝ[X]) (σ : Fin fs.length → RealSign) :
    σ ∈ signTable fs ↔ ∃ y : ℝ, evalSigns fs y = σ := by
  have h := mem_mkSignTable_iff fs (sortedList (allRoots fs)) none
    (sortedList_pairwise _) (fun _ _ _ h ↦ by cases h)
    (fun r hr _ ↦ (mem_sortedList_iff _ _).mpr hr) σ
  simpa [signTable, signTableAt] using h

/-- Pure combinatorial compression of an alternating sign table: drops any point column that has
no `.eq0` among the `nz`-marked coordinates, together with one of its adjacent interval columns. -/
def compressTable {k : ℕ} (nz : Fin k → Bool) :
    List (Fin k → RealSign) → List (Fin k → RealSign)
  | [] => []
  | [c] => [c]
  | c₀ :: p :: rest =>
    if ∃ i : Fin k, nz i = true ∧ p i = .eq0 then
      c₀ :: p :: compressTable nz rest
    else
      compressTable nz rest

theorem compressTable_mkSignTable (fs : List ℝ[X]) :
    ∀ (pts : List ℝ) (lo : Option ℝ),
      pts.Pairwise (· < ·) →
      (∀ x ∈ pts, ∀ a, lo = some a → a < x) →
      (∀ r ∈ allRoots fs, (∀ a, lo = some a → a < r) → r ∈ pts) →
      compressTable (fun i : Fin fs.length ↦ decide (fs.get i ≠ 0)) (mkSignTable fs pts lo) =
        mkSignTable fs (pts.filter fun x ↦ decide (x ∈ allRoots fs)) lo
  | [], lo, _, _, _ => by simp [mkSignTable, compressTable]
  | x :: xs, lo, hpw, hlo, hall => by
    have hpw_xs : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hx_lt : ∀ y ∈ xs, x < y := (List.pairwise_cons.mp hpw).1
    have hall_xs : ∀ r ∈ allRoots fs, (∀ a, some x = some a → a < r) → r ∈ xs := by
      intro r hr hgt
      have hxr : x < r := hgt x rfl
      have hlo_r : ∀ a, lo = some a → a < r := fun a ha ↦
        (hlo x List.mem_cons_self a ha).trans hxr
      rcases List.mem_cons.mp (hall r hr hlo_r) with rfl | hmem
      · exact absurd hxr (lt_irrefl r)
      · exact hmem
    have hih := compressTable_mkSignTable fs xs (some x) hpw_xs
      (fun y hy a ha ↦ by cases ha; exact hx_lt y hy) hall_xs
    simp only [mkSignTable, compressTable, List.filter_cons]
    by_cases hxR : x ∈ allRoots fs
    · have hex : ∃ i : Fin fs.length, decide (fs.get i ≠ 0) = true ∧
          evalSigns fs x i = .eq0 := by
        obtain ⟨f, hf_mem, hfnz, hfx⟩ := mem_allRoots_iff.mp hxR
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hf_mem
        exact ⟨i, decide_eq_true hfnz, realSign_eq_eq0.mpr hfx⟩
      rw [ite_eq_left hex, decide_eq_true hxR]
      simp only [↓reduceIte, mkSignTable, hih]
    · have hnex : ¬ ∃ i : Fin fs.length, decide (fs.get i ≠ 0) = true ∧
          evalSigns fs x i = .eq0 := by
        rintro ⟨i, hnz, h0⟩
        exact hxR (mem_allRoots_iff.mpr ⟨fs.get i, List.get_mem fs i,
          of_decide_eq_true hnz, realSign_eq_eq0.mp h0⟩)
      rw [ite_eq_right hnex, decide_eq_false hxR, hih]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hfilt : xs.filter (fun y ↦ decide (y ∈ allRoots fs)) with
      | nil =>
        simp only [mkSignTable, List.cons.injEq, and_true]
        apply evalSigns_eq_of_no_roots
        intro r hr ⟨hr1, _⟩
        have hlo_r : ∀ a, lo = some a → a < r := fun a ha ↦
          lt_of_lt_of_le (lt_min
            ((hlo x List.mem_cons_self a ha).trans (midPt_gt_lo rfl (fun _ h ↦ by cases h)))
            (midPt_gt_lo ha (fun _ h ↦ by cases h))) hr1
        rcases List.mem_cons.mp (hall r hr hlo_r) with rfl | hmem
        · exact hxR hr
        · have hmem' : r ∈ xs.filter (fun y ↦ decide (y ∈ allRoots fs)) :=
            List.mem_filter.mpr ⟨hmem, decide_eq_true hr⟩
          rw [hfilt] at hmem'
          exact List.not_mem_nil hmem'
      | cons y ys =>
        simp only [mkSignTable, List.cons.injEq, and_true]
        have hy_mem : y ∈ xs.filter (fun z ↦ decide (z ∈ allRoots fs)) := by
          rw [hfilt]; exact List.mem_cons_self
        have hy_xs : y ∈ xs := (List.mem_filter.mp hy_mem).1
        have hxy : x < y := hx_lt y hy_xs
        have hpw_filt : (y :: ys).Pairwise (· < ·) := hfilt ▸ hpw_xs.filter _
        have hy_lt_ys : ∀ z ∈ ys, y < z := (List.pairwise_cons.mp hpw_filt).1
        apply evalSigns_eq_of_no_roots
        intro r hr ⟨hr1, hr2⟩
        have hlo_r : ∀ a, lo = some a → a < r := fun a ha ↦
          lt_of_lt_of_le (lt_min
            ((hlo x List.mem_cons_self a ha).trans (midPt_gt_lo rfl (fun b hb ↦ by cases hb; exact hxy)))
            (midPt_gt_lo ha (fun b hb ↦ by cases hb; exact (hlo x List.mem_cons_self a ha).trans hxy))) hr1
        have hr_lt_y : r < y := lt_of_le_of_lt hr2
          (max_lt
            (midPt_lt_hi rfl (fun a ha ↦ by cases ha; exact hxy))
            (midPt_lt_hi rfl (fun a ha ↦ (hlo x List.mem_cons_self a ha).trans hxy)))
        rcases List.mem_cons.mp (hall r hr hlo_r) with rfl | hmem
        · exact hxR hr
        · have hmem' : r ∈ y :: ys := hfilt ▸ List.mem_filter.mpr ⟨hmem, decide_eq_true hr⟩
          rcases List.mem_cons.mp hmem' with rfl | hys
          · exact lt_irrefl r hr_lt_y
          · exact lt_asymm hr_lt_y (hy_lt_ys r hys)

theorem compressTable_signTableAt {R : Finset ℝ} {fs : List ℝ[X]} (hsub : allRoots fs ⊆ R) :
    compressTable (fun i : Fin fs.length ↦ decide (fs.get i ≠ 0)) (signTableAt R fs) =
      signTable fs := by
  have h := compressTable_mkSignTable fs (sortedList R) none
    (sortedList_pairwise R) (fun _ _ _ h ↦ by cases h)
    (fun r hr _ ↦ (mem_sortedList_iff R r).mpr (hsub hr))
  rw [show signTableAt R fs = mkSignTable fs (sortedList R) none from rfl, h]
  have hfilt : (sortedList R).filter (fun x ↦ decide (x ∈ allRoots fs)) = sortedList (allRoots fs) := by
    apply list_eq_of_perm_pairwise_lt
    · refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun x ↦ ?_
      · exact ((sortedList_pairwise R).filter _).imp ne_of_lt
      · exact (sortedList_pairwise _).imp ne_of_lt
      · simp only [List.mem_filter, mem_sortedList_iff, decide_eq_true_eq, and_iff_right_iff_imp]
        exact fun hx ↦ hsub hx
    · exact (sortedList_pairwise R).filter _
    · exact sortedList_pairwise _
  rw [hfilt]; rfl

/-! ### Section 3: Polynomial pseudo-division over a commutative ring -/

/-- One step of polynomial pseudo-division over a commutative ring `R`. -/
noncomputable def pseudoStep {R : Type*} [CommRing R] (p q : Polynomial R) : Polynomial R :=
  if p.natDegree < q.natDegree then p
  else Polynomial.C q.leadingCoeff * p -
       Polynomial.C p.leadingCoeff * Polynomial.X ^ (p.natDegree - q.natDegree) * q

theorem pseudoStep_spec {R : Type*} [CommRing R] (p q : Polynomial R) (_hq : q ≠ 0) :
    (p.natDegree < q.natDegree ∧ pseudoStep p q = p) ∨
    (q.natDegree ≤ p.natDegree ∧
      (pseudoStep p q = 0 ∨ (pseudoStep p q).natDegree < p.natDegree) ∧
      ∃ Q : Polynomial R, Polynomial.C q.leadingCoeff * p = Q * q + pseudoStep p q) := by
  by_cases hlt : p.natDegree < q.natDegree
  · exact Or.inl ⟨hlt, by simp [pseudoStep, hlt]⟩
  · right
    have hle : q.natDegree ≤ p.natDegree := not_lt.mp hlt
    refine ⟨hle, ?_, Polynomial.C p.leadingCoeff * Polynomial.X ^ (p.natDegree - q.natDegree), ?_⟩
    · by_cases h0 : pseudoStep p q = 0
      · exact Or.inl h0
      · right
        have hps : pseudoStep p q = Polynomial.C q.leadingCoeff * p -
            Polynomial.C p.leadingCoeff * Polynomial.X ^ (p.natDegree - q.natDegree) * q := by
          simp [pseudoStep, hlt]
        rw [hps] at h0 ⊢
        apply (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow_mul']
        by_cases hmeq : m = p.natDegree
        · subst hmeq
          have hsub : p.natDegree - q.natDegree ≤ p.natDegree := Nat.sub_le _ _
          rw [ite_eq_left hsub]
          have hqidx : p.natDegree - (p.natDegree - q.natDegree) = q.natDegree := by omega
          rw [hqidx, Polynomial.coeff_natDegree, Polynomial.coeff_natDegree, mul_comm, sub_self]
        · have hmgt : p.natDegree < m := lt_of_le_of_ne hm (Ne.symm hmeq)
          have hsub : p.natDegree - q.natDegree ≤ m := by omega
          rw [ite_eq_left hsub]
          have hp0 : p.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hmgt
          have hq0 : q.coeff (m - (p.natDegree - q.natDegree)) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hp0, hq0, mul_zero, mul_zero, sub_self]
    · simp only [pseudoStep, ite_eq_right hlt]; ring

/-- Iterated pseudo-division returning `(remainder, exponent)` after `fuel` steps. -/
noncomputable def pseudoModAux {R : Type*} [CommRing R] :
    ℕ → Polynomial R → Polynomial R → Polynomial R × ℕ
  | 0, p, _ => (p, 0)
  | fuel + 1, p, q => by
    classical
    exact if p = 0 ∨ p.natDegree < q.natDegree then (p, 0)
    else
      let res := pseudoModAux fuel (pseudoStep p q) q
      (res.1, res.2 + 1)

/-- Pseudo-remainder and leading-coefficient exponent of `p` modulo `q` over a commutative ring `R`. -/
noncomputable def pseudoModWithExp {R : Type*} [CommRing R] (p q : Polynomial R) :
    Polynomial R × ℕ :=
  pseudoModAux (p.natDegree + 1) p q

theorem pseudoModAux_zero {R : Type*} [CommRing R] (q : Polynomial R) :
    ∀ fuel : ℕ, pseudoModAux fuel 0 q = (0, 0)
  | 0 => rfl
  | _ + 1 => by simp [pseudoModAux]

theorem pseudoModAux_spec {R : Type*} [CommRing R] (q : Polynomial R) (hq : q ≠ 0) :
    ∀ (fuel : ℕ) (p : Polynomial R), p.natDegree < fuel →
      let res := pseudoModAux fuel p q
      (res.1 = 0 ∨ res.1.natDegree < q.natDegree) ∧
      ∃ Q : Polynomial R, Polynomial.C (q.leadingCoeff ^ res.2) * p = Q * q + res.1
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | fuel + 1, p, h => by
    dsimp only [pseudoModAux]
    split_ifs with hstop
    · refine ⟨hstop, 0, by simp⟩
    · push Not at hstop
      obtain ⟨_, hqle⟩ := hstop
      rcases pseudoStep_spec p q hq with ⟨hlt, _⟩ | ⟨_, hdeg, Q₁, hQ₁⟩
      · exact absurd hlt (not_lt.mpr hqle)
      · rcases hdeg with h0 | hlt
        · rw [h0, pseudoModAux_zero]
          refine ⟨Or.inl rfl, Q₁, ?_⟩
          simpa [h0] using hQ₁
        · have hlt_fuel : (pseudoStep p q).natDegree < fuel := by omega
          obtain ⟨hrem, Q₂, hQ₂⟩ := pseudoModAux_spec q hq fuel (pseudoStep p q) hlt_fuel
          refine ⟨hrem,
            Polynomial.C (q.leadingCoeff ^ (pseudoModAux fuel (pseudoStep p q) q).2) * Q₁ + Q₂, ?_⟩
          calc Polynomial.C (q.leadingCoeff ^ ((pseudoModAux fuel (pseudoStep p q) q).2 + 1)) * p
              = Polynomial.C (q.leadingCoeff ^ (pseudoModAux fuel (pseudoStep p q) q).2) *
                  (Polynomial.C q.leadingCoeff * p) := by
                rw [pow_succ, map_mul, mul_assoc]
            _ = Polynomial.C (q.leadingCoeff ^ (pseudoModAux fuel (pseudoStep p q) q).2) *
                  (Q₁ * q + pseudoStep p q) := by rw [hQ₁]
            _ = Polynomial.C (q.leadingCoeff ^ (pseudoModAux fuel (pseudoStep p q) q).2) * Q₁ * q +
                  (Polynomial.C (q.leadingCoeff ^ (pseudoModAux fuel (pseudoStep p q) q).2) *
                    pseudoStep p q) := by ring
            _ = (Polynomial.C (q.leadingCoeff ^ (pseudoModAux fuel (pseudoStep p q) q).2) * Q₁ + Q₂) *
                  q + (pseudoModAux fuel (pseudoStep p q) q).1 := by rw [hQ₂]; ring

theorem pseudoModWithExp_spec {R : Type*} [CommRing R] (p q : Polynomial R) (hq : q ≠ 0) :
    let res := pseudoModWithExp p q
    (res.1 = 0 ∨ res.1.natDegree < q.natDegree) ∧
    ∃ Q : Polynomial R, Polynomial.C (q.leadingCoeff ^ res.2) * p = Q * q + res.1 :=
  pseudoModAux_spec q hq (p.natDegree + 1) p (Nat.lt_succ_self _)

/-! ### Section 4: Univariate Cohen–Hörmander determinism lemma -/

/-- A nonconstant real polynomial with strictly positive derivative on an open interval `I` is
strictly increasing on the closure of `I`. -/
private theorem poly_strictMonoOn_of_deriv_pos {f : ℝ[X]} {D : Set ℝ} (hD : Convex ℝ D)
    (hpos : ∀ x ∈ interior D, 0 < f.derivative.eval x) :
    StrictMonoOn (fun x ↦ f.eval x) D := by
  apply strictMonoOn_of_deriv_pos hD (Polynomial.continuous f).continuousOn
  intro x hx
  rw [Polynomial.deriv]
  exact hpos x hx

private theorem poly_strictAntiOn_of_deriv_neg {f : ℝ[X]} {D : Set ℝ} (hD : Convex ℝ D)
    (hneg : ∀ x ∈ interior D, f.derivative.eval x < 0) :
    StrictAntiOn (fun x ↦ f.eval x) D := by
  apply strictAntiOn_of_deriv_neg hD (Polynomial.continuous f).continuousOn
  intro x hx
  rw [Polynomial.deriv]
  exact hneg x hx

/-- A nonconstant real polynomial `f` whose derivative is strictly positive on `Ioi a` (or all of `ℝ`)
takes arbitrarily large positive values for large `x`. -/
private theorem poly_exists_gt_zero_atTop_of_deriv_pos {f : ℝ[X]} (hdeg : 1 ≤ f.natDegree)
    (hpos : ∃ M : ℝ, ∀ x > M, 0 < f.derivative.eval x) :
    ∀ B : ℝ, ∃ x > B, 0 < f.eval x := by
  obtain ⟨M, hM⟩ := hpos
  have hlc_pos : 0 < f.leadingCoeff := by
    have hfp : f.derivative ≠ 0 := by
      intro h0
      have := hM (M + 1) (by linarith)
      rw [h0, Polynomial.eval_zero] at this
      exact lt_irrefl 0 this
    have hlc_d : 0 < f.derivative.leadingCoeff := by
      by_contra hle
      push Not at hle
      -- For large enough `x`, `f.derivative.eval x < 0`, contradicting `hM`.
      let R := f.derivative.roots.toFinset
      let x₀ : ℝ := max (M + 1) (if hR : R.Nonempty then R.max' hR + 1 else 0)
      have hx₀_gt : ∀ y, f.derivative.IsRoot y → y < x₀ := by
        intro y hy
        have hyR : y ∈ R := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfp).mpr hy)
        have hne : R.Nonempty := ⟨y, hyR⟩
        have hle' : y ≤ R.max' hne := Finset.le_max' R y hyR
        have hx₀' : R.max' hne + 1 ≤ x₀ := by
          dsimp only [x₀]; rw [dite_eq_left hne]; exact le_max_right _ _
        linarith
      have hneg := Polynomial.eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos hx₀_gt hle
      exact lt_asymm hneg (hM x₀ (lt_of_lt_of_le (by linarith) (le_max_left _ _)))
    have hd_eq : f.derivative.leadingCoeff = (f.natDegree : ℝ) * f.leadingCoeff := by
      rw [Polynomial.leadingCoeff, Polynomial.natDegree_derivative, Polynomial.coeff_derivative]
      have h1 : f.natDegree - 1 + 1 = f.natDegree := by omega
      rw [h1, ← Polynomial.leadingCoeff, mul_comm, ← Nat.cast_add_one, h1]
    rw [hd_eq] at hlc_d
    have hn_pos : (0 : ℝ) < (f.natDegree : ℝ) := by exact_mod_cast (by omega : 0 < f.natDegree)
    exact pos_of_mul_pos_right hlc_d hn_pos.le
  have hdeg0 : 0 < f.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  intro B
  obtain ⟨z, hz⟩ := Filter.Eventually.exists_forall_of_atTop
    ((f.tendsto_atTop_of_leadingCoeff_nonneg hdeg0 hlc_pos.le).eventually_gt_atTop 0)
  exact ⟨max (B + 1) z, lt_of_lt_of_le (by linarith) (le_max_left _ _), hz _ (le_max_right _ _)⟩

/-- Mirror at `-∞`: a nonconstant real polynomial with `f' > 0` for all `x < M` takes negative
values arbitrarily far to the left. -/
private theorem poly_exists_lt_zero_atBot_of_deriv_pos {f : ℝ[X]} (hdeg : 1 ≤ f.natDegree)
    (hpos : ∃ M : ℝ, ∀ x < M, 0 < f.derivative.eval x) :
    ∀ B : ℝ, ∃ x < B, f.eval x < 0 := by
  obtain ⟨M, hM⟩ := hpos
  let g : ℝ[X] := -f.comp (-Polynomial.X)
  have hg_eval : ∀ x : ℝ, g.eval x = -f.eval (-x) := by
    intro x; simp [g]
  have hg_deriv : ∀ x : ℝ, g.derivative.eval x = f.derivative.eval (-x) := by
    intro x
    simp [g, Polynomial.derivative_comp]
  have hg_deg : 1 ≤ g.natDegree := by
    have h1 : (f.comp (-Polynomial.X)).natDegree = f.natDegree := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
    rw [show g = -f.comp (-Polynomial.X) from rfl, Polynomial.natDegree_neg, h1]
    exact hdeg
  have hg_pos : ∃ M' : ℝ, ∀ x > M', 0 < g.derivative.eval x :=
    ⟨-M, fun x hx ↦ by rw [hg_deriv]; exact hM (-x) (by linarith)⟩
  intro B
  obtain ⟨x, hx, hgx⟩ := poly_exists_gt_zero_atTop_of_deriv_pos hg_deg hg_pos (-B)
  rw [hg_eval] at hgx
  exact ⟨-x, by linarith, by linarith⟩

/-- Classification of the roots of a strictly increasing polynomial `f` (`deg ≥ 1`, `f' > 0` on
`(lo, hi)`) inside an open interval `(lo, hi)`: returns a boolean predicate on `(loSign, hiSign)`
determining whether a unique root exists, and proves the exact sign behavior on `(lo, hi)`. -/
private def hasRootInc (loSign hiSign : Option RealSign) : Bool :=
  match loSign, hiSign with
  | none, none => true
  | none, some .gt0 => true
  | none, _ => false
  | some .lt0, none => true
  | some _, none => false
  | some .lt0, some .gt0 => true
  | some _, some _ => false

/-- For `f : ℝ[X]` with `deg f ≥ 1` and `f' > 0` on `(lo, hi)`, `f` has a root in `(lo, hi)` iff
`hasRootInc (lo.map (realSign ∘ f.eval)) (hi.map (realSign ∘ f.eval)) = true`, and if so the root
is unique. -/
private theorem roots_in_interval_inc {f : ℝ[X]} (hdeg : 1 ≤ f.natDegree)
    (lo hi : Option ℝ) (hlohi : ∀ a, lo = some a → ∀ b, hi = some b → a < b)
    (hpos : ∀ t : ℝ, (∀ a, lo = some a → a < t) → (∀ b, hi = some b → t < b) →
      0 < f.derivative.eval t) :
    let I : Set ℝ := { t | (∀ a, lo = some a → a < t) ∧ (∀ b, hi = some b → t < b) }
    let S : Set ℝ := { t | (∀ a, lo = some a → a ≤ t) ∧ (∀ b, hi = some b → t ≤ b) }
    StrictMonoOn (fun t ↦ f.eval t) S ∧
    ((∃ r ∈ I, f.eval r = 0) ↔
      hasRootInc (lo.map fun a ↦ realSign (f.eval a)) (hi.map fun b ↦ realSign (f.eval b)) = true) := by
  intro I S
  have hS_conv : Convex ℝ S := by
    cases lo <;> cases hi
    · simpa [S] using convex_univ
    · simpa [S, Set.Iic] using convex_Iic _
    · simpa [S, Set.Ici] using convex_Ici _
    · simpa [S, Set.Icc] using convex_Icc _ _
  have hS_int : interior S ⊆ I := by
    cases lo <;> cases hi
    · intro t _; exact ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩
    · rename_i b
      have hEq : S = Iic b := by ext t; simp [S]
      rw [hEq, interior_Iic]
      intro t ht; exact ⟨(fun _ h ↦ by cases h), (fun b' hb' ↦ by cases hb'; exact ht)⟩
    · rename_i a
      have hEq : S = Ici a := by ext t; simp [S]
      rw [hEq, interior_Ici]
      intro t ht; exact ⟨(fun a' ha' ↦ by cases ha'; exact ht), (fun _ h ↦ by cases h)⟩
    · rename_i a b
      have hEq : S = Icc a b := by ext t; simp [S]
      rw [hEq, interior_Icc]
      intro t ht
      exact ⟨(fun a' ha' ↦ by cases ha'; exact ht.1), (fun b' hb' ↦ by cases hb'; exact ht.2)⟩
  have hmono : StrictMonoOn (fun t ↦ f.eval t) S :=
    poly_strictMonoOn_of_deriv_pos hS_conv fun t ht ↦ hpos t (hS_int ht).1 (hS_int ht).2
  refine ⟨hmono, ?_⟩
  cases lo with
  | none =>
    cases hi with
    | none =>
      simp only [Option.map_none, hasRootInc, iff_true]
      obtain ⟨x₁, _, hx₁⟩ := poly_exists_lt_zero_atBot_of_deriv_pos hdeg
        ⟨0, fun t _ ↦ hpos t (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)⟩ 0
      obtain ⟨x₂, hx₂_gt, hx₂⟩ := poly_exists_gt_zero_atTop_of_deriv_pos hdeg
        ⟨0, fun t _ ↦ hpos t (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)⟩ x₁
      obtain ⟨r, _, hfr⟩ := intermediate_value_Icc hx₂_gt.le (Polynomial.continuous f).continuousOn
        ⟨hx₁.le, hx₂.le⟩
      exact ⟨r, ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩, hfr⟩
    | some b =>
      simp only [Option.map_none, Option.map_some]
      constructor
      · rintro ⟨r, ⟨_, hrb⟩, hfr⟩
        have hfb : 0 < f.eval b := by
          have hrS : r ∈ S := ⟨(fun _ h ↦ by cases h), (fun b' hb' ↦ by cases hb'; exact (hrb b rfl).le)⟩
          have hbS : b ∈ S := ⟨(fun _ h ↦ by cases h), (fun b' hb' ↦ by cases hb'; exact le_rfl)⟩
          rw [← hfr]; exact hmono hrS hbS (hrb b rfl)
        rw [realSign_eq_gt0.mpr hfb]; rfl
      · intro htrue
        have hfb : 0 < f.eval b := by
          cases hs : realSign (f.eval b) with
          | gt0 => exact realSign_eq_gt0.mp hs
          | lt0 => simp [hs, hasRootInc] at htrue
          | eq0 => simp [hs, hasRootInc] at htrue
        obtain ⟨x₁, hx₁_lt, hx₁⟩ := poly_exists_lt_zero_atBot_of_deriv_pos hdeg
          ⟨b, fun t ht ↦ hpos t (fun _ h ↦ by cases h) (fun b' hb' ↦ by cases hb'; exact ht)⟩ b
        obtain ⟨r, ⟨_, hrb⟩, hfr⟩ := intermediate_value_Icc hx₁_lt.le (Polynomial.continuous f).continuousOn
          ⟨hx₁.le, hfb.le⟩
        have hne : r ≠ b := fun h ↦ by subst h; linarith
        exact ⟨r, ⟨(fun _ h ↦ by cases h), (fun b' hb' ↦ by cases hb'; exact lt_of_le_of_ne hrb hne)⟩, hfr⟩
  | some a =>
    cases hi with
    | none =>
      simp only [Option.map_none, Option.map_some]
      constructor
      · rintro ⟨r, ⟨har, _⟩, hfr⟩
        have hfa : f.eval a < 0 := by
          have haS : a ∈ S := ⟨(fun a' ha' ↦ by cases ha'; exact le_rfl), (fun _ h ↦ by cases h)⟩
          have hrS : r ∈ S := ⟨(fun a' ha' ↦ by cases ha'; exact (har a rfl).le), (fun _ h ↦ by cases h)⟩
          rw [← hfr]; exact hmono haS hrS (har a rfl)
        rw [realSign_eq_lt0.mpr hfa]; rfl
      · intro htrue
        have hfa : f.eval a < 0 := by
          cases hs : realSign (f.eval a) with
          | lt0 => exact realSign_eq_lt0.mp hs
          | gt0 => simp [hs, hasRootInc] at htrue
          | eq0 => simp [hs, hasRootInc] at htrue
        obtain ⟨x₂, hx₂_gt, hx₂⟩ := poly_exists_gt_zero_atTop_of_deriv_pos hdeg
          ⟨a, fun t ht ↦ hpos t (fun a' ha' ↦ by cases ha'; exact ht) (fun _ h ↦ by cases h)⟩ a
        obtain ⟨r, ⟨har, _⟩, hfr⟩ := intermediate_value_Icc hx₂_gt.le (Polynomial.continuous f).continuousOn
          ⟨hfa.le, hx₂.le⟩
        have hne : r ≠ a := fun h ↦ by subst h; linarith
        exact ⟨r, ⟨(fun a' ha' ↦ by cases ha'; exact lt_of_le_of_ne har hne.symm),
          (fun _ h ↦ by cases h)⟩, hfr⟩
    | some b =>
      simp only [Option.map_some]
      have hab : a < b := hlohi a rfl b rfl
      constructor
      · rintro ⟨r, ⟨har, hrb⟩, hfr⟩
        have haS : a ∈ S := ⟨(fun a' ha' ↦ by cases ha'; exact le_rfl),
          (fun b' hb' ↦ by cases hb'; exact hab.le)⟩
        have hrS : r ∈ S := ⟨(fun a' ha' ↦ by cases ha'; exact (har a rfl).le),
          (fun b' hb' ↦ by cases hb'; exact (hrb b rfl).le)⟩
        have hbS : b ∈ S := ⟨(fun a' ha' ↦ by cases ha'; exact hab.le),
          (fun b' hb' ↦ by cases hb'; exact le_rfl)⟩
        have hfa : f.eval a < 0 := hfr ▸ hmono haS hrS (har a rfl)
        have hfb : 0 < f.eval b := hfr ▸ hmono hrS hbS (hrb b rfl)
        rw [realSign_eq_lt0.mpr hfa, realSign_eq_gt0.mpr hfb]; rfl
      · intro htrue
        have hfa : f.eval a < 0 := by
          cases hs : realSign (f.eval a) with
          | lt0 => exact realSign_eq_lt0.mp hs
          | gt0 => cases hs2 : realSign (f.eval b) <;> simp [hs, hs2, hasRootInc] at htrue
          | eq0 => cases hs2 : realSign (f.eval b) <;> simp [hs, hs2, hasRootInc] at htrue
        have hfb : 0 < f.eval b := by
          cases hs : realSign (f.eval a) <;> cases hs2 : realSign (f.eval b) <;>
            simp [hs, hs2, hasRootInc] at htrue
          exact realSign_eq_gt0.mp hs2
        obtain ⟨r, ⟨har, hrb⟩, hfr⟩ := intermediate_value_Icc hab.le (Polynomial.continuous f).continuousOn
          ⟨hfa.le, hfb.le⟩
        have hnea : r ≠ a := fun h ↦ by subst h; linarith
        have hneb : r ≠ b := fun h ↦ by subst h; linarith
        exact ⟨r, ⟨(fun a' ha' ↦ by cases ha'; exact lt_of_le_of_ne har hnea.symm),
          (fun b' hb' ↦ by cases hb'; exact lt_of_le_of_ne hrb hneb)⟩, hfr⟩

/-- Sign of a strictly increasing polynomial `f` on `(lo, hi)` when it has NO root in `(lo, hi)`:
uniquely determined by `(loSign, hiSign)`. -/
private theorem eval_sign_no_root_inc {f g : ℝ[X]} (hdegf : 1 ≤ f.natDegree) (hdegg : 1 ≤ g.natDegree)
    (lo_f hi_f lo_g hi_g : Option ℝ)
    (hlo_same : lo_f.isSome = lo_g.isSome) (hhi_same : hi_f.isSome = hi_g.isSome)
    (hlohi_f : ∀ a, lo_f = some a → ∀ b, hi_f = some b → a < b)
    (hlohi_g : ∀ a, lo_g = some a → ∀ b, hi_g = some b → a < b)
    (hpos_f : ∀ t, (∀ a, lo_f = some a → a < t) → (∀ b, hi_f = some b → t < b) →
      0 < f.derivative.eval t)
    (hpos_g : ∀ t, (∀ a, lo_g = some a → a < t) → (∀ b, hi_g = some b → t < b) →
      0 < g.derivative.eval t)
    (hlo_eq : lo_f.map (fun a ↦ realSign (f.eval a)) = lo_g.map (fun a ↦ realSign (g.eval a)))
    (hhi_eq : hi_f.map (fun b ↦ realSign (f.eval b)) = hi_g.map (fun b ↦ realSign (g.eval b)))
    (hno_f : ¬ ∃ r, (∀ a, lo_f = some a → a < r) ∧ (∀ b, hi_f = some b → r < b) ∧ f.eval r = 0)
    {tf tg : ℝ}
    (htf : (∀ a, lo_f = some a → a < tf) ∧ (∀ b, hi_f = some b → tf < b))
    (htg : (∀ a, lo_g = some a → a < tg) ∧ (∀ b, hi_g = some b → tg < b)) :
    realSign (f.eval tf) = realSign (g.eval tg) := by
  have hmf := (roots_in_interval_inc hdegf lo_f hi_f hlohi_f hpos_f).1
  have hmg := (roots_in_interval_inc hdegg lo_g hi_g hlohi_g hpos_g).1
  have hne_f : f.eval tf ≠ 0 := fun h0 ↦ hno_f ⟨tf, htf.1, htf.2, h0⟩
  have hno_g : ¬ ∃ r, (∀ a, lo_g = some a → a < r) ∧ (∀ b, hi_g = some b → r < b) ∧ g.eval r = 0 := by
    intro h
    have h1 := (roots_in_interval_inc hdegg lo_g hi_g hlohi_g hpos_g).2.mp
      (let ⟨r, hr1, hr2, hr0⟩ := h; ⟨r, ⟨hr1, hr2⟩, hr0⟩)
    rw [← hlo_eq, ← hhi_eq] at h1
    obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := (roots_in_interval_inc hdegf lo_f hi_f hlohi_f hpos_f).2.mpr h1
    exact hno_f ⟨r, hr1, hr2, hr0⟩
  cases lo_f with
  | none =>
    cases lo_g with
    | some _ => simp at hlo_same
    | none =>
      cases hi_f with
      | none =>
        cases hi_g with
        | some _ => simp at hhi_same
        | none =>
          exfalso
          have h1 := (roots_in_interval_inc hdegf none none (fun _ h ↦ by cases h) hpos_f).2.mpr rfl
          obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := h1
          exact hno_f ⟨r, hr1, hr2, hr0⟩
      | some bf =>
        cases hi_g with
        | none => simp at hhi_same
        | some bg =>
          -- No root in `(-∞, bf)` means `f(bf) ≤ 0` and `f(tf) < f(bf) ≤ 0`!
          have hbf_le : f.eval bf ≤ 0 := by
            by_contra hgt; push Not at hgt
            have h1 := (roots_in_interval_inc hdegf none (some bf) (fun _ h ↦ by cases h) hpos_f).2.mpr
              (by simp [realSign_eq_gt0.mpr hgt, hasRootInc])
            obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := h1
            exact hno_f ⟨r, hr1, hr2, hr0⟩
          have hbg_le : g.eval bg ≤ 0 := by
            by_contra hgt; push Not at hgt
            have h1 := (roots_in_interval_inc hdegg none (some bg) (fun _ h ↦ by cases h) hpos_g).2.mpr
              (by simp [realSign_eq_gt0.mpr hgt, hasRootInc])
            obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := h1
            exact hno_g ⟨r, hr1, hr2, hr0⟩
          have hft : f.eval tf < 0 := lt_of_lt_of_le (hmf
            ⟨(fun _ h ↦ by cases h), (fun _ hb ↦ by cases hb; exact (htf.2 bf rfl).le)⟩
            ⟨(fun _ h ↦ by cases h), (fun _ hb ↦ by cases hb; exact le_rfl)⟩ (htf.2 bf rfl)) hbf_le
          have hgt : g.eval tg < 0 := lt_of_lt_of_le (hmg
            ⟨(fun _ h ↦ by cases h), (fun _ hb ↦ by cases hb; exact (htg.2 bg rfl).le)⟩
            ⟨(fun _ h ↦ by cases h), (fun _ hb ↦ by cases hb; exact le_rfl)⟩ (htg.2 bg rfl)) hbg_le
          rw [realSign_eq_lt0.mpr hft, realSign_eq_lt0.mpr hgt]
  | some af =>
    cases lo_g with
    | none => simp at hlo_same
    | some ag =>
      have hlo_s : realSign (f.eval af) = realSign (g.eval ag) := by simpa using hlo_eq
      rcases lt_trichotomy (f.eval af) 0 with haf_lt | haf_eq | haf_gt
      · -- `f(af) < 0` and `g(ag) < 0`; since there's no root, `hi` must be `some` with `f(bf) ≤ 0`!
        have hag_lt : g.eval ag < 0 := realSign_eq_lt0.mp (hlo_s ▸ realSign_eq_lt0.mpr haf_lt)
        cases hi_f with
        | none =>
          exfalso
          have h1 := (roots_in_interval_inc hdegf (some af) none (fun _ _ _ h ↦ by cases h) hpos_f).2.mpr
            (by simp [realSign_eq_lt0.mpr haf_lt, hasRootInc])
          obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := h1
          exact hno_f ⟨r, hr1, hr2, hr0⟩
        | some bf =>
          cases hi_g with
          | none => simp at hhi_same
          | some bg =>
            have hbf_le : f.eval bf ≤ 0 := by
              by_contra hgt; push Not at hgt
              have h1 := (roots_in_interval_inc hdegf (some af) (some bf) hlohi_f hpos_f).2.mpr
                (by simp [realSign_eq_lt0.mpr haf_lt, realSign_eq_gt0.mpr hgt, hasRootInc])
              obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := h1
              exact hno_f ⟨r, hr1, hr2, hr0⟩
            have hbg_le : g.eval bg ≤ 0 := by
              by_contra hgt; push Not at hgt
              have h1 := (roots_in_interval_inc hdegg (some ag) (some bg) hlohi_g hpos_g).2.mpr
                (by simp [realSign_eq_lt0.mpr hag_lt, realSign_eq_gt0.mpr hgt, hasRootInc])
              obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := h1
              exact hno_g ⟨r, hr1, hr2, hr0⟩
            have hft : f.eval tf < 0 := lt_of_lt_of_le (hmf
              ⟨(fun _ ha ↦ by cases ha; exact (htf.1 af rfl).le),
               (fun _ hb ↦ by cases hb; exact (htf.2 bf rfl).le)⟩
              ⟨(fun _ ha ↦ by cases ha; exact (hlohi_f af rfl bf rfl).le),
               (fun _ hb ↦ by cases hb; exact le_rfl)⟩ (htf.2 bf rfl)) hbf_le
            have hgt : g.eval tg < 0 := lt_of_lt_of_le (hmg
              ⟨(fun _ ha ↦ by cases ha; exact (htg.1 ag rfl).le),
               (fun _ hb ↦ by cases hb; exact (htg.2 bg rfl).le)⟩
              ⟨(fun _ ha ↦ by cases ha; exact (hlohi_g ag rfl bg rfl).le),
               (fun _ hb ↦ by cases hb; exact le_rfl)⟩ (htg.2 bg rfl)) hbg_le
            rw [realSign_eq_lt0.mpr hft, realSign_eq_lt0.mpr hgt]
      · -- `f(af) = 0` and `g(ag) = 0`, so `f(tf) > 0` and `g(tg) > 0`!
        have hag_eq : g.eval ag = 0 := realSign_eq_eq0.mp (hlo_s ▸ realSign_eq_eq0.mpr haf_eq)
        have hft : 0 < f.eval tf := haf_eq ▸ hmf
          ⟨(fun _ ha ↦ by cases ha; exact le_rfl), fun b hb ↦ (hlohi_f af rfl b hb).le⟩
          ⟨(fun _ ha ↦ by cases ha; exact (htf.1 af rfl).le), fun b hb ↦ (htf.2 b hb).le⟩ (htf.1 af rfl)
        have hgt : 0 < g.eval tg := hag_eq ▸ hmg
          ⟨(fun _ ha ↦ by cases ha; exact le_rfl), fun b hb ↦ (hlohi_g ag rfl b hb).le⟩
          ⟨(fun _ ha ↦ by cases ha; exact (htg.1 ag rfl).le), fun b hb ↦ (htg.2 b hb).le⟩ (htg.1 ag rfl)
        rw [realSign_eq_gt0.mpr hft, realSign_eq_gt0.mpr hgt]
      · -- `f(af) > 0` and `g(ag) > 0`, so `f(tf) > 0` and `g(tg) > 0`!
        have hag_gt : 0 < g.eval ag := realSign_eq_gt0.mp (hlo_s ▸ realSign_eq_gt0.mpr haf_gt)
        have hft : 0 < f.eval tf := haf_gt.trans (hmf
          ⟨(fun _ ha ↦ by cases ha; exact le_rfl), fun b hb ↦ (hlohi_f af rfl b hb).le⟩
          ⟨(fun _ ha ↦ by cases ha; exact (htf.1 af rfl).le), fun b hb ↦ (htf.2 b hb).le⟩ (htf.1 af rfl))
        have hgt : 0 < g.eval tg := hag_gt.trans (hmg
          ⟨(fun _ ha ↦ by cases ha; exact le_rfl), fun b hb ↦ (hlohi_g ag rfl b hb).le⟩
          ⟨(fun _ ha ↦ by cases ha; exact (htg.1 ag rfl).le), fun b hb ↦ (htg.2 b hb).le⟩ (htg.1 ag rfl))
        rw [realSign_eq_gt0.mpr hft, realSign_eq_gt0.mpr hgt]

/-- Helper: sign-table segment of `f :: rest` on an open interval `(lo, hi)` where `f'` has constant
nonzero sign and no `q ∈ rest` has a root in `(lo, hi)`. -/
private noncomputable def intervalBlock (f : ℝ[X]) (rest : List ℝ[X])
    (lo hi : Option ℝ) : List (Fin (f :: rest).length → RealSign) := by
  classical
  let rs := f.roots.toFinset.filter fun r ↦
    (∀ a, lo = some a → a < r) ∧ (∀ b, hi = some b → r < b)
  exact
    match sortedList rs with
    | [] => [evalSigns (f :: rest) (midPt lo hi)]
    | r :: _ =>
        [evalSigns (f :: rest) (midPt lo (some r)),
         evalSigns (f :: rest) r,
         evalSigns (f :: rest) (midPt (some r) hi)]

/-- On an open interval `(lo, hi)` where `f'` and `g'` have the same constant nonzero sign and
endpoint signs of `f` and `g` match (and `rest_f` / `rest_g` have matching constant signs),
`intervalBlock f rest_f lo_f hi_f = intervalBlock g rest_g lo_g hi_g`. -/
private theorem intervalBlock_eq
    {f g : ℝ[X]} (hdegf : 1 ≤ f.natDegree) (hdegg : 1 ≤ g.natDegree)
    {rest_f rest_g : List ℝ[X]} (hlen : rest_f.length = rest_g.length)
    (lo_f hi_f lo_g hi_g : Option ℝ)
    (hlo_same : lo_f.isSome = lo_g.isSome) (hhi_same : hi_f.isSome = hi_g.isSome)
    (hlohi_f : ∀ a, lo_f = some a → ∀ b, hi_f = some b → a < b)
    (hlohi_g : ∀ a, lo_g = some a → ∀ b, hi_g = some b → a < b)
    (hderiv_nz_f : ∀ t, (∀ a, lo_f = some a → a < t) → (∀ b, hi_f = some b → t < b) →
      f.derivative.eval t ≠ 0)
    (hderiv_nz_g : ∀ t, (∀ a, lo_g = some a → a < t) → (∀ b, hi_g = some b → t < b) →
      g.derivative.eval t ≠ 0)
    (hderiv_eq : realSign (f.derivative.eval (midPt lo_f hi_f)) =
      realSign (g.derivative.eval (midPt lo_g hi_g)))
    (hno_rest_f : ∀ r ∈ allRoots rest_f, ¬ ((∀ a, lo_f = some a → a < r) ∧ (∀ b, hi_f = some b → r < b)))
    (hno_rest_g : ∀ r ∈ allRoots rest_g, ¬ ((∀ a, lo_g = some a → a < r) ∧ (∀ b, hi_g = some b → r < b)))
    (hrest_eq : ∀ i : Fin rest_f.length,
      evalSigns rest_f (midPt lo_f hi_f) i =
        evalSigns rest_g (midPt lo_g hi_g) ⟨i.1, hlen ▸ i.2⟩)
    (hlo_eq : lo_f.map (fun a ↦ realSign (f.eval a)) = lo_g.map (fun a ↦ realSign (g.eval a)))
    (hhi_eq : hi_f.map (fun b ↦ realSign (f.eval b)) = hi_g.map (fun b ↦ realSign (g.eval b))) :
    intervalBlock f rest_f lo_f hi_f =
      (intervalBlock g rest_g lo_g hi_g).map (fun σ i ↦ σ (Fin.cast (by simp [hlen]) i)) := by
  classical
  have hfnz : f ≠ 0 := fun h ↦ by simp [h] at hdegf
  have hgnz : g ≠ 0 := fun h ↦ by simp [h] at hdegg
  -- Helper: any two points in `(lo_f, hi_f)` have the same `rest_f` signs.
  have hrest_const_f : ∀ u v,
      ((∀ a, lo_f = some a → a < u) ∧ (∀ b, hi_f = some b → u < b)) →
      ((∀ a, lo_f = some a → a < v) ∧ (∀ b, hi_f = some b → v < b)) →
      evalSigns rest_f u = evalSigns rest_f v := by
    intro u v hu hv
    apply evalSigns_eq_of_no_roots
    intro r hr ⟨hr1, hr2⟩
    exact hno_rest_f r hr
      ⟨fun a ha ↦ lt_of_lt_of_le (lt_min (hu.1 a ha) (hv.1 a ha)) hr1,
       fun b hb ↦ lt_of_le_of_lt hr2 (max_lt (hu.2 b hb) (hv.2 b hb))⟩
  have hrest_const_g : ∀ u v,
      ((∀ a, lo_g = some a → a < u) ∧ (∀ b, hi_g = some b → u < b)) →
      ((∀ a, lo_g = some a → a < v) ∧ (∀ b, hi_g = some b → v < b)) →
      evalSigns rest_g u = evalSigns rest_g v := by
    intro u v hu hv
    apply evalSigns_eq_of_no_roots
    intro r hr ⟨hr1, hr2⟩
    exact hno_rest_g r hr
      ⟨fun a ha ↦ lt_of_lt_of_le (lt_min (hu.1 a ha) (hv.1 a ha)) hr1,
       fun b hb ↦ lt_of_le_of_lt hr2 (max_lt (hu.2 b hb) (hv.2 b hb))⟩
  have hmid_f : (∀ a, lo_f = some a → a < midPt lo_f hi_f) ∧
      (∀ b, hi_f = some b → midPt lo_f hi_f < b) :=
    ⟨fun a ha ↦ midPt_gt_lo ha (hlohi_f a ha), fun b hb ↦ midPt_lt_hi hb (fun a ha ↦ hlohi_f a ha b hb)⟩
  have hmid_g : (∀ a, lo_g = some a → a < midPt lo_g hi_g) ∧
      (∀ b, hi_g = some b → midPt lo_g hi_g < b) :=
    ⟨fun a ha ↦ midPt_gt_lo ha (hlohi_g a ha), fun b hb ↦ midPt_lt_hi hb (fun a ha ↦ hlohi_g a ha b hb)⟩
  -- Reduce the `f' < 0` case to `f' > 0` by negating `f` and `g`!
  have hcase_inc : ∀ (f' g' : ℝ[X]), 1 ≤ f'.natDegree → 1 ≤ g'.natDegree →
      (∀ t, (∀ a, lo_f = some a → a < t) → (∀ b, hi_f = some b → t < b) → 0 < f'.derivative.eval t) →
      (∀ t, (∀ a, lo_g = some a → a < t) → (∀ b, hi_g = some b → t < b) → 0 < g'.derivative.eval t) →
      lo_f.map (fun a ↦ realSign (f'.eval a)) = lo_g.map (fun a ↦ realSign (g'.eval a)) →
      hi_f.map (fun b ↦ realSign (f'.eval b)) = hi_g.map (fun b ↦ realSign (g'.eval b)) →
      ∀ (flip : RealSign → RealSign),
        (∀ t, realSign (f.eval t) = flip (realSign (f'.eval t))) →
        (∀ t, realSign (g.eval t) = flip (realSign (g'.eval t))) →
        (∀ t, f.eval t = 0 ↔ f'.eval t = 0) →
        (∀ t, g.eval t = 0 ↔ g'.eval t = 0) →
        intervalBlock f rest_f lo_f hi_f =
          (intervalBlock g rest_g lo_g hi_g).map (fun σ i ↦ σ (Fin.cast (by simp [hlen]) i)) := by
    intro f' g' hdf hdg hpf hpg hlo' hhi' flip hfl_f hfl_g h0_f h0_g
    have hrf := roots_in_interval_inc hdf lo_f hi_f hlohi_f hpf
    have hrg := roots_in_interval_inc hdg lo_g hi_g hlohi_g hpg
    let rsf := f.roots.toFinset.filter fun r ↦
      (∀ a, lo_f = some a → a < r) ∧ (∀ b, hi_f = some b → r < b)
    let rsg := g.roots.toFinset.filter fun r ↦
      (∀ a, lo_g = some a → a < r) ∧ (∀ b, hi_g = some b → r < b)
    have hcol_eq : ∀ u v,
        ((∀ a, lo_f = some a → a < u) ∧ (∀ b, hi_f = some b → u < b)) →
        ((∀ a, lo_g = some a → a < v) ∧ (∀ b, hi_g = some b → v < b)) →
        realSign (f.eval u) = realSign (g.eval v) →
        evalSigns (f :: rest_f) u = fun i ↦ evalSigns (g :: rest_g) v (Fin.cast (by simp [hlen]) i) := by
      intro u v hu hv hfg
      funext i
      cases i using Fin.cases with
      | zero => exact hfg
      | succ j =>
        change evalSigns rest_f u j = evalSigns rest_g v ⟨j.1, hlen ▸ j.2⟩
        rw [hrest_const_f u (midPt lo_f hi_f) hu hmid_f,
          hrest_const_g v (midPt lo_g hi_g) hv hmid_g]
        exact hrest_eq j
    change (match sortedList rsf with
      | [] => [evalSigns (f :: rest_f) (midPt lo_f hi_f)]
      | r :: _ => [evalSigns (f :: rest_f) (midPt lo_f (some r)),
                   evalSigns (f :: rest_f) r,
                   evalSigns (f :: rest_f) (midPt (some r) hi_f)]) =
      (match sortedList rsg with
      | [] => [evalSigns (g :: rest_g) (midPt lo_g hi_g)]
      | r :: _ => [evalSigns (g :: rest_g) (midPt lo_g (some r)),
                   evalSigns (g :: rest_g) r,
                   evalSigns (g :: rest_g) (midPt (some r) hi_g)]).map
        (fun (σ : Fin (g :: rest_g).length → RealSign) i ↦ σ (Fin.cast (by simp [hlen]) i))
    cases hsf : sortedList rsf with
    | nil =>
      have hno_f' : ¬ ∃ r, (∀ a, lo_f = some a → a < r) ∧ (∀ b, hi_f = some b → r < b) ∧ f'.eval r = 0 := by
        rintro ⟨r, hr1, hr2, hr0⟩
        have hmem : r ∈ rsf := Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfnz).mpr ((h0_f r).mpr hr0)), hr1, hr2⟩
        have hmem' : r ∈ sortedList rsf := (mem_sortedList_iff _ _).mpr hmem
        rw [hsf] at hmem'; exact List.not_mem_nil hmem'
      cases hsg : sortedList rsg with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        apply hcol_eq _ _ hmid_f hmid_g
        rw [hfl_f, hfl_g]
        exact congrArg flip (eval_sign_no_root_inc hdf hdg lo_f hi_f lo_g hi_g hlo_same hhi_same
          hlohi_f hlohi_g hpf hpg hlo' hhi' hno_f' hmid_f hmid_g)
      | cons rg _ =>
        exfalso
        have hmem : rg ∈ rsg := (mem_sortedList_iff _ _).mp (hsg ▸ List.mem_cons_self)
        obtain ⟨hroot, hrg1, hrg2⟩ := Finset.mem_filter.mp hmem
        have hrg0 : g'.eval rg = 0 := (h0_g rg).mp ((Polynomial.mem_roots hgnz).mp (Multiset.mem_toFinset.mp hroot))
        have htrue := hrg.2.mp ⟨rg, ⟨hrg1, hrg2⟩, hrg0⟩
        rw [← hlo', ← hhi'] at htrue
        obtain ⟨rf, ⟨hrf1, hrf2⟩, hrf0⟩ := hrf.2.mpr htrue
        exact hno_f' ⟨rf, hrf1, hrf2, hrf0⟩
    | cons rf _ =>
      have hmemf : rf ∈ rsf := (mem_sortedList_iff _ _).mp (hsf ▸ List.mem_cons_self)
      obtain ⟨hrootf, hrf1, hrf2⟩ := Finset.mem_filter.mp hmemf
      have hrf0 : f'.eval rf = 0 := (h0_f rf).mp ((Polynomial.mem_roots hfnz).mp (Multiset.mem_toFinset.mp hrootf))
      cases hsg : sortedList rsg with
      | nil =>
        exfalso
        have htrue := hrf.2.mp ⟨rf, ⟨hrf1, hrf2⟩, hrf0⟩
        rw [hlo', hhi'] at htrue
        obtain ⟨rg, ⟨hrg1, hrg2⟩, hrg0⟩ := hrg.2.mpr htrue
        have hmem : rg ∈ rsg := Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hgnz).mpr ((h0_g rg).mpr hrg0)), hrg1, hrg2⟩
        have hmem' : rg ∈ sortedList rsg := (mem_sortedList_iff _ _).mpr hmem
        rw [hsg] at hmem'; exact List.not_mem_nil hmem'
      | cons rg _ =>
        have hmemg : rg ∈ rsg := (mem_sortedList_iff _ _).mp (hsg ▸ List.mem_cons_self)
        obtain ⟨hrootg, hrg1, hrg2⟩ := Finset.mem_filter.mp hmemg
        have hrg0 : g'.eval rg = 0 := (h0_g rg).mp ((Polynomial.mem_roots hgnz).mp (Multiset.mem_toFinset.mp hrootg))
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        have hml_f : (∀ a, lo_f = some a → a < midPt lo_f (some rf)) ∧
            (∀ b, hi_f = some b → midPt lo_f (some rf) < b) :=
          ⟨fun a ha ↦ midPt_gt_lo ha (fun b hb ↦ by cases hb; exact hrf1 a ha),
           fun b hb ↦ (midPt_lt_hi rfl hrf1).trans (hrf2 b hb)⟩
        have hml_g : (∀ a, lo_g = some a → a < midPt lo_g (some rg)) ∧
            (∀ b, hi_g = some b → midPt lo_g (some rg) < b) :=
          ⟨fun a ha ↦ midPt_gt_lo ha (fun b hb ↦ by cases hb; exact hrg1 a ha),
           fun b hb ↦ (midPt_lt_hi rfl hrg1).trans (hrg2 b hb)⟩
        have hmr_f : (∀ a, lo_f = some a → a < midPt (some rf) hi_f) ∧
            (∀ b, hi_f = some b → midPt (some rf) hi_f < b) :=
          ⟨fun a ha ↦ (hrf1 a ha).trans (midPt_gt_lo rfl hrf2),
           fun b hb ↦ midPt_lt_hi hb (fun a ha ↦ by cases ha; exact hrf2 b hb)⟩
        have hmr_g : (∀ a, lo_g = some a → a < midPt (some rg) hi_g) ∧
            (∀ b, hi_g = some b → midPt (some rg) hi_g < b) :=
          ⟨fun a ha ↦ (hrg1 a ha).trans (midPt_gt_lo rfl hrg2),
           fun b hb ↦ midPt_lt_hi hb (fun a ha ↦ by cases ha; exact hrg2 b hb)⟩
        refine ⟨?_, ?_, ?_⟩
        · apply hcol_eq _ _ hml_f hml_g
          rw [hfl_f, hfl_g]
          have h1 : f'.eval (midPt lo_f (some rf)) < 0 := hrf0 ▸ hrf.1
            ⟨fun a ha ↦ (hml_f.1 a ha).le, fun b hb ↦ (hml_f.2 b hb).le⟩
            ⟨fun a ha ↦ (hrf1 a ha).le, fun b hb ↦ (hrf2 b hb).le⟩ (midPt_lt_hi rfl hrf1)
          have h2 : g'.eval (midPt lo_g (some rg)) < 0 := hrg0 ▸ hrg.1
            ⟨fun a ha ↦ (hml_g.1 a ha).le, fun b hb ↦ (hml_g.2 b hb).le⟩
            ⟨fun a ha ↦ (hrg1 a ha).le, fun b hb ↦ (hrg2 b hb).le⟩ (midPt_lt_hi rfl hrg1)
          rw [realSign_eq_lt0.mpr h1, realSign_eq_lt0.mpr h2]
        · apply hcol_eq _ _ ⟨hrf1, hrf2⟩ ⟨hrg1, hrg2⟩
          rw [hfl_f, hfl_g, realSign_eq_eq0.mpr hrf0, realSign_eq_eq0.mpr hrg0]
        · apply hcol_eq _ _ hmr_f hmr_g
          rw [hfl_f, hfl_g]
          have h1 : 0 < f'.eval (midPt (some rf) hi_f) := hrf0 ▸ hrf.1
            ⟨fun a ha ↦ (hrf1 a ha).le, fun b hb ↦ (hrf2 b hb).le⟩
            ⟨fun a ha ↦ (hmr_f.1 a ha).le, fun b hb ↦ (hmr_f.2 b hb).le⟩ (midPt_gt_lo rfl hrf2)
          have h2 : 0 < g'.eval (midPt (some rg) hi_g) := hrg0 ▸ hrg.1
            ⟨fun a ha ↦ (hrg1 a ha).le, fun b hb ↦ (hrg2 b hb).le⟩
            ⟨fun a ha ↦ (hmr_g.1 a ha).le, fun b hb ↦ (hmr_g.2 b hb).le⟩ (midPt_gt_lo rfl hrg2)
          rw [realSign_eq_gt0.mpr h1, realSign_eq_gt0.mpr h2]
  -- Split on the constant sign of `f.derivative` on `(lo_f, hi_f)`.
  have hconst_df : ∀ t, (∀ a, lo_f = some a → a < t) → (∀ b, hi_f = some b → t < b) →
      realSign (f.derivative.eval t) = realSign (f.derivative.eval (midPt lo_f hi_f)) := by
    intro t ht1 ht2
    apply realSign_eval_eq_of_no_roots
    intro u ⟨hu1, hu2⟩
    exact hderiv_nz_f u
      (fun a ha ↦ lt_of_lt_of_le (lt_min (ht1 a ha) (hmid_f.1 a ha)) hu1)
      (fun b hb ↦ lt_of_le_of_lt hu2 (max_lt (ht2 b hb) (hmid_f.2 b hb)))
  have hconst_dg : ∀ t, (∀ a, lo_g = some a → a < t) → (∀ b, hi_g = some b → t < b) →
      realSign (g.derivative.eval t) = realSign (g.derivative.eval (midPt lo_g hi_g)) := by
    intro t ht1 ht2
    apply realSign_eval_eq_of_no_roots
    intro u ⟨hu1, hu2⟩
    exact hderiv_nz_g u
      (fun a ha ↦ lt_of_lt_of_le (lt_min (ht1 a ha) (hmid_g.1 a ha)) hu1)
      (fun b hb ↦ lt_of_le_of_lt hu2 (max_lt (ht2 b hb) (hmid_g.2 b hb)))
  cases hs : realSign (f.derivative.eval (midPt lo_f hi_f)) with
  | eq0 => exact absurd (realSign_eq_eq0.mp hs) (hderiv_nz_f _ hmid_f.1 hmid_f.2)
  | gt0 =>
    refine hcase_inc f g hdegf hdegg
      (fun t ht1 ht2 ↦ realSign_eq_gt0.mp ((hconst_df t ht1 ht2).trans hs))
      (fun t ht1 ht2 ↦ realSign_eq_gt0.mp ((hconst_dg t ht1 ht2).trans (hderiv_eq.symm.trans hs)))
      hlo_eq hhi_eq id (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
  | lt0 =>
    let negSign : RealSign → RealSign
      | .lt0 => .gt0
      | .eq0 => .eq0
      | .gt0 => .lt0
    have hneg_sign : ∀ x : ℝ, realSign (-x) = negSign (realSign x) := fun x ↦ by
      rcases lt_trichotomy x 0 with h | rfl | h
      · rw [realSign_eq_lt0.mpr h, realSign_eq_gt0.mpr (neg_pos.mpr h)]
      · simp [realSign_eq_eq0.mpr rfl, negSign]
      · rw [realSign_eq_gt0.mpr h, realSign_eq_lt0.mpr (neg_lt_zero.mpr h)]
    have hneg_inv : ∀ s : RealSign, negSign (negSign s) = s := fun s ↦ by cases s <;> rfl
    refine hcase_inc (-f) (-g)
      (by rwa [Polynomial.natDegree_neg]) (by rwa [Polynomial.natDegree_neg])
      (fun t ht1 ht2 ↦ by
        rw [Polynomial.derivative_neg, Polynomial.eval_neg]
        exact neg_pos.mpr (realSign_eq_lt0.mp ((hconst_df t ht1 ht2).trans hs)))
      (fun t ht1 ht2 ↦ by
        rw [Polynomial.derivative_neg, Polynomial.eval_neg]
        exact neg_pos.mpr (realSign_eq_lt0.mp ((hconst_dg t ht1 ht2).trans (hderiv_eq.symm.trans hs))))
      (by
        cases lo_f <;> cases lo_g <;> simp at hlo_same hlo_eq ⊢
        rw [hneg_sign, hneg_sign, hlo_eq])
      (by
        cases hi_f <;> cases hi_g <;> simp at hhi_same hhi_eq ⊢
        rw [hneg_sign, hneg_sign, hhi_eq])
      negSign
      (fun t ↦ by rw [Polynomial.eval_neg, hneg_sign, hneg_inv])
      (fun t ↦ by rw [Polynomial.eval_neg, hneg_sign, hneg_inv])
      (fun t ↦ by simp) (fun t ↦ by simp)

/-- Connecting `mkSignTable` over `W ∪ f.roots` with the concatenation of `intervalBlock`s across
consecutive elements of `W`. -/
private theorem mkSignTable_union_roots (f : ℝ[X]) (hfnz : f ≠ 0) (rest : List ℝ[X]) :
    ∀ (ws : List ℝ) (lo : Option ℝ),
      ws.Pairwise (· < ·) →
      (∀ x ∈ ws, ∀ a, lo = some a → a < x) →
      (∀ (lo' hi' : Option ℝ),
          (∀ w ∈ ws, ¬ ((∀ a, lo' = some a → a < w) ∧ (∀ b, hi' = some b → w < b))) →
          (∀ a, lo = some a → ∀ t, (∀ c, lo' = some c → c < t) → a < t) →
          ∀ r₁ r₂,
            ((∀ a, lo' = some a → a < r₁) ∧ (∀ b, hi' = some b → r₁ < b)) →
            ((∀ a, lo' = some a → a < r₂) ∧ (∀ b, hi' = some b → r₂ < b)) →
            f.eval r₁ = 0 → f.eval r₂ = 0 → r₁ = r₂) →
      ∀ (R : Finset ℝ),
        (∀ x, x ∈ R ↔ x ∈ ws ∨ (f.eval x = 0 ∧ ∀ a, lo = some a → a < x)) →
        mkSignTable (f :: rest) (sortedList R) lo =
          match ws with
          | [] => intervalBlock f rest lo none
          | w :: _ =>
              intervalBlock f rest lo (some w) ++
              evalSigns (f :: rest) w ::
              mkSignTable (f :: rest) ((sortedList R).filter fun x ↦ decide (w < x)) (some w) := by
  classical
  intro ws lo hpw hlo hunique R hR
  cases ws with
  | nil =>
    -- `R` consists solely of the roots of `f` strictly above `lo` (at most one root!).
    let rs := f.roots.toFinset.filter fun r ↦
      (∀ a, lo = some a → a < r) ∧ (∀ b, (none : Option ℝ) = some b → r < b)
    have hR_eq : R = rs := by
      ext x
      simp only [hR, List.not_mem_nil, false_or, rs, Finset.mem_filter, Multiset.mem_toFinset,
        Polynomial.mem_roots hfnz, Polynomial.IsRoot.def]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun _ h ↦ by cases h⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
    rw [hR_eq]
    dsimp only [intervalBlock]
    cases hsr : sortedList rs with
    | nil => rfl
    | cons r tail =>
      have htail : tail = [] := by
        cases tail with
        | nil => rfl
        | cons r₂ _ =>
          exfalso
          have hpw_r := hsr ▸ sortedList_pairwise rs
          have hlt : r < r₂ := (List.pairwise_cons.mp hpw_r).1 r₂ List.mem_cons_self
          have hr1 : r ∈ rs := (mem_sortedList_iff _ _).mp (hsr ▸ List.mem_cons_self)
          have hr2 : r₂ ∈ rs := (mem_sortedList_iff _ _).mp
            (hsr ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          obtain ⟨h1a, h1b, h1c⟩ := Finset.mem_filter.mp hr1
          obtain ⟨h2a, h2b, h2c⟩ := Finset.mem_filter.mp hr2
          have heq := hunique lo none (fun _ h ↦ absurd h (List.not_mem_nil))
            (fun a ha t ht ↦ ht a ha) r r₂ ⟨h1b, h1c⟩ ⟨h2b, h2c⟩
            ((Polynomial.mem_roots hfnz).mp (Multiset.mem_toFinset.mp h1a))
            ((Polynomial.mem_roots hfnz).mp (Multiset.mem_toFinset.mp h2a))
          exact lt_irrefl r (heq ▸ hlt)
      subst htail
      rfl
  | cons w ws' =>
    have hw_gt : ∀ a, lo = some a → a < w := hlo w List.mem_cons_self
    have hw_lt_ws' : ∀ y ∈ ws', w < y := (List.pairwise_cons.mp hpw).1
    have hwR : w ∈ R := (hR w).mpr (Or.inl List.mem_cons_self)
    -- Split `sortedList R` around `w` into `< w`, `w`, and `> w`.
    let ltW := (sortedList R).filter fun x ↦ decide (x < w)
    let gtW := (sortedList R).filter fun x ↦ decide (w < x)
    have hsplit : sortedList R = ltW ++ w :: gtW := by
      apply list_eq_of_perm_pairwise_lt
      · refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun x ↦ ?_
        · exact (sortedList_pairwise R).imp ne_of_lt
        · have hnd_lt : ltW.Nodup := ((sortedList_pairwise R).filter _).imp ne_of_lt
          have hnd_gt : gtW.Nodup := ((sortedList_pairwise R).filter _).imp ne_of_lt
          rw [List.nodup_append]
          refine ⟨hnd_lt, List.nodup_cons.mpr ⟨fun hw_gt ↦ lt_irrefl w
            (of_decide_eq_true (List.mem_filter.mp hw_gt).2), hnd_gt⟩, fun a ha b hb ↦ ?_⟩
          have ha' : a < w := of_decide_eq_true (List.mem_filter.mp ha).2
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact ne_of_lt ha'
          · exact ne_of_lt (ha'.trans (of_decide_eq_true (List.mem_filter.mp hb').2))
        · simp only [List.mem_append, List.mem_cons, ltW, gtW, List.mem_filter,
            decide_eq_true_eq, mem_sortedList_iff]
          constructor
          · intro hx
            rcases lt_trichotomy x w with h | rfl | h
            · exact Or.inl ⟨hx, h⟩
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨hx, h⟩)
          · rintro (⟨hx, _⟩ | rfl | ⟨hx, _⟩)
            · exact hx
            · exact hwR
            · exact hx
      · exact sortedList_pairwise R
      · rw [List.pairwise_append]
        refine ⟨(sortedList_pairwise R).filter _,
          List.pairwise_cons.mpr ⟨fun b hb ↦ of_decide_eq_true (List.mem_filter.mp hb).2,
            (sortedList_pairwise R).filter _⟩,
          fun a ha b hb ↦ ?_⟩
        have ha' : a < w := of_decide_eq_true (List.mem_filter.mp ha).2
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact ha'
        · exact ha'.trans (of_decide_eq_true (List.mem_filter.mp hb').2)
    -- And `ltW` equals `sortedList rs` where `rs` is the set of roots of `f` in `(lo, w)` (length ≤ 1)!
    let rs := f.roots.toFinset.filter fun r ↦
      (∀ a, lo = some a → a < r) ∧ (∀ b, some w = some b → r < b)
    have hltW_eq : ltW = sortedList rs := by
      apply list_eq_of_perm_pairwise_lt
      · refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun x ↦ ?_
        · exact ((sortedList_pairwise R).filter _).imp ne_of_lt
        · exact (sortedList_pairwise rs).imp ne_of_lt
        · simp only [ltW, List.mem_filter, mem_sortedList_iff, decide_eq_true_eq, hR, rs,
            Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hfnz, Polynomial.IsRoot.def]
          constructor
          · rintro ⟨hmem | ⟨hf0, hlo_x⟩, hxw⟩
            · exfalso
              rcases List.mem_cons.mp hmem with rfl | hws'
              · exact lt_irrefl x hxw
              · exact lt_asymm hxw (hw_lt_ws' x hws')
            · exact ⟨hf0, hlo_x, fun b hb ↦ by cases hb; exact hxw⟩
          · rintro ⟨hf0, hlo_x, hxw⟩
            exact ⟨Or.inr ⟨hf0, hlo_x⟩, hxw w rfl⟩
      · exact (sortedList_pairwise R).filter _
      · exact sortedList_pairwise rs
    change mkSignTable (f :: rest) (sortedList R) lo =
      intervalBlock f rest lo (some w) ++ evalSigns (f :: rest) w :: mkSignTable (f :: rest) gtW (some w)
    rw [hsplit, hltW_eq]
    dsimp only [intervalBlock]
    cases hsr : sortedList rs with
    | nil => rfl
    | cons r tail =>
      have htail : tail = [] := by
        cases tail with
        | nil => rfl
        | cons r₂ _ =>
          exfalso
          have hpw_r := hsr ▸ sortedList_pairwise rs
          have hlt : r < r₂ := (List.pairwise_cons.mp hpw_r).1 r₂ List.mem_cons_self
          have hr1 : r ∈ rs := (mem_sortedList_iff _ _).mp (hsr ▸ List.mem_cons_self)
          have hr2 : r₂ ∈ rs := (mem_sortedList_iff _ _).mp
            (hsr ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          obtain ⟨h1a, h1b, h1c⟩ := Finset.mem_filter.mp hr1
          obtain ⟨h2a, h2b, h2c⟩ := Finset.mem_filter.mp hr2
          have hno_w : ∀ z ∈ w :: ws', ¬ ((∀ a, lo = some a → a < z) ∧
              (∀ b, some w = some b → z < b)) := by
            intro z hz ⟨_, hzw⟩
            have hz_lt : z < w := hzw w rfl
            rcases List.mem_cons.mp hz with rfl | hws'
            · exact lt_irrefl z hz_lt
            · exact lt_asymm hz_lt (hw_lt_ws' z hws')
          have heq := hunique lo (some w) hno_w (fun a ha t ht ↦ ht a ha) r r₂ ⟨h1b, h1c⟩ ⟨h2b, h2c⟩
            ((Polynomial.mem_roots hfnz).mp (Multiset.mem_toFinset.mp h1a))
            ((Polynomial.mem_roots hfnz).mp (Multiset.mem_toFinset.mp h2a))
          exact lt_irrefl r (heq ▸ hlt)
      subst htail
      rfl

/-- **Main Univariate Determinism Lemma (Cohen–Hörmander):**
Suppose `f :: rest_f` and `g :: rest_g` are lists of real polynomials of the same length with
`1 ≤ f.natDegree`, `1 ≤ g.natDegree`, matching zero/nonzero patterns on `rest_f`/`rest_g`, and
suppose on the sorted root lists `W_f := allRoots (f.derivative :: rest_f)` and
`W_g := allRoots (g.derivative :: rest_g)`:
1. `signTable (f.derivative :: rest_f)` matches `signTable (g.derivative :: rest_g)` (up to `hlen`),
2. at every pair of corresponding roots `(w_j, w'_j)` of `W_f` and `W_g`,
   `realSign (f.eval w_j) = realSign (g.eval w'_j)`.
Then `signTable (f :: rest_f)` matches `signTable (g :: rest_g)`. -/
theorem signTable_eq_of_deriv_and_root_signs_eq
    {f g : ℝ[X]} (hdegf : 1 ≤ f.natDegree) (hdegg : 1 ≤ g.natDegree)
    {rest_f rest_g : List ℝ[X]} (hlen : rest_f.length = rest_g.length)
    (hnz : ∀ i : Fin rest_f.length, rest_f.get i ≠ 0 ↔ rest_g.get ⟨i.1, hlen ▸ i.2⟩ ≠ 0)
    (htbl_eq : signTable (f.derivative :: rest_f) =
      (signTable (g.derivative :: rest_g)).map (fun σ i ↦ σ (Fin.cast (by simp [hlen]) i)))
    (hroot_eq : ∀ (j : ℕ) (hjf : j < (sortedList (allRoots (f.derivative :: rest_f))).length)
        (hjg : j < (sortedList (allRoots (g.derivative :: rest_g))).length),
      realSign (f.eval ((sortedList (allRoots (f.derivative :: rest_f)))[j]'hjf)) =
      realSign (g.eval ((sortedList (allRoots (g.derivative :: rest_g)))[j]'hjg))) :
    signTable (f :: rest_f) =
      (signTable (g :: rest_g)).map (fun σ i ↦ σ (Fin.cast (by simp [hlen]) i)) := by
  classical
  have hfnz : f ≠ 0 := fun h ↦ by simp [h] at hdegf
  have hgnz : g ≠ 0 := fun h ↦ by simp [h] at hdegg
  have hdfn : f.derivative ≠ 0 := by
    intro h0
    have hlc_d : f.derivative.coeff (f.natDegree - 1) = (f.natDegree : ℝ) * f.leadingCoeff := by
      rw [Polynomial.coeff_derivative]
      have h1 : f.natDegree - 1 + 1 = f.natDegree := by omega
      rw [h1, ← Polynomial.leadingCoeff, mul_comm, ← Nat.cast_add_one, h1]
    rw [h0, Polynomial.coeff_zero] at hlc_d
    have hn_ne : (f.natDegree : ℝ) ≠ 0 := by exact_mod_cast (by omega : f.natDegree ≠ 0)
    have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hfnz
    exact mul_ne_zero hn_ne hlc_ne hlc_d.symm
  have hdgn : g.derivative ≠ 0 := by
    intro h0
    have hlc_d : g.derivative.coeff (g.natDegree - 1) = (g.natDegree : ℝ) * g.leadingCoeff := by
      rw [Polynomial.coeff_derivative]
      have h1 : g.natDegree - 1 + 1 = g.natDegree := by omega
      rw [h1, ← Polynomial.leadingCoeff, mul_comm, ← Nat.cast_add_one, h1]
    rw [h0, Polynomial.coeff_zero] at hlc_d
    have hn_ne : (g.natDegree : ℝ) ≠ 0 := by exact_mod_cast (by omega : g.natDegree ≠ 0)
    have hlc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hgnz
    exact mul_ne_zero hn_ne hlc_ne hlc_d.symm
  -- Step 1: By induction on the remaining tails of `ws_f` and `ws_g`, show
  -- `signTableAt (W_f ∪ f.roots) (f :: rest_f)` matches `signTableAt (W_g ∪ g.roots) (g :: rest_g)`.
  let Wf := allRoots (f.derivative :: rest_f)
  let Wg := allRoots (g.derivative :: rest_g)
  have hlen_W : (sortedList Wf).length = (sortedList Wg).length := by
    have h1 := congrArg List.length htbl_eq
    simp only [signTable_length, List.length_map, sortedList_length] at h1 ⊢
    dsimp only [Wf, Wg]; omega
  -- Uniqueness of roots of `f` (and `g`) on any open interval disjoint from `Wf` (resp. `Wg`).
  have hunique_f : ∀ (lo' hi' : Option ℝ),
      (∀ w ∈ sortedList Wf, ¬ ((∀ a, lo' = some a → a < w) ∧ (∀ b, hi' = some b → w < b))) →
      ∀ r₁ r₂,
        ((∀ a, lo' = some a → a < r₁) ∧ (∀ b, hi' = some b → r₁ < b)) →
        ((∀ a, lo' = some a → a < r₂) ∧ (∀ b, hi' = some b → r₂ < b)) →
        f.eval r₁ = 0 → f.eval r₂ = 0 → r₁ = r₂ := by
    intro lo' hi' hno r₁ r₂ hr₁ hr₂ hf1 hf2
    by_contra hne
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact this r₂ r₁ hr₂ hr₁ hf2 hf1 (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    obtain ⟨c, ⟨hc1, hc2⟩, hcd⟩ :=
      exists_deriv_eq_zero hlt (Polynomial.continuous f).continuousOn (hf1.trans hf2.symm)
    rw [Polynomial.deriv] at hcd
    have hcW : c ∈ sortedList Wf := (mem_sortedList_iff _ _).mpr
      (mem_allRoots_iff.mpr ⟨f.derivative, List.mem_cons_self, hdfn, hcd⟩)
    exact hno c hcW
      ⟨fun a ha ↦ (hr₁.1 a ha).trans hc1, fun b hb ↦ hc2.trans (hr₂.2 b hb)⟩
  have hunique_g : ∀ (lo' hi' : Option ℝ),
      (∀ w ∈ sortedList Wg, ¬ ((∀ a, lo' = some a → a < w) ∧ (∀ b, hi' = some b → w < b))) →
      ∀ r₁ r₂,
        ((∀ a, lo' = some a → a < r₁) ∧ (∀ b, hi' = some b → r₁ < b)) →
        ((∀ a, lo' = some a → a < r₂) ∧ (∀ b, hi' = some b → r₂ < b)) →
        g.eval r₁ = 0 → g.eval r₂ = 0 → r₁ = r₂ := by
    intro lo' hi' hno r₁ r₂ hr₁ hr₂ hg1 hg2
    by_contra hne
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact this r₂ r₁ hr₂ hr₁ hg2 hg1 (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    obtain ⟨c, ⟨hc1, hc2⟩, hcd⟩ :=
      exists_deriv_eq_zero hlt (Polynomial.continuous g).continuousOn (hg1.trans hg2.symm)
    rw [Polynomial.deriv] at hcd
    have hcW : c ∈ sortedList Wg := (mem_sortedList_iff _ _).mpr
      (mem_allRoots_iff.mpr ⟨g.derivative, List.mem_cons_self, hdgn, hcd⟩)
    exact hno c hcW
      ⟨fun a ha ↦ (hr₁.1 a ha).trans hc1, fun b hb ↦ hc2.trans (hr₂.2 b hb)⟩
  -- Main induction over synchronized suffixes `ws_f` and `ws_g`!
  have hmain : ∀ (ws_f ws_g : List ℝ) (lo_f lo_g : Option ℝ),
      ws_f.length = ws_g.length →
      lo_f.isSome = lo_g.isSome →
      ws_f.Pairwise (· < ·) →
      ws_g.Pairwise (· < ·) →
      (∀ x ∈ ws_f, ∀ a, lo_f = some a → a < x) →
      (∀ x ∈ ws_g, ∀ a, lo_g = some a → a < x) →
      (∀ r ∈ Wf, (∀ a, lo_f = some a → a < r) → r ∈ ws_f) →
      (∀ r ∈ Wg, (∀ a, lo_g = some a → a < r) → r ∈ ws_g) →
      (∀ w ∈ ws_f, w ∈ Wf) →
      (∀ w ∈ ws_g, w ∈ Wg) →
      lo_f.map (fun a ↦ realSign (f.eval a)) = lo_g.map (fun a ↦ realSign (g.eval a)) →
      mkSignTable (f.derivative :: rest_f) ws_f lo_f =
        (mkSignTable (g.derivative :: rest_g) ws_g lo_g).map
          (fun σ i ↦ σ (Fin.cast (by simp [hlen]) i)) →
      (∀ (j : ℕ) (hjf : j < ws_f.length) (hjg : j < ws_g.length),
        realSign (f.eval (ws_f[j]'hjf)) = realSign (g.eval (ws_g[j]'hjg))) →
      ∀ (Rf Rg : Finset ℝ),
        (∀ x, x ∈ Rf ↔ x ∈ ws_f ∨ (f.eval x = 0 ∧ ∀ a, lo_f = some a → a < x)) →
        (∀ x, x ∈ Rg ↔ x ∈ ws_g ∨ (g.eval x = 0 ∧ ∀ a, lo_g = some a → a < x)) →
        mkSignTable (f :: rest_f) (sortedList Rf) lo_f =
          (mkSignTable (g :: rest_g) (sortedList Rg) lo_g).map
            (fun σ i ↦ σ (Fin.cast (by simp [hlen]) i)) := by
    intro ws_f
    induction ws_f with
    | nil =>
      intro ws_g lo_f lo_g hwl hlos hpwf hpwg hlof hlog hallf hallg hsubf hsubg hlo_fg
        hmk_eq _ Rf Rg hRf hRg
      cases ws_g with
      | cons _ _ => simp at hwl
      | nil =>
        have h1 := mkSignTable_union_roots f hfnz rest_f [] lo_f hpwf hlof
          (fun lo' hi' _ hlt r₁ r₂ hr₁ hr₂ hf1 hf2 ↦ hunique_f lo' hi' (fun w hw ⟨hw1, _⟩ ↦
            List.not_mem_nil (hallf w ((mem_sortedList_iff _ _).mp hw) (fun a ha ↦ hlt a ha w hw1)))
            r₁ r₂ hr₁ hr₂ hf1 hf2) Rf hRf
        have h2 := mkSignTable_union_roots g hgnz rest_g [] lo_g hpwg hlog
          (fun lo' hi' _ hlt r₁ r₂ hr₁ hr₂ hg1 hg2 ↦ hunique_g lo' hi' (fun w hw ⟨hw1, _⟩ ↦
            List.not_mem_nil (hallg w ((mem_sortedList_iff _ _).mp hw) (fun a ha ↦ hlt a ha w hw1)))
            r₁ r₂ hr₁ hr₂ hg1 hg2) Rg hRg
        rw [h1, h2]
        simp only [mkSignTable, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmk_eq
        refine intervalBlock_eq hdegf hdegg hlen lo_f none lo_g none hlos rfl
          (fun _ _ _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h) ?_ ?_ ?_ ?_ ?_ ?_ hlo_fg rfl
        · intro t ht _ h0
          exact List.not_mem_nil (hallf t (mem_allRoots_iff.mpr ⟨f.derivative, List.mem_cons_self, hdfn, h0⟩) ht)
        · intro t ht _ h0
          exact List.not_mem_nil (hallg t (mem_allRoots_iff.mpr ⟨g.derivative, List.mem_cons_self, hdgn, h0⟩) ht)
        · exact congrFun hmk_eq 0
        · intro r hr ⟨hr1, _⟩
          have hrW : r ∈ Wf := by
            obtain ⟨q, hq, hqnz, hqr⟩ := mem_allRoots_iff.mp hr
            exact mem_allRoots_iff.mpr ⟨q, List.mem_cons_of_mem _ hq, hqnz, hqr⟩
          exact List.not_mem_nil (hallf r hrW hr1)
        · intro r hr ⟨hr1, _⟩
          have hrW : r ∈ Wg := by
            obtain ⟨q, hq, hqnz, hqr⟩ := mem_allRoots_iff.mp hr
            exact mem_allRoots_iff.mpr ⟨q, List.mem_cons_of_mem _ hq, hqnz, hqr⟩
          exact List.not_mem_nil (hallg r hrW hr1)
        · intro i
          exact congrFun hmk_eq i.succ
    | cons wf ws_f' ih =>
      intro ws_g lo_f lo_g hwl hlos hpwf hpwg hlof hlog hallf hallg hsubf hsubg hlo_fg
        hmk_eq hrt_eq Rf Rg hRf hRg
      cases ws_g with
      | nil => simp at hwl
      | cons wg ws_g' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hwl
        have hpwf' : ws_f'.Pairwise (· < ·) := (List.pairwise_cons.mp hpwf).2
        have hwf_lt : ∀ y ∈ ws_f', wf < y := (List.pairwise_cons.mp hpwf).1
        have hpwg' : ws_g'.Pairwise (· < ·) := (List.pairwise_cons.mp hpwg).2
        have hwg_lt : ∀ y ∈ ws_g', wg < y := (List.pairwise_cons.mp hpwg).1
        simp only [mkSignTable, List.map_cons, List.cons.injEq] at hmk_eq
        obtain ⟨hmid_eq, hpt_eq, htail_eq⟩ := hmk_eq
        have hw_fg : realSign (f.eval wf) = realSign (g.eval wg) :=
          hrt_eq 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        -- Apply `mkSignTable_union_roots` to both sides.
        have h1 := mkSignTable_union_roots f hfnz rest_f (wf :: ws_f') lo_f hpwf hlof
          (fun lo' hi' hno hlt r₁ r₂ hr₁ hr₂ hf1 hf2 ↦ hunique_f lo' hi'
            (fun w hw ⟨hw1, hw2⟩ ↦ hno w (hallf w ((mem_sortedList_iff _ _).mp hw)
              (fun a ha ↦ hlt a ha w hw1)) ⟨hw1, hw2⟩) r₁ r₂ hr₁ hr₂ hf1 hf2) Rf hRf
        have h2 := mkSignTable_union_roots g hgnz rest_g (wg :: ws_g') lo_g hpwg hlog
          (fun lo' hi' hno hlt r₁ r₂ hr₁ hr₂ hg1 hg2 ↦ hunique_g lo' hi'
            (fun w hw ⟨hw1, hw2⟩ ↦ hno w (hallg w ((mem_sortedList_iff _ _).mp hw)
              (fun a ha ↦ hlt a ha w hw1)) ⟨hw1, hw2⟩) r₁ r₂ hr₁ hr₂ hg1 hg2) Rg hRg
        dsimp only at h1 h2
        rw [h1, h2, List.map_append, List.map_cons]
        congr 1
        · -- Interval block `(lo_f, wf)` matches `(lo_g, wg)`.
          refine intervalBlock_eq hdegf hdegg hlen lo_f (some wf) lo_g (some wg) hlos rfl
            (fun a ha b hb ↦ by cases hb; exact hlof wf List.mem_cons_self a ha)
            (fun a ha b hb ↦ by cases hb; exact hlog wg List.mem_cons_self a ha)
            ?_ ?_ (congrFun hmid_eq 0) ?_ ?_ (fun i ↦ congrFun hmid_eq i.succ) hlo_fg
            (by simpa using hw_fg)
          · intro t ht1 ht2 h0
            have htW : t ∈ Wf := mem_allRoots_iff.mpr ⟨f.derivative, List.mem_cons_self, hdfn, h0⟩
            rcases List.mem_cons.mp (hallf t htW ht1) with rfl | hmem
            · exact lt_irrefl t (ht2 t rfl)
            · exact lt_asymm (ht2 wf rfl) (hwf_lt t hmem)
          · intro t ht1 ht2 h0
            have htW : t ∈ Wg := mem_allRoots_iff.mpr ⟨g.derivative, List.mem_cons_self, hdgn, h0⟩
            rcases List.mem_cons.mp (hallg t htW ht1) with rfl | hmem
            · exact lt_irrefl t (ht2 t rfl)
            · exact lt_asymm (ht2 wg rfl) (hwg_lt t hmem)
          · intro r hr ⟨hr1, hr2⟩
            have hrW : r ∈ Wf := by
              obtain ⟨q, hq, hqnz, hqr⟩ := mem_allRoots_iff.mp hr
              exact mem_allRoots_iff.mpr ⟨q, List.mem_cons_of_mem _ hq, hqnz, hqr⟩
            rcases List.mem_cons.mp (hallf r hrW hr1) with rfl | hmem
            · exact lt_irrefl r (hr2 r rfl)
            · exact lt_asymm (hr2 wf rfl) (hwf_lt r hmem)
          · intro r hr ⟨hr1, hr2⟩
            have hrW : r ∈ Wg := by
              obtain ⟨q, hq, hqnz, hqr⟩ := mem_allRoots_iff.mp hr
              exact mem_allRoots_iff.mpr ⟨q, List.mem_cons_of_mem _ hq, hqnz, hqr⟩
            rcases List.mem_cons.mp (hallg r hrW hr1) with rfl | hmem
            · exact lt_irrefl r (hr2 r rfl)
            · exact lt_asymm (hr2 wg rfl) (hwg_lt r hmem)
        · congr 1
          · -- Point column at `wf` matches `wg`.
            funext i
            cases i using Fin.cases with
            | zero => exact hw_fg
            | succ j => exact congrFun hpt_eq j.succ
          · -- Suffix via IH!
            let Rf' := Rf.filter fun x ↦ wf < x
            let Rg' := Rg.filter fun x ↦ wg < x
            have hsr_f : (sortedList Rf).filter (fun x ↦ decide (wf < x)) = sortedList Rf' := by
              apply list_eq_of_perm_pairwise_lt
              · refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun x ↦ ?_
                · exact ((sortedList_pairwise Rf).filter _).imp ne_of_lt
                · exact (sortedList_pairwise Rf').imp ne_of_lt
                · simp [mem_sortedList_iff, Rf']
              · exact (sortedList_pairwise Rf).filter _
              · exact sortedList_pairwise Rf'
            have hsr_g : (sortedList Rg).filter (fun x ↦ decide (wg < x)) = sortedList Rg' := by
              apply list_eq_of_perm_pairwise_lt
              · refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun x ↦ ?_
                · exact ((sortedList_pairwise Rg).filter _).imp ne_of_lt
                · exact (sortedList_pairwise Rg').imp ne_of_lt
                · simp [mem_sortedList_iff, Rg']
              · exact (sortedList_pairwise Rg).filter _
              · exact sortedList_pairwise Rg'
            rw [hsr_f, hsr_g]
            refine ih ws_g' (some wf) (some wg) hwl rfl hpwf' hpwg'
              (fun y hy a ha ↦ by cases ha; exact hwf_lt y hy)
              (fun y hy a ha ↦ by cases ha; exact hwg_lt y hy)
              (fun r hr hgt ↦ by
                have hwr : wf < r := hgt wf rfl
                rcases List.mem_cons.mp (hallf r hr fun a ha ↦
                  (hlof wf List.mem_cons_self a ha).trans hwr) with rfl | hmem
                · exact absurd hwr (lt_irrefl r)
                · exact hmem)
              (fun r hr hgt ↦ by
                have hwr : wg < r := hgt wg rfl
                rcases List.mem_cons.mp (hallg r hr fun a ha ↦
                  (hlog wg List.mem_cons_self a ha).trans hwr) with rfl | hmem
                · exact absurd hwr (lt_irrefl r)
                · exact hmem)
              (fun w hw ↦ hsubf w (List.mem_cons_of_mem _ hw))
              (fun w hw ↦ hsubg w (List.mem_cons_of_mem _ hw))
              (by simpa using hw_fg) htail_eq
              (fun j hjf hjg ↦ hrt_eq (j + 1) (Nat.succ_lt_succ hjf) (Nat.succ_lt_succ hjg))
              Rf' Rg' ?_ ?_
            · intro x
              simp only [Rf', Finset.mem_filter, hRf]
              constructor
              · rintro ⟨hmem | ⟨hf0, _⟩, hwx⟩
                · rcases List.mem_cons.mp hmem with rfl | hws'
                  · exact absurd hwx (lt_irrefl x)
                  · exact Or.inl hws'
                · exact Or.inr ⟨hf0, fun a ha ↦ by cases ha; exact hwx⟩
              · rintro (hws' | ⟨hf0, hwx⟩)
                · exact ⟨Or.inl (List.mem_cons_of_mem _ hws'), hwf_lt x hws'⟩
                · exact ⟨Or.inr ⟨hf0, fun a ha ↦ (hlof wf List.mem_cons_self a ha).trans (hwx wf rfl)⟩,
                    hwx wf rfl⟩
            · intro x
              simp only [Rg', Finset.mem_filter, hRg]
              constructor
              · rintro ⟨hmem | ⟨hg0, _⟩, hwx⟩
                · rcases List.mem_cons.mp hmem with rfl | hws'
                  · exact absurd hwx (lt_irrefl x)
                  · exact Or.inl hws'
                · exact Or.inr ⟨hg0, fun a ha ↦ by cases ha; exact hwx⟩
              · rintro (hws' | ⟨hg0, hwx⟩)
                · exact ⟨Or.inl (List.mem_cons_of_mem _ hws'), hwg_lt x hws'⟩
                · exact ⟨Or.inr ⟨hg0, fun a ha ↦ (hlog wg List.mem_cons_self a ha).trans (hwx wg rfl)⟩,
                    hwx wg rfl⟩
  -- Step 2: Instantiate `hmain` at `Wf ∪ f.roots` and `Wg ∪ g.roots`, then compress both sides!
  let Rf := Wf ∪ f.roots.toFinset
  let Rg := Wg ∪ g.roots.toFinset
  have hbig : signTableAt Rf (f :: rest_f) =
      (signTableAt Rg (g :: rest_g)).map (fun σ i ↦ σ (Fin.cast (by simp [hlen]) i)) := by
    exact hmain (sortedList Wf) (sortedList Wg) none none hlen_W rfl
      (sortedList_pairwise Wf) (sortedList_pairwise Wg)
      (fun _ _ _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h)
      (fun r hr _ ↦ (mem_sortedList_iff _ _).mpr hr)
      (fun r hr _ ↦ (mem_sortedList_iff _ _).mpr hr)
      (fun w hw ↦ (mem_sortedList_iff _ _).mp hw)
      (fun w hw ↦ (mem_sortedList_iff _ _).mp hw)
      rfl htbl_eq hroot_eq Rf Rg
      (fun x ↦ by
        simp only [Rf, Finset.mem_union, mem_sortedList_iff, Multiset.mem_toFinset,
          Polynomial.mem_roots hfnz, Polynomial.IsRoot.def]
        exact ⟨fun h ↦ h.imp id fun h0 ↦ ⟨h0, fun _ hc ↦ by cases hc⟩,
          fun h ↦ h.imp id fun h0 ↦ h0.1⟩)
      (fun x ↦ by
        simp only [Rg, Finset.mem_union, mem_sortedList_iff, Multiset.mem_toFinset,
          Polynomial.mem_roots hgnz, Polynomial.IsRoot.def]
        exact ⟨fun h ↦ h.imp id fun h0 ↦ ⟨h0, fun _ hc ↦ by cases hc⟩,
          fun h ↦ h.imp id fun h0 ↦ h0.1⟩)
  have hsub_f : allRoots (f :: rest_f) ⊆ Rf := by
    intro r hr
    obtain ⟨q, hq, hqnz, hqr⟩ := mem_allRoots_iff.mp hr
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfnz).mpr hqr))
    · exact Finset.mem_union_left _ (mem_allRoots_iff.mpr ⟨q, List.mem_cons_of_mem _ hq', hqnz, hqr⟩)
  have hsub_g : allRoots (g :: rest_g) ⊆ Rg := by
    intro r hr
    obtain ⟨q, hq, hqnz, hqr⟩ := mem_allRoots_iff.mp hr
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hgnz).mpr hqr))
    · exact Finset.mem_union_left _ (mem_allRoots_iff.mpr ⟨q, List.mem_cons_of_mem _ hq', hqnz, hqr⟩)
  rw [← compressTable_signTableAt hsub_f, ← compressTable_signTableAt hsub_g, hbig]
  -- Show `compressTable` commutes with reindexing along `hlen`!
  have hnz_eq : ∀ i : Fin (f :: rest_f).length,
      decide ((f :: rest_f).get i ≠ 0) =
        decide ((g :: rest_g).get (Fin.cast (by simp [hlen]) i) ≠ 0) := by
    intro i
    cases i using Fin.cases with
    | zero => simp [hfnz, hgnz]
    | succ j =>
      simp only [List.get_eq_getElem, Fin.val_succ, Fin.val_cast, List.getElem_cons_succ,
        decide_eq_decide]
      exact hnz j
  have hcomp_map : ∀ L : List (Fin (g :: rest_g).length → RealSign),
      compressTable (fun i : Fin (f :: rest_f).length ↦ decide ((f :: rest_f).get i ≠ 0))
        (L.map fun σ i ↦ σ (Fin.cast (by simp [hlen]) i)) =
      (compressTable (fun i : Fin (g :: rest_g).length ↦ decide ((g :: rest_g).get i ≠ 0)) L).map
        (fun σ i ↦ σ (Fin.cast (by simp [hlen]) i)) := by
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
          have hiff : (∃ i : Fin (f :: rest_f).length, decide ((f :: rest_f).get i ≠ 0) = true ∧
              p (Fin.cast (by simp [hlen]) i) = .eq0) ↔
              (∃ i : Fin (g :: rest_g).length, decide ((g :: rest_g).get i ≠ 0) = true ∧
              p i = .eq0) := by
            constructor
            · rintro ⟨i, hi1, hi2⟩
              exact ⟨Fin.cast (by simp [hlen]) i, by rwa [← hnz_eq i], hi2⟩
            · rintro ⟨i, hi1, hi2⟩
              refine ⟨Fin.cast (by simp [hlen]) i, ?_, by simpa using hi2⟩
              rw [hnz_eq]; simpa using hi1
          by_cases hex : ∃ i : Fin (g :: rest_g).length,
              decide ((g :: rest_g).get i ≠ 0) = true ∧ p i = .eq0
          · rw [ite_eq_left (hiff.mpr hex), ite_eq_left hex, List.map_cons, List.map_cons, ih']
          · rw [ite_eq_right (fun h ↦ hex (hiff.mp h)), ite_eq_right hex, ih']
  exact hcomp_map (signTableAt Rg (g :: rest_g))

end HigherToposTheory.RealSemialgebraic
