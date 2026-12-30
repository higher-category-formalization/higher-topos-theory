module

public import HigherToposTheory.Chapter5.FiniteFundamentalGroup
public import HigherToposTheory.Chapter7.SpaceHomotopyDimensionComplete
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.SimplicialSet.Dimension
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

import HigherToposTheory.Chapter1.RealizationProductProbes
import HigherToposTheory.Chapter1.RealizedWhitehead
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Separation.Hausdorff

/-!
# Homotopy dimension of slices of spaces: `n = 1` CW homotopy-equivalence completion

Continuation of `HigherToposTheory.Chapter7.SpaceHomotopyDimensionComplete` toward
[HTT Example 7.2.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=736) (April 9, 2017,
printed p. 718), completing the full equivalence `(1) ⇔ (2) ⇔ (3)` in dimension `n = 1` for
every (possibly disconnected) Kan complex `X` in `KanCat.{u}` (and `(2) ⇔ (3)` for every
simplicial set `X : SSet.{u}`).

## Attribution

The dimension-one mathematical architecture (retaining the mounted `skeleton 2` retraction,
Nielsen–Schreier on the free fundamental group of a 1-dimensional simplicial graph, the
simplicial bouquet `⋁_{b ∈ B} S¹`, and the graph-map homotopy lemma) and the literal
edge-square filling receiver (`square_of_path_classes` via the compact-Hausdorff quotient map
`P(s, t)`) are adapted from `@Yonoha`'s contributions on Hub `#3586`:
- Dimension-one graph-map / Nielsen–Schreier / bouquet proof architecture:
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3586#issuecomment-8022706574
- Literal edge-square filling construction (`square_of_path_classes`, `squareToHomotopy`,
  `square_roundtrip`):
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3586#issuecomment-8028244406

## Scope

This module completes `(1) ⇔ (2) ⇔ (3)` of HTT Example 7.2.1.4 for `n = 1` (joining the
previously proved `n = -1` and `n = 0` cases in `SpaceHomotopyDimensionComplete`). The
`n ≥ 3` Wall stabilization case remains open, and `n = 2` is excluded by the source statement.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet MonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial unitInterval Topology SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Literal edge-square filling receiver

Adapted from `@Yonoha`'s Lean-4.36-verified construction on Hub `#3586`:
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3586#issuecomment-8028244406
-/

namespace EdgeSquare

private def lo (t : I) : ℝ := min (2 * (t : ℝ)) 1
private def hi (t : I) : ℝ := max (2 * (t : ℝ) - 1) 0

private theorem lo_mem (t : I) : lo t ∈ I := by
  unfold lo
  exact ⟨le_min (by linarith [t.property.1]) zero_le_one, min_le_right _ _⟩

private theorem hi_mem (t : I) : hi t ∈ I := by
  unfold hi
  exact ⟨le_max_right _ _, max_le (by linarith [t.property.2]) zero_le_one⟩

private theorem lo_hi_sum (t : I) : lo t + hi t = 2 * (t : ℝ) := by
  unfold lo hi
  by_cases h : 2 * (t : ℝ) ≤ 1
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right (le_of_not_ge h), max_eq_left (by linarith)]
    ring

private theorem lo_hi_gt (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) : hi t < lo t := by
  have ht0 : 0 < (t : ℝ) :=
    lt_of_le_of_ne t.property.1 (Ne.symm (unitInterval.coe_ne_zero.mpr h0))
  have ht1 : (t : ℝ) < 1 :=
    lt_of_le_of_ne t.property.2 (unitInterval.coe_ne_one.mpr h1)
  unfold lo hi
  by_cases h : 2 * (t : ℝ) ≤ 1
  · rw [min_eq_left h, max_eq_right (by linarith)]
    linarith
  · rw [min_eq_right (le_of_not_ge h), max_eq_left (by linarith)]
    linarith

private def coord (s t : I) : I :=
  ⟨(1 - (s : ℝ)) * lo t + (s : ℝ) * hi t, by
    have hl := lo_mem t
    have hh := hi_mem t
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) hl.1)
        (mul_nonneg s.property.1 hh.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr hl.2),
        mul_nonneg s.property.1 (sub_nonneg.mpr hh.2)]⟩

/-- Compact-Hausdorff quotient map `P : I × I → I × I` collapsing the two time-endpoint
segments `{s} × {0}` and `{s} × {1}` to `(0, 0)` and `(1, 1)` while mapping the two
concatenation boundaries `s = 0, 1` onto the four sides of the square. -/
def quotientMap (p : I × I) : I × I :=
  (coord p.1 p.2, coord (unitInterval.symm p.1) p.2)

private theorem quotientMap_cont : Continuous quotientMap := by
  unfold quotientMap coord lo hi unitInterval.symm
  fun_prop

private theorem coord_val (s t : I) :
    (coord s t : ℝ) = (1 - (s : ℝ)) * lo t + (s : ℝ) * hi t := rfl

private theorem coord_zero (t : I) : (coord 0 t : ℝ) = lo t := by simp [coord_val]
private theorem coord_one (t : I) : (coord 1 t : ℝ) = hi t := by simp [coord_val]

private theorem quotientMap_sum (p : I × I) :
    ((quotientMap p).1 : ℝ) + ((quotientMap p).2 : ℝ) = 2 * (p.2 : ℝ) := by
  change (coord p.1 p.2 : ℝ) + (coord (unitInterval.symm p.1) p.2 : ℝ) = _
  rw [coord_val, coord_val, unitInterval.coe_symm_eq, ← lo_hi_sum p.2]
  ring

private theorem quotientMap_surj : Function.Surjective quotientMap := by
  intro p
  let t : I := ⟨((p.1 : ℝ) + (p.2 : ℝ)) / 2, by
    constructor <;> linarith [p.1.property.1, p.1.property.2, p.2.property.1, p.2.property.2]⟩
  have hlo : (p.1 : ℝ) ≤ lo t := by
    unfold lo
    apply le_min
    · change (p.1 : ℝ) ≤ 2 * (((p.1 : ℝ) + (p.2 : ℝ)) / 2)
      linarith [p.2.property.1]
    · exact p.1.property.2
  have hhi : hi t ≤ (p.1 : ℝ) := by
    unfold hi
    apply max_le
    · change 2 * (((p.1 : ℝ) + (p.2 : ℝ)) / 2) - 1 ≤ (p.1 : ℝ)
      linarith [p.2.property.2]
    · exact p.1.property.1
  let s : I := ⟨(lo t - (p.1 : ℝ)) / (lo t - hi t),
    unitInterval.div_mem (sub_nonneg.mpr hlo) (sub_nonneg.mpr (hhi.trans hlo))
      (sub_le_sub_left hhi _)⟩
  have hmul : (s : ℝ) * (lo t - hi t) = lo t - (p.1 : ℝ) := by
    change (lo t - (p.1 : ℝ)) / (lo t - hi t) * (lo t - hi t) = _
    by_cases hz : lo t - hi t = 0
    · rw [hz, div_zero, zero_mul]
      linarith
    · exact div_mul_cancel₀ _ hz
  have hfirst : ((quotientMap (s, t)).1 : ℝ) = (p.1 : ℝ) := by
    change (1 - (s : ℝ)) * lo t + (s : ℝ) * hi t = _
    nlinarith [hmul]
  have hsecond : ((quotientMap (s, t)).2 : ℝ) = (p.2 : ℝ) := by
    have h := quotientMap_sum (s, t)
    change ((quotientMap (s, t)).1 : ℝ) + ((quotientMap (s, t)).2 : ℝ) =
      2 * (((p.1 : ℝ) + (p.2 : ℝ)) / 2) at h
    linarith
  exact ⟨(s, t), Prod.ext (Subtype.ext hfirst) (Subtype.ext hsecond)⟩

private theorem quotientMap_fiber (p q : I × I) (h : quotientMap p = quotientMap q) :
    p.2 = q.2 ∧ (p.1 = q.1 ∨ p.2 = 0 ∨ p.2 = 1) := by
  have ht : p.2 = q.2 := Subtype.ext (by
    have hp := quotientMap_sum p
    have hq := quotientMap_sum q
    rw [h] at hp
    linarith)
  refine ⟨ht, ?_⟩
  by_cases h0 : p.2 = 0
  · exact Or.inr (Or.inl h0)
  by_cases h1 : p.2 = 1
  · exact Or.inr (Or.inr h1)
  left
  have hfirst := congrArg (fun z : I × I => (z.1 : ℝ)) h
  change (1 - (p.1 : ℝ)) * lo p.2 + (p.1 : ℝ) * hi p.2 =
    (1 - (q.1 : ℝ)) * lo q.2 + (q.1 : ℝ) * hi q.2 at hfirst
  rw [← ht] at hfirst
  have hmul : ((p.1 : ℝ) - (q.1 : ℝ)) * (lo p.2 - hi p.2) = 0 := by nlinarith
  have hd := sub_pos.mpr (lo_hi_gt p.2 h0 h1)
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (ne_of_gt hd)))

private def half (t : I) : I :=
  ⟨(t : ℝ) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

private def later (t : I) : I :=
  ⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

private theorem lo_half (t : I) : lo (half t) = t := by
  unfold lo
  change min (2 * ((t : ℝ) / 2)) 1 = _
  rw [min_eq_left (by linarith [t.property.2])]
  ring

private theorem hi_half (t : I) : hi (half t) = 0 := by
  unfold hi
  change max (2 * ((t : ℝ) / 2) - 1) 0 = _
  exact max_eq_right (by linarith [t.property.2])

private theorem lo_later (t : I) : lo (later t) = 1 := by
  unfold lo
  change min (2 * (((t : ℝ) + 1) / 2)) 1 = _
  exact min_eq_right (by linarith [t.property.1])

private theorem hi_later (t : I) : hi (later t) = t := by
  unfold hi
  change max (2 * (((t : ℝ) + 1) / 2) - 1) 0 = _
  rw [max_eq_left (by linarith [t.property.1])]
  ring

private theorem quotientMap_bottom (x : I) : quotientMap (0, half x) = (x, 0) := by
  apply Prod.ext <;> apply Subtype.ext
  · change (coord 0 (half x) : ℝ) = _
    rw [coord_zero, lo_half]
  · change (coord (unitInterval.symm 0) (half x) : ℝ) = _
    rw [unitInterval.symm_zero, coord_one, hi_half, Set.Icc.coe_zero]

private theorem quotientMap_right (y : I) : quotientMap (0, later y) = (1, y) := by
  apply Prod.ext <;> apply Subtype.ext
  · change (coord 0 (later y) : ℝ) = _
    rw [coord_zero, lo_later, Set.Icc.coe_one]
  · change (coord (unitInterval.symm 0) (later y) : ℝ) = _
    rw [unitInterval.symm_zero, coord_one, hi_later]

private theorem quotientMap_left (y : I) : quotientMap (1, half y) = (0, y) := by
  apply Prod.ext <;> apply Subtype.ext
  · change (coord 1 (half y) : ℝ) = _
    rw [coord_one, hi_half, Set.Icc.coe_zero]
  · change (coord (unitInterval.symm 1) (half y) : ℝ) = _
    rw [unitInterval.symm_one, coord_zero, lo_half]

private theorem quotientMap_top (x : I) : quotientMap (1, later x) = (x, 1) := by
  apply Prod.ext <;> apply Subtype.ext
  · change (coord 1 (later x) : ℝ) = _
    rw [coord_one, hi_later]
  · change (coord (unitInterval.symm 1) (later x) : ℝ) = _
    rw [unitInterval.symm_one, coord_zero, lo_later, Set.Icc.coe_one]

private theorem quotientMap_zero_time (s : I) : quotientMap (s, 0) = (0, 0) := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [quotientMap, coord_val, lo, hi]

private theorem quotientMap_one_time (s : I) : quotientMap (s, 1) = (1, 1) := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [quotientMap, coord_val, lo, hi] <;> ring

private theorem trans_half {X : Type*} [TopologicalSpace X] {x₀ x₁ y₁ : X}
    (f : Path x₀ x₁) (g : Path x₁ y₁) (t : I) :
    (f.trans g) (half t) = f t := by
  have h : (half t : ℝ) ≤ 1 / 2 := by change (t : ℝ) / 2 ≤ 1 / 2; linarith [t.property.2]
  rw [Path.trans_apply, dite_eq_left h]
  congr 1
  apply Subtype.ext
  change 2 * ((t : ℝ) / 2) = _
  ring

private theorem trans_later {X : Type*} [TopologicalSpace X] {x₀ x₁ y₁ : X}
    (f : Path x₀ x₁) (g : Path x₁ y₁) (t : I) :
    (f.trans g) (later t) = g t := by
  by_cases ht : t = 0
  · subst t
    have h : (later 0 : ℝ) ≤ 1 / 2 := by change ((0 : ℝ) + 1) / 2 ≤ 1 / 2; norm_num
    rw [Path.trans_apply, dite_eq_left h]
    calc
      _ = f 1 := congrArg f (Subtype.ext (by change 2 * (((0 : ℝ) + 1) / 2) = 1; norm_num))
      _ = g 0 := f.target.trans g.source.symm
  · have hp : 0 < (t : ℝ) :=
      lt_of_le_of_ne t.property.1 (Ne.symm (unitInterval.coe_ne_zero.mpr ht))
    have h : ¬ (later t : ℝ) ≤ 1 / 2 := by change ¬ ((t : ℝ) + 1) / 2 ≤ 1 / 2; linarith
    rw [Path.trans_apply, dite_eq_right h]
    congr 1
    apply Subtype.ext
    change 2 * (((t : ℝ) + 1) / 2) - 1 = _
    ring

private theorem isQuotientMap_quotientMap : Topology.IsQuotientMap quotientMap :=
  .of_surjective_continuous quotientMap_surj quotientMap_cont

private theorem H_const_fiber {X : Type*} [TopologicalSpace X] {x₀ y₁ : X}
    {a b : Path x₀ y₁} (H : a.Homotopy b) (p q : I × I) (h : quotientMap p = quotientMap q) :
    H p = H q := by
  obtain ⟨ht, hs | h0 | h1⟩ := quotientMap_fiber p q h
  · exact congrArg H (Prod.ext hs ht)
  · have hq : q.2 = 0 := ht.symm.trans h0
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    change p2 = 0 at h0; change q2 = 0 at hq
    subst h0; subst hq; simp
  · have hq : q.2 = 1 := ht.symm.trans h1
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    change p2 = 1 at h1; change q2 = 1 at hq
    subst h1; subst hq; simp

/-- Descend a relative path homotopy `H : a.Homotopy b` through `quotientMap` to a continuous
square `I × I → X`. -/
def descend {X : Type*} [TopologicalSpace X] {x₀ y₁ : X} {a b : Path x₀ y₁}
    (H : a.Homotopy b) : C(I × I, X) where
  toFun p := H ((quotientMap_surj p).choose)
  continuous_toFun := by
    apply isQuotientMap_quotientMap.continuous_iff.2
    have hh : (fun p => H ((quotientMap_surj p).choose)) ∘ quotientMap = H := by
      funext x
      exact H_const_fiber H _ _ (quotientMap_surj (quotientMap x)).choose_spec
    rw [hh]
    exact map_continuous H

theorem descend_quotientMap {X : Type*} [TopologicalSpace X] {x₀ y₁ : X} {a b : Path x₀ y₁}
    (H : a.Homotopy b) (p : I × I) : descend H (quotientMap p) = H p :=
  H_const_fiber H _ _ (quotientMap_surj (quotientMap p)).choose_spec

/-- The descended square of a homotopy between `f.trans k₁` and `k₀.trans g` restricts on its
four sides to the literal paths `f, g, k₀, k₁`. -/
theorem square_four_faces {X : Type*} [TopologicalSpace X] {x₀ x₁ y₀ y₁ : X}
    (f : Path x₀ x₁) (g : Path y₀ y₁) (k₀ : Path x₀ y₀) (k₁ : Path x₁ y₁)
    (H : (f.trans k₁).Homotopy (k₀.trans g)) :
    (∀ t, descend H (t, 0) = f t) ∧
    (∀ t, descend H (t, 1) = g t) ∧
    (∀ t, descend H (0, t) = k₀ t) ∧
    (∀ t, descend H (1, t) = k₁ t) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro t
  · rw [← quotientMap_bottom t, descend_quotientMap, ContinuousMap.HomotopyWith.apply_zero]
    exact trans_half f k₁ t
  · rw [← quotientMap_top t, descend_quotientMap, ContinuousMap.HomotopyWith.apply_one]
    exact trans_later k₀ g t
  · rw [← quotientMap_left t, descend_quotientMap, ContinuousMap.HomotopyWith.apply_one]
    exact trans_half k₀ g t
  · rw [← quotientMap_right t, descend_quotientMap, ContinuousMap.HomotopyWith.apply_zero]
    exact trans_later f k₁ t

/-- **Literal edge-square filling receiver**: equality of path homotopy classes
`⟦f.trans k₁⟧ = ⟦k₀.trans g⟧` in any topological space `X` yields a continuous square
`F : C(I × I, X)` restricting literally to `f, g, k₀, k₁` on its four sides. -/
theorem square_of_path_classes {X : Type*} [TopologicalSpace X] {x₀ x₁ y₀ y₁ : X}
    (f : Path x₀ x₁) (g : Path y₀ y₁) (k₀ : Path x₀ y₀) (k₁ : Path x₁ y₁)
    (h : Path.Homotopic.Quotient.mk (f.trans k₁) = Path.Homotopic.Quotient.mk (k₀.trans g)) :
    ∃ F : C(I × I, X),
      (∀ t, F (t, 0) = f t) ∧
      (∀ t, F (t, 1) = g t) ∧
      (∀ t, F (0, t) = k₀ t) ∧
      (∀ t, F (1, t) = k₁ t) := by
  obtain ⟨H⟩ := Path.Homotopic.Quotient.exact h
  exact ⟨descend H, square_four_faces f g k₀ k₁ H⟩

/-- Reverse construction: any continuous square with prescribed four faces pulls back along
`quotientMap` to a relative path homotopy `(f.trans k₁).Homotopy (k₀.trans g)`. -/
def squareToHomotopy {X : Type*} [TopologicalSpace X] {x₀ x₁ y₀ y₁ : X}
    (f : Path x₀ x₁) (g : Path y₀ y₁) (k₀ : Path x₀ y₀) (k₁ : Path x₁ y₁) (F : C(I × I, X))
    (hf : ∀ t, F (t, 0) = f t) (hg : ∀ t, F (t, 1) = g t)
    (hk₀ : ∀ t, F (0, t) = k₀ t) (hk₁ : ∀ t, F (1, t) = k₁ t) :
    (f.trans k₁).Homotopy (k₀.trans g) where
  toHomotopy :=
    { toFun := F ∘ quotientMap
      continuous_toFun := F.continuous.comp quotientMap_cont
      map_zero_left := by
        intro t
        by_cases h : (t : ℝ) ≤ 1 / 2
        · let x : I := ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, h⟩⟩
          have ht : half x = t := Subtype.ext (by change (2 * (t : ℝ)) / 2 = _; ring)
          rw [← ht]
          change F (quotientMap (0, half x)) = (f.trans k₁) (half x)
          rw [quotientMap_bottom, hf, trans_half]
        · let x : I := ⟨2 * t - 1,
            unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.property.2⟩⟩
          have ht : later x = t := Subtype.ext (by change (2 * (t : ℝ) - 1 + 1) / 2 = _; ring)
          rw [← ht]
          change F (quotientMap (0, later x)) = (f.trans k₁) (later x)
          rw [quotientMap_right, hk₁, trans_later]
      map_one_left := by
        intro t
        by_cases h : (t : ℝ) ≤ 1 / 2
        · let x : I := ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, h⟩⟩
          have ht : half x = t := Subtype.ext (by change (2 * (t : ℝ)) / 2 = _; ring)
          rw [← ht]
          change F (quotientMap (1, half x)) = (k₀.trans g) (half x)
          rw [quotientMap_left, hk₀, trans_half]
        · let x : I := ⟨2 * t - 1,
            unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.property.2⟩⟩
          have ht : later x = t := Subtype.ext (by change (2 * (t : ℝ) - 1 + 1) / 2 = _; ring)
          rw [← ht]
          change F (quotientMap (1, later x)) = (k₀.trans g) (later x)
          rw [quotientMap_top, hg, trans_later] }
  prop' s := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · change F (quotientMap (s, 0)) = (f.trans k₁) 0
      rw [quotientMap_zero_time, hf, Path.source, Path.source]
    · change F (quotientMap (s, 1)) = (f.trans k₁) 1
      rw [quotientMap_one_time, hg, Path.target, Path.target]

/-- Descending `squareToHomotopy` recovers the original continuous square `F` verbatim. -/
theorem square_roundtrip {X : Type*} [TopologicalSpace X] {x₀ x₁ y₀ y₁ : X}
    (f : Path x₀ x₁) (g : Path y₀ y₁) (k₀ : Path x₀ y₀) (k₁ : Path x₁ y₁) (F : C(I × I, X))
    (hf : ∀ t, F (t, 0) = f t) (hg : ∀ t, F (t, 1) = g t)
    (hk₀ : ∀ t, F (0, t) = k₀ t) (hk₁ : ∀ t, F (1, t) = k₁ t) :
    descend (squareToHomotopy f g k₀ k₁ F hf hg hk₀ hk₁) = F := by
  ext p
  obtain ⟨z, rfl⟩ := quotientMap_surj p
  rw [descend_quotientMap]
  rfl

end EdgeSquare

/-! ### Section 2: One-dimensional simplicial sets (simplicial graphs) -/

/-- A simplicial set is one-dimensional if its `2`-skeleton (generated by simplices of dimension
`< 2`) is all of `L`. -/
@[expose] def IsOneDimensional (L : SSet.{u}) : Prop :=
  L.skeleton 2 = ⊤

/-- Characterization of `IsOneDimensional` by nondegenerate simplex dimensions. -/
theorem isOneDimensional_iff_dim_lt (L : SSet.{u}) :
    IsOneDimensional L ↔ ∀ s : L.N, s.dim < 2 := by
  rw [IsOneDimensional, ← top_le_iff, SSet.Subcomplex.le_iff_contains_nonDegenerate]
  constructor
  · intro h s
    exact (L.mem_skeleton_obj_iff_of_nonDegenerate ⟨s.simplex, s.nonDegenerate⟩ 2).1
      (h s.dim ⟨s.simplex, s.nonDegenerate⟩ trivial)
  · intro h n x _
    exact (L.mem_skeleton_obj_iff_of_nonDegenerate x 2).2 (h (SSet.N.mk x.1 x.2))

/-- Bridge between `IsOneDimensional` and Mathlib's `SSet.HasDimensionLT 2`. -/
theorem isOneDimensional_iff_hasDimensionLT (L : SSet.{u}) :
    IsOneDimensional L ↔ L.HasDimensionLT 2 := by
  rw [isOneDimensional_iff_dim_lt]
  constructor
  · intro h
    refine ⟨fun n hn ↦ ?_⟩
    ext x
    rw [SSet.mem_degenerate_iff_notMem_nonDegenerate]
    simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
    intro hx
    have hlt : n < 2 := h (SSet.N.mk x hx)
    omega
  · intro h s
    let : L.HasDimensionLT 2 := h
    exact L.dim_lt_of_nonDegenerate ⟨s.simplex, s.nonDegenerate⟩ 2

/-- The `2`-skeleton of any simplicial set is one-dimensional. -/
theorem isOneDimensional_skeleton_two (X : SSet.{u}) :
    IsOneDimensional (X.skeleton 2 : SSet.{u}) := by
  rw [isOneDimensional_iff_dim_lt]
  intro s
  have hnd : s.simplex.val ∈ X.nonDegenerate s.dim :=
    (SSet.Subcomplex.mem_nonDegenerate_iff _ _).1 s.nonDegenerate
  exact (X.mem_skeleton_obj_iff_of_nonDegenerate ⟨s.simplex.val, hnd⟩ 2).1 s.simplex.property

private theorem epi_two_to_one_eq_sigma (f : ⦋2⦌ ⟶ ⦋1⦌) [Epi f] :
    f = SimplexCategory.σ (0 : Fin 2) ∨ f = SimplexCategory.σ (1 : Fin 2) := by
  have hsurj : Function.Surjective f.toOrderHom :=
    (SimplexCategory.epi_iff_surjective (f := f)).1 inferInstance
  have h0 : f.toOrderHom 0 = 0 := by
    obtain ⟨i, hi⟩ := hsurj 0
    have hle : f.toOrderHom 0 ≤ f.toOrderHom i := f.toOrderHom.monotone (Fin.zero_le i)
    rw [hi] at hle
    exact Fin.le_zero_iff.1 hle
  have h2 : f.toOrderHom 2 = 1 := by
    obtain ⟨i, hi⟩ := hsurj 1
    have hle : f.toOrderHom i ≤ f.toOrderHom 2 := f.toOrderHom.monotone (Fin.le_last i)
    rw [hi] at hle
    exact le_antisymm (Fin.le_last _) hle
  have h1cases : (f.toOrderHom 1).val = 0 ∨ (f.toOrderHom 1).val = 1 := by
    have hlt : (f.toOrderHom 1).val < 2 := (f.toOrderHom 1).isLt
    omega
  rcases h1cases with h1 | h1
  · left
    ext i
    fin_cases i
    · exact congrArg Fin.val h0
    · exact h1
    · exact congrArg Fin.val h2
  · right
    ext i
    fin_cases i
    · exact congrArg Fin.val h0
    · exact h1
    · exact congrArg Fin.val h2

/-- Every `Edge.CompStruct` in a one-dimensional simplicial set is degenerate on at least one of
its first two legs, with the remaining leg equal to the composite. -/
private theorem compStruct_degenerate_of_isOneDimensional {L : SSet.{u}} (hL : IsOneDimensional L)
    {x₀ x₁ x₂ : L _⦋0⦌} {e₀₁ : L.Edge x₀ x₁} {e₁₂ : L.Edge x₁ x₂} {e₀₂ : L.Edge x₀ x₂}
    (c : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    (e₀₁.edge ∉ L.nonDegenerate 1 ∧ e₁₂.edge = e₀₂.edge) ∨
      (e₁₂.edge ∉ L.nonDegenerate 1 ∧ e₀₁.edge = e₀₂.edge) := by
  obtain ⟨d, f, hf, y, hy⟩ := L.exists_nonDegenerate c.simplex
  have hd : d < 2 := (isOneDimensional_iff_dim_lt L).1 hL (SSet.N.mk y.1 y.2)
  have hDegOfZero : ∀ (v : L _⦋0⦌), L.σ 0 v ∉ L.nonDegenerate 1 := fun v hnd ↦
    hnd (L.σ_mem_degenerate 0 v)
  match d, hd with
  | 0, _ =>
    have hf0 : f = SimplexCategory.const ⦋2⦌ ⦋0⦌ 0 := Subsingleton.elim _ _
    have hc : c.simplex = L.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op y.1 := by
      rw [hy, hf0]
    have hface : ∀ j : Fin 3, L.δ j c.simplex = L.σ 0 y.1 := by
      intro j
      change L.map (SimplexCategory.δ j).op c.simplex = L.map (SimplexCategory.σ (0 : Fin 1)).op y.1
      rw [hc, ← Functor.map_comp_apply, ← op_comp]
      have huniq : SimplexCategory.δ j ≫ SimplexCategory.const ⦋2⦌ ⦋0⦌ 0 =
          SimplexCategory.σ (0 : Fin 1) := Subsingleton.elim _ _
      rw [huniq]
    left
    refine ⟨?_, ?_⟩
    · rw [← c.d₂, hface 2]
      exact hDegOfZero y.1
    · rw [← c.d₀, ← c.d₁, hface 0, hface 1]
  | 1, _ =>
    rcases epi_two_to_one_eq_sigma f with rfl | rfl
    · left
      have h0 : L.δ 0 c.simplex = y.1 := by
        rw [hy]
        exact L.δ_comp_σ_self_apply (i := (0 : Fin 2)) y.1
      have h1 : L.δ 1 c.simplex = y.1 := by
        rw [hy]
        exact L.δ_comp_σ_succ_apply (i := (0 : Fin 2)) y.1
      have h2 : L.δ 2 c.simplex = L.σ 0 (L.δ 1 y.1) := by
        rw [hy]
        change L.map (SimplexCategory.δ (2 : Fin 3)).op (L.map (SimplexCategory.σ (0 : Fin 2)).op y.1) =
          L.map (SimplexCategory.σ (0 : Fin 1)).op (L.map (SimplexCategory.δ (1 : Fin 2)).op y.1)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
        have hcomp : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
            SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
          ext i; fin_cases i <;> rfl
        rw [hcomp]
      refine ⟨?_, ?_⟩
      · rw [← c.d₂, h2]
        exact hDegOfZero _
      · rw [← c.d₀, ← c.d₁, h0, h1]
    · right
      have h1 : L.δ 1 c.simplex = y.1 := by
        rw [hy]
        exact L.δ_comp_σ_self_apply (i := (1 : Fin 2)) y.1
      have h2 : L.δ 2 c.simplex = y.1 := by
        rw [hy]
        exact L.δ_comp_σ_succ_apply (i := (1 : Fin 2)) y.1
      have h0 : L.δ 0 c.simplex = L.σ 0 (L.δ 0 y.1) := by
        rw [hy]
        change L.map (SimplexCategory.δ (0 : Fin 3)).op (L.map (SimplexCategory.σ (1 : Fin 2)).op y.1) =
          L.map (SimplexCategory.σ (0 : Fin 1)).op (L.map (SimplexCategory.δ (0 : Fin 2)).op y.1)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
        have hcomp : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
            SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by
          ext i; fin_cases i <;> rfl
        rw [hcomp]
      refine ⟨?_, ?_⟩
      · rw [← c.d₀, h0]
        exact hDegOfZero _
      · rw [← c.d₂, ← c.d₁, h2, h1]

private theorem degenerate_edge_eq_id {L : SSet.{u}} {x y : L _⦋0⦌} (e : L.Edge x y)
    (hnd : e.edge ∉ L.nonDegenerate 1) : ∃ _ : x = y, e.edge = L.σ 0 x := by
  obtain ⟨d, g, _, v, hv⟩ := L.exists_nonDegenerate e.edge
  have hd0 : d = 0 := by
    by_contra hd0
    have hle : d ≤ 1 := SimplexCategory.len_le_of_epi g
    have hd1 : d = 1 := by omega
    subst hd1
    have hg : g = 𝟙 ⦋1⦌ := by
      have hs := (SimplexCategory.epi_iff_surjective (f := g)).1 inferInstance
      have h0 : g.toOrderHom 0 = 0 := by
        obtain ⟨j, hj⟩ := hs 0
        have hle : g.toOrderHom 0 ≤ g.toOrderHom j := g.toOrderHom.monotone (Fin.zero_le j)
        rw [hj] at hle
        exact Fin.le_zero_iff.1 hle
      have h1 : g.toOrderHom 1 = 1 := by
        obtain ⟨j, hj⟩ := hs 1
        have hle : g.toOrderHom j ≤ g.toOrderHom 1 := g.toOrderHom.monotone (Fin.le_last j)
        rw [hj] at hle
        exact le_antisymm (Fin.le_last _) hle
      ext i
      fin_cases i
      · exact congrArg Fin.val h0
      · exact congrArg Fin.val h1
    simp [hg] at hv
    exact hnd (hv.symm ▸ v.2)
  subst hd0
  have hg : g = SimplexCategory.σ (0 : Fin 1) := Subsingleton.elim _ _
  have he : e.edge = L.σ 0 v.1 := by rw [hv, hg]; rfl
  have hs0 : x = v.1 := by
    rw [← e.src_eq, he]
    exact L.δ_comp_σ_succ_apply (i := (0 : Fin 1)) v.1
  have ht0 : y = v.1 := by
    rw [← e.tgt_eq, he]
    exact L.δ_comp_σ_self_apply (i := (0 : Fin 1)) v.1
  exact ⟨hs0.trans ht0.symm, he.trans (congrArg (L.σ 0) hs0.symm)⟩

/-- The fundamental groupoid of any one-dimensional simplicial set is a free groupoid generated
by its nondegenerate `1`-simplices. -/
@[instance_reducible]
def isFreeGroupoid_fundamentalGroupoid_of_isOneDimensional {L : SSet.{u}}
    (hL : IsOneDimensional L) : IsFreeGroupoid L.FundamentalGroupoid where
  quiverGenerators :=
    ⟨fun a b ↦ { e : L.Edge a.pt b.pt // e.edge ∈ L.nonDegenerate 1 }⟩
  of e := SSet.FundamentalGroupoid.homMk e.1
  unique_lift := by
    intro X _ f
    classical
    let mapEdge : ∀ {x y : L _⦋0⦌}, L.Edge x y →
        ((SingleObj.star X : SingleObj X) ⟶ SingleObj.star X) :=
      fun {x y} e ↦
        if h : e.edge ∈ L.nonDegenerate 1 then
          @f (SSet.FundamentalGroupoid.mk x) (SSet.FundamentalGroupoid.mk y) ⟨e, h⟩
        else
          𝟙 (SingleObj.star X)
    have hComp : ∀ {x₀ x₁ x₂ : L _⦋0⦌} {e₀₁ : L.Edge x₀ x₁} {e₁₂ : L.Edge x₁ x₂}
        {e₀₂ : L.Edge x₀ x₂} (_ : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂),
        mapEdge e₀₁ ≫ mapEdge e₁₂ = mapEdge e₀₂ := by
      intro x₀ x₁ x₂ e₀₁ e₁₂ e₀₂ c
      rcases compStruct_degenerate_of_isOneDimensional hL c with ⟨hnd, heq⟩ | ⟨hnd, heq⟩
      · have h1 : mapEdge e₀₁ = 𝟙 _ := dite_eq_right hnd
        rw [h1, Category.id_comp]
        obtain ⟨hx, _⟩ := degenerate_edge_eq_id e₀₁ hnd
        subst hx
        have he' : e₁₂ = e₀₂ := SSet.Edge.ext heq
        rw [he']
      · have h2 : mapEdge e₁₂ = 𝟙 _ := dite_eq_right hnd
        rw [h2, Category.comp_id]
        obtain ⟨hx, _⟩ := degenerate_edge_eq_id e₁₂ hnd
        subst hx
        have he' : e₀₁ = e₀₂ := SSet.Edge.ext heq
        rw [he']
    refine ⟨SSet.FundamentalGroupoid.desc (fun _ ↦ SingleObj.star X) mapEdge hComp, ?_, ?_⟩
    · intro a b g
      let a' : L.FundamentalGroupoid := a
      let b' : L.FundamentalGroupoid := b
      let g' : { e : L.Edge a'.pt b'.pt // e.edge ∈ L.nonDegenerate 1 } := g
      change (SSet.FundamentalGroupoid.desc (fun _ ↦ SingleObj.star X) mapEdge hComp).map
        (SSet.FundamentalGroupoid.homMk g'.1) = f g
      rw [SSet.FundamentalGroupoid.desc_map_homMk]
      exact dite_eq_left g'.2
    · intro F hF
      refine SSet.FundamentalGroupoid.functor_ext (fun _ ↦ Subsingleton.elim _ _) (fun {x y} e ↦ ?_)
      simp only [SSet.FundamentalGroupoid.desc_map_homMk, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      by_cases hnd : e.edge ∈ L.nonDegenerate 1
      · change F.map (SSet.FundamentalGroupoid.homMk e) = mapEdge e
        dsimp only [mapEdge]
        rw [dite_eq_left hnd]
        exact hF (SSet.FundamentalGroupoid.mk x) (SSet.FundamentalGroupoid.mk y) ⟨e, hnd⟩
      · change F.map (SSet.FundamentalGroupoid.homMk e) = mapEdge e
        dsimp only [mapEdge]
        rw [dite_eq_right hnd]
        obtain ⟨hxy, he⟩ := degenerate_edge_eq_id e hnd
        subst hxy
        have hid : e = SSet.Edge.id x := SSet.Edge.ext he
        rw [hid, SSet.FundamentalGroupoid.homMk_id, F.map_id]
        rfl

/-- Connectedness of `L.FundamentalGroupoid` from `Subsingleton (π₀ L)` and a basepoint vertex. -/
theorem isConnected_fundamentalGroupoid_of_subsingleton_piZero {L : SSet.{u}}
    (hSub : Subsingleton (π₀ L)) (v₀ : L _⦋0⦌) :
    CategoryTheory.IsConnected L.FundamentalGroupoid := by
  have hSubZ : Subsingleton (ZerothHomotopy |L|) :=
    (realizationComponentEquiv L).symm.injective.subsingleton
  have hNonempty : Nonempty L.FundamentalGroupoid := ⟨SSet.FundamentalGroupoid.mk v₀⟩
  have hHom : ∀ x y : L.FundamentalGroupoid, Nonempty (x ⟶ y) := by
    intro x y
    have hJoin : Joined (realizedVertex x.pt) (realizedVertex y.pt) :=
      Quotient.exact (Subsingleton.elim (ZerothHomotopy.mk (realizedVertex x.pt))
        (ZerothHomotopy.mk (realizedVertex y.pt)))
    obtain ⟨p⟩ := hJoin
    obtain ⟨f, _⟩ := (realizationFundamentalGroupoidFunctor L).map_surjective
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p))
    exact ⟨f⟩
  exact CategoryTheory.isConnected_of_zigzag fun x y ↦
    ⟨[y], by simp [Zag]; exact Or.inl (hHom x y), rfl⟩

/-- The topological fundamental group of the realization of any connected one-dimensional
simplicial set is a free group. -/
theorem isFreeGroup_fundamentalGroup_of_isOneDimensional {L : SSet.{u}}
    (hL : IsOneDimensional L) (hSub : Subsingleton (π₀ L)) (v₀ : L _⦋0⦌) :
    IsFreeGroup (FundamentalGroup |L| (realizedVertex v₀)) := by
  let : IsFreeGroupoid L.FundamentalGroupoid :=
    isFreeGroupoid_fundamentalGroupoid_of_isOneDimensional hL
  let : CategoryTheory.IsConnected L.FundamentalGroupoid :=
    isConnected_fundamentalGroupoid_of_subsingleton_piZero hSub v₀
  have : IsFreeGroup (End (SSet.FundamentalGroupoid.mk v₀)) :=
    IsFreeGroupoid.endIsFreeOfConnectedFree (SSet.FundamentalGroupoid.mk v₀)
  exact IsFreeGroup.ofMulEquiv (realizedFundamentalGroupMulEquiv L v₀)

/-! ### Universal property of `|L|` and `I × |L|` for one-dimensional simplicial sets -/

/-- The canonical homeomorphism `|(Δ[1] : SSet.{u})| ≃ₜ I`. -/
private def stdSimplex1HomeoI : |(Δ[1] : SSet.{u})| ≃ₜ I :=
  ⦋1⦌.toTopHomeo.{u}.trans Convexity.StdSimplex.homeomorphI

/-- The canonical point of `|(Δ[0] : SSet.{u})|`. -/
private def stdSimplex0Pt : |(Δ[0] : SSet.{u})| :=
  ⦋0⦌.toTopHomeo.{u}.symm (Convexity.StdSimplex.single 0)

private theorem realizationPoint_eq_yoneda {Y : SSet.{u}} {d : ℕ} (x : Y _⦋d⦌)
    (w : Convexity.StdSimplex ℝ (Fin (d + 1))) :
    realizationPoint x w = toTop.map (SSet.yonedaEquiv.symm x) (⦋d⦌.toTopHomeo.symm w) := by
  let ιd : (Δ[d] : SSet.{u}) _⦋d⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋d⦌)
  have h1 : ⦋d⦌.toTopHomeo (realizationPoint ιd w) = w := by
    rw [realizationPoint_stdSimplex]
    simp [ιd]
  have h2 : realizationPoint ιd w = ⦋d⦌.toTopHomeo.symm w :=
    ⦋d⦌.toTopHomeo.injective (h1.trans (⦋d⦌.toTopHomeo.apply_symm_apply w).symm)
  have h3 := realizationPoint_naturality (SSet.yonedaEquiv.symm x) ιd w
  rw [h2] at h3
  have h4 : (SSet.yonedaEquiv.symm x).app (op ⦋d⦌) ιd = x := by simp [ιd]
  rw [h4] at h3
  exact h3.symm

private theorem realizedEdgePath_apply_yoneda {Y : SSet.{u}} {v w : Y _⦋0⦌} (e : Y.Edge v w) (t : I) :
    realizedEdgePath e t =
      toTop.map (SSet.yonedaEquiv.symm e.edge) (stdSimplex1HomeoI.symm t) := by
  rw [realizedEdgePath_apply]
  have h1 := realizationPoint_homEquiv_apply (X := Y) (T := |Y|) (𝟙 |Y|) e.edge
    (Convexity.StdSimplex.homeomorphI.symm t)
  have h2 : sSetTopAdj.homEquiv Y |Y| (𝟙 |Y|) = sSetTopAdj.unit.app Y := by
    rw [Adjunction.homEquiv_unit]; simp
  rw [h2] at h1
  rw [← h1]
  exact realizationPoint_eq_yoneda e.edge (Convexity.StdSimplex.homeomorphI.symm t)

private theorem realizedVertex_eq_yoneda {Y : SSet.{u}} (v : Y _⦋0⦌) :
    realizedVertex v = toTop.map (SSet.yonedaEquiv.symm v) stdSimplex0Pt := by
  rw [SSet.yonedaEquiv_symm_zero, toTop_const_apply]

/-- Every point of `|(∂Δ[1] : SSet.{u})|` is either the `0`-endpoint (via `boundary.ι 1`) or the
`1`-endpoint (via `boundary.ι 0`). -/
private theorem eq_boundary_endpoint (z : |(∂Δ[1] : SSet.{u})|) :
    z = toTop.map (SSet.boundary.ι (1 : Fin 2)) stdSimplex0Pt ∨
      z = toTop.map (SSet.boundary.ι (0 : Fin 2)) stdSimplex0Pt := by
  have hmem := (RealizedSimplex.mem_boundaryPoints _).1 (RealizedSimplex.boundaryHomeo.{u} 1 z).2
  rcases hmem with ⟨j, hj⟩
  rw [RealizedSimplex.boundaryHomeo_apply] at hj
  fin_cases j
  · right
    apply (RealizedSimplex.boundaryHomeo.{u} 1).injective
    apply Subtype.ext
    apply Convexity.StdSimplex.ext
    ext k
    rw [RealizedSimplex.boundaryHomeo_apply, RealizedSimplex.boundaryHomeo_apply,
      ← toTop.map_comp_apply, SSet.boundary.ι_ι]
    change (⦋1⦌.toTopHomeo (toTop.map (∂Δ[1]).ι z)).weights k =
      (⦋1⦌.toTopHomeo (toTop.map (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)))
        stdSimplex0Pt)).weights k
    rw [stdSimplex0Pt, SimplexCategory.toTopHomeo_naturality_apply, Homeomorph.apply_symm_apply]
    have hsum : (⦋1⦌.toTopHomeo (toTop.map (∂Δ[1]).ι z)).weights 0 +
        (⦋1⦌.toTopHomeo (toTop.map (∂Δ[1]).ι z)).weights 1 = 1 := by
      have ht := (⦋1⦌.toTopHomeo (toTop.map (∂Δ[1]).ι z)).total
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at ht
      exact ht
    have hw0 : (⦋1⦌.toTopHomeo (toTop.map (∂Δ[1]).ι z)).weights 0 = 0 := hj
    have hw1 : (⦋1⦌.toTopHomeo (toTop.map (∂Δ[1]).ι z)).weights 1 = 1 := by linarith
    rw [Convexity.StdSimplex.map_single]
    have hδ0 : (SimplexCategory.δ (0 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌) 0 = 1 := rfl
    rw [hδ0]
    fin_cases k
    · simpa using hw0
    · simpa using hw1
  · left
    apply (RealizedSimplex.boundaryHomeo.{u} 1).injective
    apply Subtype.ext
    apply Convexity.StdSimplex.ext
    ext k
    rw [RealizedSimplex.boundaryHomeo_apply, RealizedSimplex.boundaryHomeo_apply,
      ← toTop.map_comp_apply, SSet.boundary.ι_ι]
    change (⦋1⦌.toTopHomeo (toTop.map (∂Δ[1]).ι z)).weights k =
      (⦋1⦌.toTopHomeo (toTop.map (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)))
        stdSimplex0Pt)).weights k
    rw [stdSimplex0Pt, SimplexCategory.toTopHomeo_naturality_apply, Homeomorph.apply_symm_apply]
    have hsum : (⦋1⦌.toTopHomeo (toTop.map (∂Δ[1]).ι z)).weights 0 +
        (⦋1⦌.toTopHomeo (toTop.map (∂Δ[1]).ι z)).weights 1 = 1 := by
      have ht := (⦋1⦌.toTopHomeo (toTop.map (∂Δ[1]).ι z)).total
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at ht
      exact ht
    have hw1 : (⦋1⦌.toTopHomeo (toTop.map (∂Δ[1]).ι z)).weights 1 = 0 := hj
    have hw0 : (⦋1⦌.toTopHomeo (toTop.map (∂Δ[1]).ι z)).weights 0 = 1 := by linarith
    rw [Convexity.StdSimplex.map_single]
    have hδ1 : (SimplexCategory.δ (1 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌) 0 = 0 := rfl
    rw [hδ1]
    fin_cases k
    · simpa using hw0
    · simpa using hw1

private theorem stdSimplex1HomeoI_boundary_one :
    stdSimplex1HomeoI (toTop.map (∂Δ[1]).ι (toTop.map (SSet.boundary.ι (1 : Fin 2))
      stdSimplex0Pt)) = (0 : I) := by
  rw [← toTop.map_comp_apply, SSet.boundary.ι_ι]
  change Convexity.StdSimplex.homeomorphI (⦋1⦌.toTopHomeo
    (toTop.map (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) stdSimplex0Pt)) = 0
  rw [stdSimplex0Pt, SimplexCategory.toTopHomeo_naturality_apply, Homeomorph.apply_symm_apply,
    Convexity.StdSimplex.map_single]
  exact Convexity.StdSimplex.homeomorphI_single_zero

private theorem stdSimplex1HomeoI_boundary_zero :
    stdSimplex1HomeoI (toTop.map (∂Δ[1]).ι (toTop.map (SSet.boundary.ι (0 : Fin 2))
      stdSimplex0Pt)) = (1 : I) := by
  rw [← toTop.map_comp_apply, SSet.boundary.ι_ι]
  change Convexity.StdSimplex.homeomorphI (⦋1⦌.toTopHomeo
    (toTop.map (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) stdSimplex0Pt)) = 1
  rw [stdSimplex0Pt, SimplexCategory.toTopHomeo_naturality_apply, Homeomorph.apply_symm_apply,
    Convexity.StdSimplex.map_single]
  exact Convexity.StdSimplex.homeomorphI_single_one

private theorem map_sigma_ι_comp_preservesCoproduct_hom {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {ι : Type u} (f : ι → C) [HasCoproduct f]
    [HasCoproduct fun i ↦ F.obj (f i)] [PreservesColimit (Discrete.functor f) F] (i : ι) :
    F.map (Limits.Sigma.ι f i) ≫ (PreservesCoproduct.iso F f).hom =
      Limits.Sigma.ι (fun i ↦ F.obj (f i)) i := by
  have h : Limits.Sigma.ι (fun i ↦ F.obj (f i)) i ≫ (PreservesCoproduct.iso F f).inv =
      F.map (Limits.Sigma.ι f i) := Limits.ι_comp_sigmaComparison F f i
  rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private def cellZeroEquiv (L : SSet.{u}) :
    L _⦋0⦌ ≃ SSet.relativeCellComplexOfMono.Cell (⊥ : L.Subcomplex).ι 0 where
  toFun v := ⟨v, by rw [SSet.nonDegenerate_zero]; trivial, by rintro ⟨⟨_, hx⟩, -⟩; exact hx⟩
  invFun c := c.simplex
  left_inv _ := rfl
  right_inv _ := rfl

/-- For a one-dimensional simplicial set `L`, `L.skeleton 1` is canonically isomorphic to the
coproduct of `Δ[0]` over its vertices `L _⦋0⦌`. -/
private def skeletonOneIsoCoproduct (L : SSet.{u}) :
    (∐ fun _ : L _⦋0⦌ ↦ (Δ[0] : SSet.{u})) ≅ (L.skeleton 1 : SSet.{u}) := by
  let i : ((⊥ : L.Subcomplex) : SSet.{u}) ⟶ L := (⊥ : L.Subcomplex).ι
  have hSk : SSet.skeletonOfMono i 1 = L.skeleton 1 := by
    simp [SSet.skeletonOfMono, i]
  have hpo := SSet.relativeCellComplexOfMono.isPushout i 0
  have hB0 : IsInitial ((∂Δ[0] : SSet.{u})) :=
    (SSet.Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u}))).ofIso
      (SSet.Subcomplex.eqToIso SSet.boundary_zero.{u}.symm)
  have hInit1 : IsInitial (SSet.relativeCellComplexOfMono.sigmaBoundary i 0) :=
    IsInitial.ofUniqueHom (fun Y ↦ Limits.Sigma.desc fun _ ↦ hB0.to Y)
      (fun Y m ↦ Limits.Sigma.hom_ext _ _ fun _ ↦ hB0.hom_ext _ _)
  have hInit2 : IsInitial (SSet.skeletonOfMono i 0 : SSet.{u}) :=
    (SSet.Subcomplex.isInitialBot (X := L)).ofIso
      (SSet.Subcomplex.eqToIso (by simp [SSet.skeletonOfMono, i]))
  have hIsoB : IsIso (SSet.relativeCellComplexOfMono.b i 0) := by
    refine ⟨hpo.desc (hInit2.to _) (𝟙 _) (hInit1.hom_ext _ _),
      hpo.inr_desc _ _ _, hpo.hom_ext ?_ ?_⟩
    · exact hInit2.hom_ext _ _
    · rw [← Category.assoc, hpo.inr_desc, Category.id_comp, Category.comp_id]
  let eSigma : (∐ fun _ : L _⦋0⦌ ↦ (Δ[0] : SSet.{u})) ≅
      SSet.relativeCellComplexOfMono.sigmaStdSimplex i 0 :=
    Limits.Sigma.reindex (cellZeroEquiv L) (fun _ ↦ (Δ[0] : SSet.{u}))
  exact eSigma ≪≫ asIso (SSet.relativeCellComplexOfMono.b i 0) ≪≫
    SSet.Subcomplex.eqToIso hSk

private theorem sigma_ι_skeletonOneIsoCoproduct_hom_ι (L : SSet.{u}) (v : L _⦋0⦌) :
    Limits.Sigma.ι (fun _ : L _⦋0⦌ ↦ (Δ[0] : SSet.{u})) v ≫
      (skeletonOneIsoCoproduct L).hom ≫ (L.skeleton 1).ι = SSet.yonedaEquiv.symm v := by
  dsimp only [skeletonOneIsoCoproduct]
  simp only [Iso.trans_hom, asIso_hom, Category.assoc]
  have hSk : SSet.skeletonOfMono (⊥ : L.Subcomplex).ι 1 = L.skeleton 1 := by
    simp [SSet.skeletonOfMono]
  have hι : (SSet.Subcomplex.eqToIso hSk).hom ≫ (L.skeleton 1).ι =
      (SSet.skeletonOfMono (⊥ : L.Subcomplex).ι 1).ι := by simp
  have hre : Limits.Sigma.ι (fun _ : L _⦋0⦌ ↦ (Δ[0] : SSet.{u})) v ≫
      (Limits.Sigma.reindex (cellZeroEquiv L) (fun _ ↦ (Δ[0] : SSet.{u}))).hom =
      (cellZeroEquiv L v).ιSigmaStdSimplex :=
    Limits.Sigma.ι_reindex_hom (cellZeroEquiv L) (fun _ ↦ (Δ[0] : SSet.{u})) v
  rw [← Category.assoc (Limits.Sigma.ι _ v), hre, hι]
  exact SSet.relativeCellComplexOfMono.Cell.ι_b_ι _

/-- Cell equivalence between nondegenerate `1`-simplices of `L` and `Cell (⊥.ι) 1`. -/
private def cellOneEquiv (L : SSet.{u}) :
    L.nonDegenerate 1 ≃ SSet.relativeCellComplexOfMono.Cell (⊥ : L.Subcomplex).ι 1 where
  toFun e := ⟨e.1, e.2, by rintro ⟨⟨_, hx⟩, -⟩; exact hx⟩
  invFun c := ⟨c.simplex, c.nonDegenerate⟩
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev graphTopLeft (L : SSet.{u}) : TopCat.{u} :=
  ∐ fun _ : L.nonDegenerate 1 ↦ |(∂Δ[1] : SSet.{u})|

private abbrev graphTopRight (L : SSet.{u}) : TopCat.{u} :=
  ∐ fun _ : L _⦋0⦌ ↦ |(Δ[0] : SSet.{u})|

private abbrev graphBotLeft (L : SSet.{u}) : TopCat.{u} :=
  ∐ fun _ : L.nonDegenerate 1 ↦ |(Δ[1] : SSet.{u})|

private def graphTopMap (L : SSet.{u}) : graphTopLeft L ⟶ graphTopRight L :=
  let i := (⊥ : L.Subcomplex).ι
  have hSk1 : SSet.skeletonOfMono i 1 = L.skeleton 1 := by simp [SSet.skeletonOfMono, i]
  (PreservesCoproduct.iso toTop (fun _ : L.nonDegenerate 1 ↦ (∂Δ[1] : SSet.{u}))).inv ≫
    toTop.map (Limits.Sigma.reindex (cellOneEquiv L) (fun _ ↦ (∂Δ[1] : SSet.{u}))).hom ≫
    toTop.map (SSet.relativeCellComplexOfMono.t i 1) ≫
    toTop.map (SSet.Subcomplex.eqToIso hSk1).hom ≫
    toTop.map (skeletonOneIsoCoproduct L).inv ≫
    (PreservesCoproduct.iso toTop (fun _ : L _⦋0⦌ ↦ (Δ[0] : SSet.{u}))).hom

private def graphLeftMap (L : SSet.{u}) : graphTopLeft L ⟶ graphBotLeft L :=
  Limits.Sigma.map fun _ : L.nonDegenerate 1 ↦ toTop.map (SSet.boundary.{u} 1).ι

private def graphRightMap (L : SSet.{u}) : graphTopRight L ⟶ |L| :=
  Limits.Sigma.desc fun v : L _⦋0⦌ ↦ toTop.map (SSet.yonedaEquiv.symm v)

private def graphBotMap (L : SSet.{u}) : graphBotLeft L ⟶ |L| :=
  Limits.Sigma.desc fun e : L.nonDegenerate 1 ↦ toTop.map (SSet.yonedaEquiv.symm e.1)

private theorem graphTopMap_boundary_one (L : SSet.{u}) (e : L.nonDegenerate 1) :
    (Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ |(∂Δ[1] : SSet.{u})|) e ≫ graphTopMap L)
        (toTop.map (SSet.boundary.ι (1 : Fin 2)) stdSimplex0Pt) =
      Limits.Sigma.ι (fun _ : L _⦋0⦌ ↦ |(Δ[0] : SSet.{u})|) (L.δ 1 e.1) stdSimplex0Pt := by
  let i := (⊥ : L.Subcomplex).ι
  have hSk1 : SSet.skeletonOfMono i 1 = L.skeleton 1 := by simp [SSet.skeletonOfMono, i]
  have hcomp : SSet.boundary.ι (1 : Fin 2) ≫ (cellOneEquiv L e).ιSigmaBoundary ≫
      SSet.relativeCellComplexOfMono.t i 1 ≫ (SSet.Subcomplex.eqToIso hSk1).hom =
      Limits.Sigma.ι (fun _ : L _⦋0⦌ ↦ (Δ[0] : SSet.{u})) (L.δ 1 e.1) ≫
        (skeletonOneIsoCoproduct L).hom := by
    rw [← cancel_mono (L.skeleton 1).ι]
    simp only [Category.assoc, sigma_ι_skeletonOneIsoCoproduct_hom_ι]
    have hι : (SSet.Subcomplex.eqToIso hSk1).hom ≫ (L.skeleton 1).ι =
        (SSet.skeletonOfMono i 1).ι := by simp
    rw [hι, (cellOneEquiv L e).ι_t_ι_eq_ι_l_b_ι, ← Category.assoc, SSet.boundary.ι_ι,
      (cellOneEquiv L e).ι_b_ι]
    exact SSet.stdSimplex.δ_comp_yonedaEquiv_symm e.1 (1 : Fin 2)
  have hre : toTop.map (SSet.boundary.ι (1 : Fin 2)) ≫
      Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ |(∂Δ[1] : SSet.{u})|) e ≫ graphTopMap L =
      Limits.Sigma.ι (fun _ : L _⦋0⦌ ↦ |(Δ[0] : SSet.{u})|) (L.δ 1 e.1) := by
    dsimp only [graphTopMap]
    have hσ1 : Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ |(∂Δ[1] : SSet.{u})|) e ≫
        (PreservesCoproduct.iso toTop (fun _ : L.nonDegenerate 1 ↦ (∂Δ[1] : SSet.{u}))).inv =
        toTop.map (Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ (∂Δ[1] : SSet.{u})) e) :=
      Limits.ι_comp_sigmaComparison toTop (fun _ : L.nonDegenerate 1 ↦ (∂Δ[1] : SSet.{u})) e
    have hιr : Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ (∂Δ[1] : SSet.{u})) e ≫
        (Limits.Sigma.reindex (cellOneEquiv L) (fun _ ↦ (∂Δ[1] : SSet.{u}))).hom =
        (cellOneEquiv L e).ιSigmaBoundary :=
      Limits.Sigma.ι_reindex_hom (cellOneEquiv L) (fun _ ↦ (∂Δ[1] : SSet.{u})) e
    have hcomp' : SSet.boundary.ι (1 : Fin 2) ≫ (cellOneEquiv L e).ιSigmaBoundary ≫
        SSet.relativeCellComplexOfMono.t i 1 ≫ (SSet.Subcomplex.eqToIso hSk1).hom ≫
        (skeletonOneIsoCoproduct L).inv =
        Limits.Sigma.ι (fun _ : L _⦋0⦌ ↦ (Δ[0] : SSet.{u})) (L.δ 1 e.1) := by
      have := congrArg (· ≫ (skeletonOneIsoCoproduct L).inv) hcomp
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using this
    calc
      toTop.map (SSet.boundary.ι (1 : Fin 2)) ≫
          Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ |(∂Δ[1] : SSet.{u})|) e ≫
          (PreservesCoproduct.iso toTop (fun _ : L.nonDegenerate 1 ↦ (∂Δ[1] : SSet.{u}))).inv ≫
          toTop.map (Limits.Sigma.reindex (cellOneEquiv L) (fun _ ↦ (∂Δ[1] : SSet.{u}))).hom ≫
          toTop.map (SSet.relativeCellComplexOfMono.t i 1) ≫
          toTop.map (SSet.Subcomplex.eqToIso hSk1).hom ≫
          toTop.map (skeletonOneIsoCoproduct L).inv ≫
          (PreservesCoproduct.iso toTop (fun _ : L _⦋0⦌ ↦ (Δ[0] : SSet.{u}))).hom
          = toTop.map (SSet.boundary.ι (1 : Fin 2) ≫ (cellOneEquiv L e).ιSigmaBoundary ≫
              SSet.relativeCellComplexOfMono.t i 1 ≫ (SSet.Subcomplex.eqToIso hSk1).hom ≫
              (skeletonOneIsoCoproduct L).inv) ≫
              (PreservesCoproduct.iso toTop (fun _ : L _⦋0⦌ ↦ (Δ[0] : SSet.{u}))).hom := by
            simp only [← Category.assoc]
            rw [Category.assoc (toTop.map (SSet.boundary.ι (1 : Fin 2))), hσ1]
            simp only [← toTop.map_comp, Category.assoc]
            rw [← Category.assoc (Limits.Sigma.ι _ e), hιr]
      _ = toTop.map (Limits.Sigma.ι (fun _ : L _⦋0⦌ ↦ (Δ[0] : SSet.{u})) (L.δ 1 e.1)) ≫
            (PreservesCoproduct.iso toTop (fun _ : L _⦋0⦌ ↦ (Δ[0] : SSet.{u}))).hom := by
            rw [hcomp']
      _ = Limits.Sigma.ι (fun _ : L _⦋0⦌ ↦ |(Δ[0] : SSet.{u})|) (L.δ 1 e.1) :=
            map_sigma_ι_comp_preservesCoproduct_hom toTop _ _
  exact ConcreteCategory.congr_hom hre stdSimplex0Pt

private theorem graphTopMap_boundary_zero (L : SSet.{u}) (e : L.nonDegenerate 1) :
    (Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ |(∂Δ[1] : SSet.{u})|) e ≫ graphTopMap L)
        (toTop.map (SSet.boundary.ι (0 : Fin 2)) stdSimplex0Pt) =
      Limits.Sigma.ι (fun _ : L _⦋0⦌ ↦ |(Δ[0] : SSet.{u})|) (L.δ 0 e.1) stdSimplex0Pt := by
  let i := (⊥ : L.Subcomplex).ι
  have hSk1 : SSet.skeletonOfMono i 1 = L.skeleton 1 := by simp [SSet.skeletonOfMono, i]
  have hcomp : SSet.boundary.ι (0 : Fin 2) ≫ (cellOneEquiv L e).ιSigmaBoundary ≫
      SSet.relativeCellComplexOfMono.t i 1 ≫ (SSet.Subcomplex.eqToIso hSk1).hom =
      Limits.Sigma.ι (fun _ : L _⦋0⦌ ↦ (Δ[0] : SSet.{u})) (L.δ 0 e.1) ≫
        (skeletonOneIsoCoproduct L).hom := by
    rw [← cancel_mono (L.skeleton 1).ι]
    simp only [Category.assoc, sigma_ι_skeletonOneIsoCoproduct_hom_ι]
    have hι : (SSet.Subcomplex.eqToIso hSk1).hom ≫ (L.skeleton 1).ι =
        (SSet.skeletonOfMono i 1).ι := by simp
    rw [hι, (cellOneEquiv L e).ι_t_ι_eq_ι_l_b_ι, ← Category.assoc, SSet.boundary.ι_ι,
      (cellOneEquiv L e).ι_b_ι]
    exact SSet.stdSimplex.δ_comp_yonedaEquiv_symm e.1 (0 : Fin 2)
  have hre : toTop.map (SSet.boundary.ι (0 : Fin 2)) ≫
      Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ |(∂Δ[1] : SSet.{u})|) e ≫ graphTopMap L =
      Limits.Sigma.ι (fun _ : L _⦋0⦌ ↦ |(Δ[0] : SSet.{u})|) (L.δ 0 e.1) := by
    dsimp only [graphTopMap]
    have hσ1 : Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ |(∂Δ[1] : SSet.{u})|) e ≫
        (PreservesCoproduct.iso toTop (fun _ : L.nonDegenerate 1 ↦ (∂Δ[1] : SSet.{u}))).inv =
        toTop.map (Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ (∂Δ[1] : SSet.{u})) e) :=
      Limits.ι_comp_sigmaComparison toTop (fun _ : L.nonDegenerate 1 ↦ (∂Δ[1] : SSet.{u})) e
    have hιr : Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ (∂Δ[1] : SSet.{u})) e ≫
        (Limits.Sigma.reindex (cellOneEquiv L) (fun _ ↦ (∂Δ[1] : SSet.{u}))).hom =
        (cellOneEquiv L e).ιSigmaBoundary :=
      Limits.Sigma.ι_reindex_hom (cellOneEquiv L) (fun _ ↦ (∂Δ[1] : SSet.{u})) e
    have hcomp' : SSet.boundary.ι (0 : Fin 2) ≫ (cellOneEquiv L e).ιSigmaBoundary ≫
        SSet.relativeCellComplexOfMono.t i 1 ≫ (SSet.Subcomplex.eqToIso hSk1).hom ≫
        (skeletonOneIsoCoproduct L).inv =
        Limits.Sigma.ι (fun _ : L _⦋0⦌ ↦ (Δ[0] : SSet.{u})) (L.δ 0 e.1) := by
      have := congrArg (· ≫ (skeletonOneIsoCoproduct L).inv) hcomp
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using this
    calc
      toTop.map (SSet.boundary.ι (0 : Fin 2)) ≫
          Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ |(∂Δ[1] : SSet.{u})|) e ≫
          (PreservesCoproduct.iso toTop (fun _ : L.nonDegenerate 1 ↦ (∂Δ[1] : SSet.{u}))).inv ≫
          toTop.map (Limits.Sigma.reindex (cellOneEquiv L) (fun _ ↦ (∂Δ[1] : SSet.{u}))).hom ≫
          toTop.map (SSet.relativeCellComplexOfMono.t i 1) ≫
          toTop.map (SSet.Subcomplex.eqToIso hSk1).hom ≫
          toTop.map (skeletonOneIsoCoproduct L).inv ≫
          (PreservesCoproduct.iso toTop (fun _ : L _⦋0⦌ ↦ (Δ[0] : SSet.{u}))).hom
          = toTop.map (SSet.boundary.ι (0 : Fin 2) ≫ (cellOneEquiv L e).ιSigmaBoundary ≫
              SSet.relativeCellComplexOfMono.t i 1 ≫ (SSet.Subcomplex.eqToIso hSk1).hom ≫
              (skeletonOneIsoCoproduct L).inv) ≫
              (PreservesCoproduct.iso toTop (fun _ : L _⦋0⦌ ↦ (Δ[0] : SSet.{u}))).hom := by
            simp only [← Category.assoc]
            rw [Category.assoc (toTop.map (SSet.boundary.ι (0 : Fin 2))), hσ1]
            simp only [← toTop.map_comp, Category.assoc]
            rw [← Category.assoc (Limits.Sigma.ι _ e), hιr]
      _ = toTop.map (Limits.Sigma.ι (fun _ : L _⦋0⦌ ↦ (Δ[0] : SSet.{u})) (L.δ 0 e.1)) ≫
            (PreservesCoproduct.iso toTop (fun _ : L _⦋0⦌ ↦ (Δ[0] : SSet.{u}))).hom := by
            rw [hcomp']
      _ = Limits.Sigma.ι (fun _ : L _⦋0⦌ ↦ |(Δ[0] : SSet.{u})|) (L.δ 0 e.1) :=
            map_sigma_ι_comp_preservesCoproduct_hom toTop _ _
  exact ConcreteCategory.congr_hom hre stdSimplex0Pt

/-- Pushout presentation of `|L|` in `TopCat.{u}` for any one-dimensional simplicial set `L`. -/
private theorem graphIsPushout {L : SSet.{u}} (hL : IsOneDimensional L) :
    IsPushout (graphTopMap L) (graphLeftMap L) (graphRightMap L) (graphBotMap L) := by
  let i := (⊥ : L.Subcomplex).ι
  have hSk1 : SSet.skeletonOfMono i 1 = L.skeleton 1 := by simp [SSet.skeletonOfMono, i]
  have hSk2 : SSet.skeletonOfMono i 2 = ⊤ := by
    rw [show SSet.skeletonOfMono i 2 = L.skeleton 2 by simp [SSet.skeletonOfMono, i]]
    exact hL
  let e1 : toTop.obj (SSet.relativeCellComplexOfMono.sigmaBoundary i 1) ≅ graphTopLeft L :=
    toTop.mapIso (Limits.Sigma.reindex (cellOneEquiv L) (fun _ ↦ (∂Δ[1] : SSet.{u}))).symm ≪≫
      PreservesCoproduct.iso toTop (fun _ : L.nonDegenerate 1 ↦ (∂Δ[1] : SSet.{u}))
  let e2 : toTop.obj (SSet.skeletonOfMono i 1 : SSet.{u}) ≅ graphTopRight L :=
    toTop.mapIso (SSet.Subcomplex.eqToIso hSk1) ≪≫
      toTop.mapIso (skeletonOneIsoCoproduct L).symm ≪≫
      PreservesCoproduct.iso toTop (fun _ : L _⦋0⦌ ↦ (Δ[0] : SSet.{u}))
  let e3 : toTop.obj (SSet.relativeCellComplexOfMono.sigmaStdSimplex i 1) ≅ graphBotLeft L :=
    toTop.mapIso (Limits.Sigma.reindex (cellOneEquiv L) (fun _ ↦ (Δ[1] : SSet.{u}))).symm ≪≫
      PreservesCoproduct.iso toTop (fun _ : L.nonDegenerate 1 ↦ (Δ[1] : SSet.{u}))
  let e4 : toTop.obj (SSet.skeletonOfMono i 2 : SSet.{u}) ≅ |L| :=
    toTop.mapIso (SSet.Subcomplex.eqToIso hSk2 ≪≫ SSet.Subcomplex.topIso L)
  have hpo := (SSet.relativeCellComplexOfMono.isPushout i 1).map toTop
  refine IsPushout.of_iso hpo e1 e2 e3 e4 ?_ ?_ ?_ ?_
  · dsimp only [e1, e2, graphTopMap]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    rw [Iso.hom_inv_id_assoc]
    have hre : toTop.map (Limits.Sigma.reindex (cellOneEquiv L) (fun _ ↦ (∂Δ[1] : SSet.{u}))).inv ≫
        toTop.map (Limits.Sigma.reindex (cellOneEquiv L) (fun _ ↦ (∂Δ[1] : SSet.{u}))).hom = 𝟙 _ := by
      rw [← toTop.map_comp, Iso.inv_hom_id, toTop.map_id]
    rw [← Category.assoc (toTop.map (Limits.Sigma.reindex _ _).inv), hre, Category.id_comp]
  · refine (isColimitOfPreserves toTop (coproductIsCoproduct _)).hom_ext fun ⟨c⟩ ↦ ?_
    obtain ⟨e, rfl⟩ := (cellOneEquiv L).surjective c
    change toTop.map (cellOneEquiv L e).ιSigmaBoundary ≫
        toTop.map (SSet.relativeCellComplexOfMono.l i 1) ≫ e3.hom =
      toTop.map (cellOneEquiv L e).ιSigmaBoundary ≫ e1.hom ≫ graphLeftMap L
    dsimp only [e1, e3, graphLeftMap]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    have hl : (cellOneEquiv L e).ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.l i 1 =
        (SSet.boundary.{u} 1).ι ≫ (cellOneEquiv L e).ιSigmaStdSimplex := (cellOneEquiv L e).ι_l
    have hre1 : (cellOneEquiv L e).ιSigmaBoundary ≫
        (Limits.Sigma.reindex (cellOneEquiv L) (fun _ ↦ (∂Δ[1] : SSet.{u}))).inv =
        Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ (∂Δ[1] : SSet.{u})) e :=
      Limits.Sigma.ι_reindex_inv _ _ _
    have hre3 : (cellOneEquiv L e).ιSigmaStdSimplex ≫
        (Limits.Sigma.reindex (cellOneEquiv L) (fun _ ↦ (Δ[1] : SSet.{u}))).inv =
        Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ (Δ[1] : SSet.{u})) e :=
      Limits.Sigma.ι_reindex_inv _ _ _
    have hL : toTop.map (cellOneEquiv L e).ιSigmaBoundary ≫
        toTop.map (SSet.relativeCellComplexOfMono.l i 1) ≫
        toTop.map (Limits.Sigma.reindex (cellOneEquiv L) (fun _ ↦ (Δ[1] : SSet.{u}))).inv ≫
        (PreservesCoproduct.iso toTop (fun _ : L.nonDegenerate 1 ↦ (Δ[1] : SSet.{u}))).hom =
        toTop.map (SSet.boundary.{u} 1).ι ≫
          Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ |(Δ[1] : SSet.{u})|) e := by
      rw [← toTop.map_comp_assoc, ← toTop.map_comp_assoc, hl, Category.assoc, hre3,
        toTop.map_comp, Category.assoc, map_sigma_ι_comp_preservesCoproduct_hom]
    have hR : toTop.map (cellOneEquiv L e).ιSigmaBoundary ≫
        toTop.map (Limits.Sigma.reindex (cellOneEquiv L) (fun _ ↦ (∂Δ[1] : SSet.{u}))).inv ≫
        (PreservesCoproduct.iso toTop (fun _ : L.nonDegenerate 1 ↦ (∂Δ[1] : SSet.{u}))).hom ≫
        Limits.Sigma.map (fun _ : L.nonDegenerate 1 ↦ toTop.map (SSet.boundary.{u} 1).ι) =
        toTop.map (SSet.boundary.{u} 1).ι ≫
          Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ |(Δ[1] : SSet.{u})|) e := by
      rw [← toTop.map_comp_assoc, hre1, ← Category.assoc (toTop.map (Limits.Sigma.ι _ e)),
        map_sigma_ι_comp_preservesCoproduct_hom, Limits.Sigma.ι_map]
    exact hL.trans hR.symm
  · refine (Iso.cancel_iso_hom_left e2.symm _ _).1 ?_
    rw [Iso.symm_hom, Iso.inv_hom_id_assoc]
    refine Limits.Sigma.hom_ext _ _ fun v ↦ ?_
    dsimp only [e2, e4, graphRightMap]
    simp only [Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_inv,
      Category.assoc]
    have hσ : Limits.Sigma.ι (fun _ : L _⦋0⦌ ↦ |(Δ[0] : SSet.{u})|) v ≫
        (PreservesCoproduct.iso toTop (fun _ : L _⦋0⦌ ↦ (Δ[0] : SSet.{u}))).inv =
        toTop.map (Limits.Sigma.ι (fun _ : L _⦋0⦌ ↦ (Δ[0] : SSet.{u})) v) :=
      Limits.ι_comp_sigmaComparison toTop (fun _ : L _⦋0⦌ ↦ (Δ[0] : SSet.{u})) v
    rw [← Category.assoc (Limits.Sigma.ι _ v), hσ, Limits.Sigma.ι_comp_desc]
    simp only [← toTop.map_comp]
    congr 1
    have hr : SSet.relativeCellComplexOfMono.r i 1 ≫
        (SSet.Subcomplex.eqToIso hSk2).hom ≫ (SSet.Subcomplex.topIso L).hom =
        (SSet.skeletonOfMono i 1).ι := by simp
    have hι : (SSet.Subcomplex.eqToIso hSk1).inv ≫ (SSet.skeletonOfMono i 1).ι =
        (L.skeleton 1).ι := by simp
    rw [hr, hι, sigma_ι_skeletonOneIsoCoproduct_hom_ι]
  · refine (isColimitOfPreserves toTop (coproductIsCoproduct _)).hom_ext fun ⟨c⟩ ↦ ?_
    obtain ⟨e, rfl⟩ := (cellOneEquiv L).surjective c
    change toTop.map (cellOneEquiv L e).ιSigmaStdSimplex ≫
        toTop.map (SSet.relativeCellComplexOfMono.b i 1) ≫ e4.hom =
      toTop.map (cellOneEquiv L e).ιSigmaStdSimplex ≫ e3.hom ≫ graphBotMap L
    dsimp only [e3, e4, graphBotMap]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    have hre3 : (cellOneEquiv L e).ιSigmaStdSimplex ≫
        (Limits.Sigma.reindex (cellOneEquiv L) (fun _ ↦ (Δ[1] : SSet.{u}))).inv =
        Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ (Δ[1] : SSet.{u})) e :=
      Limits.Sigma.ι_reindex_inv _ _ _
    have hL : toTop.map (cellOneEquiv L e).ιSigmaStdSimplex ≫
        toTop.map (SSet.relativeCellComplexOfMono.b i 1) ≫
        toTop.map ((SSet.Subcomplex.eqToIso hSk2).hom ≫ (SSet.Subcomplex.topIso L).hom) =
        toTop.map (SSet.yonedaEquiv.symm e.1) := by
      rw [← toTop.map_comp, ← toTop.map_comp]
      congr 1
      have hb : SSet.relativeCellComplexOfMono.b i 1 ≫
          (SSet.Subcomplex.eqToIso hSk2).hom ≫ (SSet.Subcomplex.topIso L).hom =
          SSet.relativeCellComplexOfMono.b i 1 ≫ (SSet.skeletonOfMono i 2).ι := by simp
      rw [hb]
      exact (cellOneEquiv L e).ι_b_ι
    have hR : toTop.map (cellOneEquiv L e).ιSigmaStdSimplex ≫
        toTop.map (Limits.Sigma.reindex (cellOneEquiv L) (fun _ ↦ (Δ[1] : SSet.{u}))).inv ≫
        (PreservesCoproduct.iso toTop (fun _ : L.nonDegenerate 1 ↦ (Δ[1] : SSet.{u}))).hom ≫
        Limits.Sigma.desc (fun e : L.nonDegenerate 1 ↦ toTop.map (SSet.yonedaEquiv.symm e.1)) =
        toTop.map (SSet.yonedaEquiv.symm e.1) := by
      rw [← toTop.map_comp_assoc, hre3, ← Category.assoc (toTop.map (Limits.Sigma.ι _ e)),
        map_sigma_ι_comp_preservesCoproduct_hom, Limits.Sigma.ι_comp_desc]
    exact hL.trans hR.symm

/-- Construct a continuous map `|L| ⟶ Z` out of the realization of any one-dimensional simplicial
set `L` from vertex images and edge paths. -/
def graphMapOfEdgePaths {L : SSet.{u}} (hL : IsOneDimensional L) {Z : TopCat.{u}}
    (f₀ : L _⦋0⦌ → Z)
    (f₁ : ∀ e : L.nonDegenerate 1, Path (f₀ (L.δ 1 e.1)) (f₀ (L.δ 0 e.1))) :
    |L| ⟶ Z :=
  (graphIsPushout hL).desc
    (Limits.Sigma.desc fun v ↦ TopCat.ofHom (ContinuousMap.const _ (f₀ v)))
    (Limits.Sigma.desc fun e ↦
      TopCat.ofHom ((f₁ e).toContinuousMap.comp ⟨stdSimplex1HomeoI, stdSimplex1HomeoI.continuous⟩))
    (Limits.Sigma.hom_ext _ _ fun e ↦ by
      ext z
      rcases eq_boundary_endpoint z with rfl | rfl
      · change (Limits.Sigma.desc fun v ↦ TopCat.ofHom (ContinuousMap.const _ (f₀ v)))
          ((Limits.Sigma.ι _ e ≫ graphTopMap L)
            (toTop.map (SSet.boundary.ι (1 : Fin 2)) stdSimplex0Pt)) = _
        rw [graphTopMap_boundary_one]
        have hLside := ConcreteCategory.congr_hom
          (Limits.Sigma.ι_comp_desc
            (fun v : L _⦋0⦌ ↦ (TopCat.ofHom (ContinuousMap.const _ (f₀ v)) :
              |(Δ[0] : SSet.{u})| ⟶ Z)) (L.δ 1 e.1)) stdSimplex0Pt
        have hRside : (Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ |(∂Δ[1] : SSet.{u})|) e ≫
            graphLeftMap L ≫ Limits.Sigma.desc fun e : L.nonDegenerate 1 ↦
              TopCat.ofHom ((f₁ e).toContinuousMap.comp
                ⟨stdSimplex1HomeoI, stdSimplex1HomeoI.continuous⟩))
            (toTop.map (SSet.boundary.ι (1 : Fin 2)) stdSimplex0Pt) = f₀ (L.δ 1 e.1) := by
          rw [graphLeftMap, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc]
          change (f₁ e) (stdSimplex1HomeoI (toTop.map (∂Δ[1]).ι
            (toTop.map (SSet.boundary.ι (1 : Fin 2)) stdSimplex0Pt))) = _
          rw [stdSimplex1HomeoI_boundary_one, Path.source]
        exact hLside.trans hRside.symm
      · change (Limits.Sigma.desc fun v ↦ TopCat.ofHom (ContinuousMap.const _ (f₀ v)))
          ((Limits.Sigma.ι _ e ≫ graphTopMap L)
            (toTop.map (SSet.boundary.ι (0 : Fin 2)) stdSimplex0Pt)) = _
        rw [graphTopMap_boundary_zero]
        have hLside := ConcreteCategory.congr_hom
          (Limits.Sigma.ι_comp_desc
            (fun v : L _⦋0⦌ ↦ (TopCat.ofHom (ContinuousMap.const _ (f₀ v)) :
              |(Δ[0] : SSet.{u})| ⟶ Z)) (L.δ 0 e.1)) stdSimplex0Pt
        have hRside : (Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ |(∂Δ[1] : SSet.{u})|) e ≫
            graphLeftMap L ≫ Limits.Sigma.desc fun e : L.nonDegenerate 1 ↦
              TopCat.ofHom ((f₁ e).toContinuousMap.comp
                ⟨stdSimplex1HomeoI, stdSimplex1HomeoI.continuous⟩))
            (toTop.map (SSet.boundary.ι (0 : Fin 2)) stdSimplex0Pt) = f₀ (L.δ 0 e.1) := by
          rw [graphLeftMap, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc]
          change (f₁ e) (stdSimplex1HomeoI (toTop.map (∂Δ[1]).ι
            (toTop.map (SSet.boundary.ι (0 : Fin 2)) stdSimplex0Pt))) = _
          rw [stdSimplex1HomeoI_boundary_zero, Path.target]
        exact hLside.trans hRside.symm)

theorem graphMapOfEdgePaths_vertex {L : SSet.{u}} (hL : IsOneDimensional L) {Z : TopCat.{u}}
    (f₀ : L _⦋0⦌ → Z)
    (f₁ : ∀ e : L.nonDegenerate 1, Path (f₀ (L.δ 1 e.1)) (f₀ (L.δ 0 e.1)))
    (v : L _⦋0⦌) :
    graphMapOfEdgePaths hL f₀ f₁ (realizedVertex v) = f₀ v := by
  rw [realizedVertex_eq_yoneda]
  have h1 : toTop.map (SSet.yonedaEquiv.symm v) ≫ graphMapOfEdgePaths hL f₀ f₁ =
      TopCat.ofHom (ContinuousMap.const _ (f₀ v)) := by
    have hι : Limits.Sigma.ι (fun _ : L _⦋0⦌ ↦ |(Δ[0] : SSet.{u})|) v ≫ graphRightMap L =
        toTop.map (SSet.yonedaEquiv.symm v) := Limits.Sigma.ι_comp_desc _ v
    rw [← hι, Category.assoc, graphMapOfEdgePaths, (graphIsPushout hL).inl_desc,
      Limits.Sigma.ι_comp_desc]
  exact ConcreteCategory.congr_hom h1 stdSimplex0Pt

theorem graphMapOfEdgePaths_edge {L : SSet.{u}} (hL : IsOneDimensional L) {Z : TopCat.{u}}
    (f₀ : L _⦋0⦌ → Z)
    (f₁ : ∀ e : L.nonDegenerate 1, Path (f₀ (L.δ 1 e.1)) (f₀ (L.δ 0 e.1)))
    (e : L.nonDegenerate 1) (t : I) :
    graphMapOfEdgePaths hL f₀ f₁ (realizedEdgePath (SSet.Edge.mk' e.1) t) = f₁ e t := by
  rw [realizedEdgePath_apply_yoneda]
  have h1 : toTop.map (SSet.yonedaEquiv.symm e.1) ≫ graphMapOfEdgePaths hL f₀ f₁ =
      TopCat.ofHom ((f₁ e).toContinuousMap.comp
        ⟨stdSimplex1HomeoI, stdSimplex1HomeoI.continuous⟩) := by
    have hι : Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ |(Δ[1] : SSet.{u})|) e ≫ graphBotMap L =
        toTop.map (SSet.yonedaEquiv.symm e.1) := Limits.Sigma.ι_comp_desc _ e
    rw [← hι, Category.assoc, graphMapOfEdgePaths, (graphIsPushout hL).inr_desc,
      Limits.Sigma.ι_comp_desc]
  have h2 := ConcreteCategory.congr_hom h1 (stdSimplex1HomeoI.symm t)
  refine h2.trans ?_
  change (f₁ e) (stdSimplex1HomeoI (stdSimplex1HomeoI.symm t)) = f₁ e t
  rw [Homeomorph.apply_symm_apply]

/-! ### Graph-map homotopy lemma via `tensorLeft (ULift I)` and `square_of_path_classes` -/

private theorem topTensorLeft_isLeftAdjoint' (K : TopCat.{u}) [LocallyCompactSpace K] :
    ((curriedTensor TopCat.{u}).obj K).IsLeftAdjoint := by
  let e (A B : TopCat.{u}) :
      (((curriedTensor TopCat.{u}).obj K).obj A ⟶ B) ≃ (A ⟶ TopCat.of C(K, B)) :=
    { toFun f := TopCat.ofHom (ContinuousMap.curry (f.hom.comp ⟨Prod.swap, continuous_swap⟩))
      invFun f := TopCat.ofHom ((ContinuousMap.uncurry f.hom).comp ⟨Prod.swap, continuous_swap⟩)
      left_inv _ := rfl
      right_inv _ := rfl }
  exact ⟨_, ⟨Adjunction.adjunctionOfEquivRight (F := (curriedTensor TopCat.{u}).obj K)
    (G_obj := fun B ↦ TopCat.of C(K, B)) e (fun _ _ _ _ _ ↦ rfl)⟩⟩

/-- Assemble vertex tracks and continuous edge squares into a continuous homotopy between two
maps out of the realization of any one-dimensional simplicial set `L`. -/
def graphHomotopyOfSquares {L : SSet.{u}} (hL : IsOneDimensional L) {Z : TopCat.{u}}
    (f g : |L| ⟶ Z)
    (k : ∀ v : L _⦋0⦌, Path (f (realizedVertex v)) (g (realizedVertex v)))
    (sq : ∀ e : L.nonDegenerate 1,
      { F : C(I × I, Z) //
        (∀ t, F (t, 0) = f (realizedEdgePath (SSet.Edge.mk' e.1) t)) ∧
        (∀ t, F (t, 1) = g (realizedEdgePath (SSet.Edge.mk' e.1) t)) ∧
        (∀ s, F (0, s) = k (L.δ 1 e.1) s) ∧
        (∀ s, F (1, s) = k (L.δ 0 e.1) s) }) :
    f.hom.Homotopy g.hom := by
  let K : TopCat.{u} := TopCat.of (ULift.{u} I)
  have : LocallyCompactSpace K := inferInstanceAs (LocallyCompactSpace (ULift.{u} I))
  let TK : TopCat.{u} ⥤ TopCat.{u} := (curriedTensor TopCat.{u}).obj K
  have : TK.IsLeftAdjoint := topTensorLeft_isLeftAdjoint' K
  have hpo := (graphIsPushout hL).map TK
  let vertMap : ∀ v : L _⦋0⦌, TK.obj |(Δ[0] : SSet.{u})| ⟶ Z := fun v ↦
    TopCat.ofHom ⟨fun p : K × |(Δ[0] : SSet.{u})| ↦ k v p.1.down,
      (k v).continuous.comp (continuous_uliftDown.comp continuous_fst)⟩
  let edgeMap : ∀ e : L.nonDegenerate 1, TK.obj |(Δ[1] : SSet.{u})| ⟶ Z := fun e ↦
    TopCat.ofHom ⟨fun p : K × |(Δ[1] : SSet.{u})| ↦ (sq e).1 (stdSimplex1HomeoI p.2, p.1.down),
      (sq e).1.continuous.comp
        ((stdSimplex1HomeoI.continuous.comp continuous_snd).prodMk
          (continuous_uliftDown.comp continuous_fst))⟩
  let hVert : TK.obj (graphTopRight L) ⟶ Z :=
    (PreservesCoproduct.iso TK (fun _ : L _⦋0⦌ ↦ |(Δ[0] : SSet.{u})|)).hom ≫
      Limits.Sigma.desc vertMap
  let hEdge : TK.obj (graphBotLeft L) ⟶ Z :=
    (PreservesCoproduct.iso TK (fun _ : L.nonDegenerate 1 ↦ |(Δ[1] : SSet.{u})|)).hom ≫
      Limits.Sigma.desc edgeMap
  have hVertIota : ∀ v : L _⦋0⦌,
      TK.map (Limits.Sigma.ι (fun _ : L _⦋0⦌ ↦ |(Δ[0] : SSet.{u})|) v) ≫ hVert = vertMap v := by
    intro v
    dsimp only [hVert]
    rw [← Category.assoc, map_sigma_ι_comp_preservesCoproduct_hom, Limits.Sigma.ι_comp_desc]
  have hEdgeIota : ∀ e : L.nonDegenerate 1,
      TK.map (Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ |(Δ[1] : SSet.{u})|) e) ≫ hEdge =
        edgeMap e := by
    intro e
    dsimp only [hEdge]
    rw [← Category.assoc, map_sigma_ι_comp_preservesCoproduct_hom, Limits.Sigma.ι_comp_desc]
  have hComm : TK.map (graphTopMap L) ≫ hVert = TK.map (graphLeftMap L) ≫ hEdge := by
    have hColim : IsColimit
        (TK.mapCocone (Cofan.mk (graphTopLeft L)
          (fun e : L.nonDegenerate 1 ↦
            Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ |(∂Δ[1] : SSet.{u})|) e))) :=
      isColimitOfPreserves TK (coproductIsCoproduct _)
    refine hColim.hom_ext fun ⟨e⟩ ↦ ?_
    ext ⟨⟨s⟩, z⟩
    rcases eq_boundary_endpoint z with rfl | rfl
    · have hLside : (TK.map (Limits.Sigma.ι _ e) ≫ TK.map (graphTopMap L) ≫ hVert)
          (ULift.up s, toTop.map (SSet.boundary.ι (1 : Fin 2)) stdSimplex0Pt) =
          k (L.δ 1 e.1) s := by
        change hVert (ULift.up s, (Limits.Sigma.ι _ e ≫ graphTopMap L)
          (toTop.map (SSet.boundary.ι (1 : Fin 2)) stdSimplex0Pt)) = _
        rw [graphTopMap_boundary_one]
        exact ConcreteCategory.congr_hom (hVertIota (L.δ 1 e.1)) (ULift.up s, stdSimplex0Pt)
      have hRside : (TK.map (Limits.Sigma.ι _ e) ≫ TK.map (graphLeftMap L) ≫ hEdge)
          (ULift.up s, toTop.map (SSet.boundary.ι (1 : Fin 2)) stdSimplex0Pt) =
          k (L.δ 1 e.1) s := by
        have hcomp : TK.map (Limits.Sigma.ι _ e) ≫ TK.map (graphLeftMap L) ≫ hEdge =
            TK.map (toTop.map (SSet.boundary.{u} 1).ι) ≫ edgeMap e := by
          rw [← Category.assoc, ← TK.map_comp, graphLeftMap, Limits.Sigma.ι_map, TK.map_comp,
            Category.assoc, hEdgeIota]
        rw [hcomp]
        change (sq e).1 (stdSimplex1HomeoI (toTop.map (∂Δ[1]).ι
          (toTop.map (SSet.boundary.ι (1 : Fin 2)) stdSimplex0Pt)), s) = _
        rw [stdSimplex1HomeoI_boundary_one]
        exact (sq e).2.2.2.1 s
      exact hLside.trans hRside.symm
    · have hLside : (TK.map (Limits.Sigma.ι _ e) ≫ TK.map (graphTopMap L) ≫ hVert)
          (ULift.up s, toTop.map (SSet.boundary.ι (0 : Fin 2)) stdSimplex0Pt) =
          k (L.δ 0 e.1) s := by
        change hVert (ULift.up s, (Limits.Sigma.ι _ e ≫ graphTopMap L)
          (toTop.map (SSet.boundary.ι (0 : Fin 2)) stdSimplex0Pt)) = _
        rw [graphTopMap_boundary_zero]
        exact ConcreteCategory.congr_hom (hVertIota (L.δ 0 e.1)) (ULift.up s, stdSimplex0Pt)
      have hRside : (TK.map (Limits.Sigma.ι _ e) ≫ TK.map (graphLeftMap L) ≫ hEdge)
          (ULift.up s, toTop.map (SSet.boundary.ι (0 : Fin 2)) stdSimplex0Pt) =
          k (L.δ 0 e.1) s := by
        have hcomp : TK.map (Limits.Sigma.ι _ e) ≫ TK.map (graphLeftMap L) ≫ hEdge =
            TK.map (toTop.map (SSet.boundary.{u} 1).ι) ≫ edgeMap e := by
          rw [← Category.assoc, ← TK.map_comp, graphLeftMap, Limits.Sigma.ι_map, TK.map_comp,
            Category.assoc, hEdgeIota]
        rw [hcomp]
        change (sq e).1 (stdSimplex1HomeoI (toTop.map (∂Δ[1]).ι
          (toTop.map (SSet.boundary.ι (0 : Fin 2)) stdSimplex0Pt)), s) = _
        rw [stdSimplex1HomeoI_boundary_zero]
        exact (sq e).2.2.2.2 s
      exact hLside.trans hRside.symm
  let Hmap : TK.obj |L| ⟶ Z := hpo.desc hVert hEdge hComm
  have hFace : ∀ (s₀ : I) (φ : |L| ⟶ Z),
      (∀ v : L _⦋0⦌, k v s₀ = φ (realizedVertex v)) →
      (∀ (e : L.nonDegenerate 1) (t : I),
        (sq e).1 (t, s₀) = φ (realizedEdgePath (SSet.Edge.mk' e.1) t)) →
      ∀ x : |L|, Hmap (ULift.up s₀, x) = φ x := by
    intro s₀ φ hφv hφe
    let slice : |L| ⟶ Z :=
      TopCat.ofHom ⟨fun x ↦ Hmap (ULift.up s₀, x),
        Hmap.hom.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hEq : slice = φ := by
      refine (graphIsPushout hL).hom_ext ?_ ?_
      · refine Limits.Sigma.hom_ext _ _ fun v ↦ ?_
        ext a
        have ha : a = stdSimplex0Pt := by
          let : Unique |(Δ[0] : SSet.{u})| := (⦋0⦌.toTopHomeo.{u}.toEquiv).unique
          exact Subsingleton.elim _ _
        subst ha
        have hfac : TK.map (Limits.Sigma.ι (fun _ : L _⦋0⦌ ↦ |(Δ[0] : SSet.{u})|) v) ≫
            TK.map (graphRightMap L) ≫ Hmap = vertMap v := by
          rw [hpo.inl_desc, hVertIota]
        have hLval := ConcreteCategory.congr_hom hfac (ULift.up s₀, stdSimplex0Pt)
        change Hmap (ULift.up s₀, (Limits.Sigma.ι _ v ≫ graphRightMap L) stdSimplex0Pt) =
          k v s₀ at hLval
        have hRval : (Limits.Sigma.ι (fun _ : L _⦋0⦌ ↦ |(Δ[0] : SSet.{u})|) v ≫
            graphRightMap L ≫ φ) stdSimplex0Pt = φ (realizedVertex v) := by
          rw [graphRightMap, Limits.Sigma.ι_comp_desc_assoc]
          change φ (toTop.map (SSet.yonedaEquiv.symm v) stdSimplex0Pt) = _
          rw [← realizedVertex_eq_yoneda]
        change Hmap (ULift.up s₀, (Limits.Sigma.ι _ v ≫ graphRightMap L) stdSimplex0Pt) = _
        rw [hLval, hφv v]
        exact hRval.symm
      · refine Limits.Sigma.hom_ext _ _ fun e ↦ ?_
        ext a
        obtain ⟨t, rfl⟩ := stdSimplex1HomeoI.symm.surjective a
        have hfac : TK.map (Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ |(Δ[1] : SSet.{u})|) e) ≫
            TK.map (graphBotMap L) ≫ Hmap = edgeMap e := by
          rw [hpo.inr_desc, hEdgeIota]
        have hLval := ConcreteCategory.congr_hom hfac (ULift.up s₀, stdSimplex1HomeoI.symm t)
        change Hmap (ULift.up s₀, (Limits.Sigma.ι _ e ≫ graphBotMap L) (stdSimplex1HomeoI.symm t)) =
          (sq e).1 (stdSimplex1HomeoI (stdSimplex1HomeoI.symm t), s₀) at hLval
        rw [Homeomorph.apply_symm_apply] at hLval
        have hRval : (Limits.Sigma.ι (fun _ : L.nonDegenerate 1 ↦ |(Δ[1] : SSet.{u})|) e ≫
            graphBotMap L ≫ φ) (stdSimplex1HomeoI.symm t) =
            φ (realizedEdgePath (SSet.Edge.mk' e.1) t) := by
          rw [graphBotMap, Limits.Sigma.ι_comp_desc_assoc, realizedEdgePath_apply_yoneda]
          rfl
        change Hmap (ULift.up s₀, (Limits.Sigma.ι _ e ≫ graphBotMap L) (stdSimplex1HomeoI.symm t)) = _
        rw [hLval, hφe e t]
        exact hRval.symm
    exact fun x ↦ ConcreteCategory.congr_hom hEq x
  exact {
    toFun := fun p ↦ Hmap (ULift.up p.1, p.2)
    continuous_toFun := Hmap.hom.continuous.comp
      ((continuous_uliftUp.comp continuous_fst).prodMk continuous_snd)
    map_zero_left := hFace 0 f (fun v ↦ (k v).source) (fun e t ↦ (sq e).2.1 t)
    map_one_left := hFace 1 g (fun v ↦ (k v).target) (fun e t ↦ (sq e).2.2.1 t) }

private theorem fundamentalGroupMulEquivOfPath_asHom {X : TopCat.{u}} {x₀ x₁ : X}
    (p : Path x₀ x₁) (α : FundamentalGroup X x₀) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath p α).asHom =
      inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) :
          (FundamentalGroupoid.mk x₀ : FundamentalGroupoid X) ⟶ FundamentalGroupoid.mk x₁) ≫
        α.asHom ≫
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) :
          (FundamentalGroupoid.mk x₀ : FundamentalGroupoid X) ⟶ FundamentalGroupoid.mk x₁) := by
  let e : (FundamentalGroupoid.mk x₀ : FundamentalGroupoid X) ≅ FundamentalGroupoid.mk x₁ :=
    (Groupoid.isoEquivHom _ _).symm (Path.Homotopic.Quotient.mk p)
  have he : e.hom = FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) := rfl
  have hinv : e.inv = inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) :
      (FundamentalGroupoid.mk x₀ : FundamentalGroupoid X) ⟶ FundamentalGroupoid.mk x₁) := by
    rw [← he]
    exact IsIso.eq_inv_of_hom_inv_id e.hom_inv_id
  change e.inv ≫ α.asHom ≫ e.hom = _
  rw [he, hinv]

private theorem fundamentalGroupoid_inv_fromPath {X : TopCat.{u}} {a b : X} (q : Path a b) :
    (inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q) :
        (FundamentalGroupoid.mk a : FundamentalGroupoid X) ⟶ FundamentalGroupoid.mk b)) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q.symm) := by
  refine (IsIso.eq_inv_of_hom_inv_id ?_).symm
  rw [FundamentalGroupoid.comp_eq, ← Path.Homotopic.Quotient.mk_trans]
  exact Quotient.sound ⟨(Path.Homotopy.reflTransSymm q).symm⟩

/-- **Graph-map homotopy lemma (HTT Example 7.2.1.4, `n = 1`)**: if `L` is a connected
one-dimensional simplicial set with basepoint vertex `v₀`, and `f, g : |L| ⟶ Z` are continuous
maps into an arbitrary topological space `Z` together with a path `k₀ : Path (f x₀) (g x₀)`
intertwining `f_*` and `g_*` on `FundamentalGroup |L| (realizedVertex v₀)`, then `f` and `g` are
homotopic. No asphericity assumption on `Z` is required. -/
theorem homotopic_of_fundamentalGroup_eq_on_graph {L : SSet.{u}} (hL : IsOneDimensional L)
    (hPC : PathConnectedSpace |L|) (v₀ : L _⦋0⦌) {Z : TopCat.{u}} (f g : |L| ⟶ Z)
    (k₀ : Path (f (realizedVertex v₀)) (g (realizedVertex v₀)))
    (hπ₁ : ∀ α : FundamentalGroup |L| (realizedVertex v₀),
      FundamentalGroup.fundamentalGroupMulEquivOfPath k₀
        (FundamentalGroup.map f.hom (realizedVertex v₀) α) =
      FundamentalGroup.map g.hom (realizedVertex v₀) α) :
    f.hom.Homotopic g.hom := by
  let p : ∀ v : L _⦋0⦌, Path (realizedVertex v₀) (realizedVertex v) :=
    fun v ↦ PathConnectedSpace.somePath (realizedVertex v₀) (realizedVertex v)
  let k : ∀ v : L _⦋0⦌, Path (f (realizedVertex v)) (g (realizedVertex v)) :=
    fun v ↦ ((p v).map f.hom.continuous).symm.trans (k₀.trans ((p v).map g.hom.continuous))
  have hSq : ∀ e : L.nonDegenerate 1,
      ∃ F : C(I × I, Z),
        (∀ t, F (t, 0) = f (realizedEdgePath (SSet.Edge.mk' e.1) t)) ∧
        (∀ t, F (t, 1) = g (realizedEdgePath (SSet.Edge.mk' e.1) t)) ∧
        (∀ s, F (0, s) = k (L.δ 1 e.1) s) ∧
        (∀ s, F (1, s) = k (L.δ 0 e.1) s) := by
    intro e
    let v : L _⦋0⦌ := L.δ 1 e.1
    let w : L _⦋0⦌ := L.δ 0 e.1
    let γ : Path (realizedVertex v) (realizedVertex w) := realizedEdgePath (SSet.Edge.mk' e.1)
    let loop : Path (realizedVertex v₀) (realizedVertex v₀) := ((p v).trans γ).trans (p w).symm
    let α : FundamentalGroup |L| (realizedVertex v₀) :=
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loop)
    have hα := congrArg End.asHom (hπ₁ α)
    have hClass :
        Path.Homotopic.Quotient.mk ((γ.map f.hom.continuous).trans (k w)) =
          Path.Homotopic.Quotient.mk ((k v).trans (γ.map g.hom.continuous)) := by
      let pvF : (FundamentalGroupoid.mk (f (realizedVertex v₀)) : FundamentalGroupoid Z) ⟶
          FundamentalGroupoid.mk (f (realizedVertex v)) :=
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk ((p v).map f.hom.continuous))
      let pwF : (FundamentalGroupoid.mk (f (realizedVertex v₀)) : FundamentalGroupoid Z) ⟶
          FundamentalGroupoid.mk (f (realizedVertex w)) :=
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk ((p w).map f.hom.continuous))
      let γF : (FundamentalGroupoid.mk (f (realizedVertex v)) : FundamentalGroupoid Z) ⟶
          FundamentalGroupoid.mk (f (realizedVertex w)) :=
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (γ.map f.hom.continuous))
      let pvG : (FundamentalGroupoid.mk (g (realizedVertex v₀)) : FundamentalGroupoid Z) ⟶
          FundamentalGroupoid.mk (g (realizedVertex v)) :=
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk ((p v).map g.hom.continuous))
      let pwG : (FundamentalGroupoid.mk (g (realizedVertex v₀)) : FundamentalGroupoid Z) ⟶
          FundamentalGroupoid.mk (g (realizedVertex w)) :=
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk ((p w).map g.hom.continuous))
      let γG : (FundamentalGroupoid.mk (g (realizedVertex v)) : FundamentalGroupoid Z) ⟶
          FundamentalGroupoid.mk (g (realizedVertex w)) :=
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (γ.map g.hom.continuous))
      let k0M : (FundamentalGroupoid.mk (f (realizedVertex v₀)) : FundamentalGroupoid Z) ⟶
          FundamentalGroupoid.mk (g (realizedVertex v₀)) :=
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk k₀)
      have hfLoop : (FundamentalGroup.map f.hom (realizedVertex v₀) α).asHom =
          pvF ≫ γF ≫ inv pwF := by
        dsimp only [pvF, pwF, γF]
        rw [fundamentalGroupoid_inv_fromPath]
        change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk loop) f.hom =
          Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk ((p v).map f.hom.continuous))
            (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (γ.map f.hom.continuous))
              (Path.Homotopic.Quotient.mk ((p w).map f.hom.continuous).symm))
        rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
          ← Path.Homotopic.Quotient.mk_map]
        have hloopF : loop.map f.hom.continuous =
            (((p v).map f.hom.continuous).trans (γ.map f.hom.continuous)).trans
              ((p w).map f.hom.continuous).symm := by
          simp [loop]
        rw [hloopF]
        exact Quotient.sound ⟨Path.Homotopy.transAssoc _ _ _⟩
      have hgLoop : (FundamentalGroup.map g.hom (realizedVertex v₀) α).asHom =
          pvG ≫ γG ≫ inv pwG := by
        dsimp only [pvG, pwG, γG]
        rw [fundamentalGroupoid_inv_fromPath]
        change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk loop) g.hom =
          Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk ((p v).map g.hom.continuous))
            (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (γ.map g.hom.continuous))
              (Path.Homotopic.Quotient.mk ((p w).map g.hom.continuous).symm))
        rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
          ← Path.Homotopic.Quotient.mk_map]
        have hloopG : loop.map g.hom.continuous =
            (((p v).map g.hom.continuous).trans (γ.map g.hom.continuous)).trans
              ((p w).map g.hom.continuous).symm := by
          simp [loop]
        rw [hloopG]
        exact Quotient.sound ⟨Path.Homotopy.transAssoc _ _ _⟩
      have hconj : inv k0M ≫ (pvF ≫ γF ≫ inv pwF) ≫ k0M =
          pvG ≫ γG ≫ inv pwG := by
        rw [← hfLoop, ← hgLoop]
        exact (fundamentalGroupMulEquivOfPath_asHom k₀ _).symm.trans hα
      have hGoal : γF ≫ (inv pwF ≫ k0M ≫ pwG) =
          (inv pvF ≫ k0M ≫ pvG) ≫ γG := by
        have h1 : pvF ≫ γF ≫ inv pwF ≫ k0M = k0M ≫ pvG ≫ γG ≫ inv pwG := by
          have := congrArg (k0M ≫ ·) hconj
          simpa [Category.assoc] using this
        have h2 := congrArg (fun m ↦ inv pvF ≫ m ≫ pwG) h1
        simpa [Category.assoc] using h2
      have hL : γF ≫ (inv pwF ≫ k0M ≫ pwG) =
          FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk ((γ.map f.hom.continuous).trans (k w))) := by
        dsimp only [pwF, γF, pwG, k0M]
        rw [fundamentalGroupoid_inv_fromPath]
        simp [k, FundamentalGroupoid.comp_eq, Path.Homotopic.Quotient.mk_trans]
      have hR : (inv pvF ≫ k0M ≫ pvG) ≫ γG =
          FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk ((k v).trans (γ.map g.hom.continuous))) := by
        dsimp only [pvF, pvG, γG, k0M]
        rw [fundamentalGroupoid_inv_fromPath]
        simp [k, FundamentalGroupoid.comp_eq, Path.Homotopic.Quotient.mk_trans]
      exact hL.symm.trans (hGoal.trans hR)
    exact EdgeSquare.square_of_path_classes
      (γ.map f.hom.continuous) (γ.map g.hom.continuous) (k v) (k w) hClass
  exact ⟨graphHomotopyOfSquares hL f g k fun e ↦
    ⟨Classical.choose (hSq e), Classical.choose_spec (hSq e)⟩⟩

/-! ### Section 3: Simplicial bouquet of circles `⋁_{b ∈ B} S¹` -/

private def bouquetMapFn (B : Type u) {m n : SimplexCategory} (g : n ⟶ m) :
    Option (B × { f : m ⟶ ⦋1⦌ // Function.Surjective f.toOrderHom }) →
    Option (B × { f : n ⟶ ⦋1⦌ // Function.Surjective f.toOrderHom }) :=
  fun x ↦ match x with
  | none => none
  | some (b, ⟨f, _⟩) =>
    if h : Function.Surjective (g ≫ f).toOrderHom then
      some (b, ⟨g ≫ f, h⟩)
    else
      none

/-- The simplicial bouquet of circles `⋁_{b ∈ B} S¹`: one `0`-simplex (`none`) and one
nondegenerate `1`-simplex loop per `b : B`, with higher simplices given by surjections
`⦋n⦌ ↠ ⦋1⦌` (all degenerate for `n ≥ 2`). -/
def bouquetSSet (B : Type u) : SSet.{u} where
  obj n := Option (B × { f : n.unop ⟶ ⦋1⦌ // Function.Surjective f.toOrderHom })
  map {m n} g := TypeCat.ofHom (bouquetMapFn B g.unop)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro x
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨b, f, hf⟩
      change bouquetMapFn B (𝟙 n.unop) (some (b, ⟨f, hf⟩)) = some (b, ⟨f, hf⟩)
      unfold bouquetMapFn
      dsimp only
      have h : Function.Surjective ((𝟙 n.unop) ≫ f).toOrderHom := by simpa using hf
      rw [dite_eq_left h]
      simp
  map_comp {m n k} g h := by
    apply ConcreteCategory.hom_ext
    intro x
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨b, f, hf⟩
      change bouquetMapFn B (h.unop ≫ g.unop) (some (b, ⟨f, hf⟩)) =
        bouquetMapFn B h.unop (bouquetMapFn B g.unop (some (b, ⟨f, hf⟩)))
      unfold bouquetMapFn
      dsimp only
      by_cases hg : Function.Surjective (g.unop ≫ f).toOrderHom
      · rw [dite_eq_left hg]
        dsimp only
        by_cases hhg : Function.Surjective ((h.unop ≫ g.unop) ≫ f).toOrderHom
        · have hhg' : Function.Surjective (h.unop ≫ (g.unop ≫ f)).toOrderHom := by
            simpa only [Category.assoc] using hhg
          rw [dite_eq_left hhg, dite_eq_left hhg']
          simp [Category.assoc]
        · have hhg' : ¬ Function.Surjective (h.unop ≫ (g.unop ≫ f)).toOrderHom := by
            simpa only [Category.assoc] using hhg
          rw [dite_eq_right hhg, dite_eq_right hhg']
      · rw [dite_eq_right hg]
        have hnot : ¬ Function.Surjective ((h.unop ≫ g.unop) ≫ f).toOrderHom := by
          intro hsurj
          apply hg
          intro y
          obtain ⟨z, hz⟩ := hsurj y
          exact ⟨h.unop.toOrderHom z, hz⟩
        rw [dite_eq_right hnot]

/-- The unique vertex of the simplicial bouquet `bouquetSSet B`. -/
def bouquetVertex (B : Type u) : (bouquetSSet B) _⦋0⦌ := none

/-- `bouquetSSet B` has a unique `0`-simplex. -/
instance bouquetSSet_obj_zero_unique (B : Type u) : Unique ((bouquetSSet B) _⦋0⦌) where
  default := bouquetVertex B
  uniq x := by
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨_, f, hf⟩
      obtain ⟨i, hi⟩ := hf 0
      obtain ⟨j, hj⟩ := hf 1
      let : Subsingleton (Fin (⦋0⦌.len + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      have hij : i = j := Subsingleton.elim i j
      rw [hij] at hi
      exact absurd (hi.symm.trans hj) (by decide)

/-- `bouquetSSet B` is connected (`Subsingleton (π₀ (bouquetSSet B))`). -/
theorem bouquetSSet_subsingleton_piZero (B : Type u) :
    Subsingleton (π₀ (bouquetSSet B)) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨u, rfl⟩ := π₀.mk_surjective a
  obtain ⟨v, rfl⟩ := π₀.mk_surjective b
  rw [Subsingleton.elim u v]

/-- The `1`-simplex of `bouquetSSet B` corresponding to `b : B`. -/
def bouquetLoopSimplex (B : Type u) (b : B) : (bouquetSSet B) _⦋1⦌ :=
  some (b, ⟨𝟙 ⦋1⦌, Function.surjective_id⟩)

/-- The generating loop edge of `bouquetSSet B` indexed by `b : B`. -/
def bouquetLoop (B : Type u) (b : B) :
    (bouquetSSet B).Edge (bouquetVertex B) (bouquetVertex B) :=
  SSet.Edge.mk (bouquetLoopSimplex B b) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

@[simp]
theorem bouquetLoop_edge (B : Type u) (b : B) :
    (bouquetLoop B b).edge = bouquetLoopSimplex B b := by rfl

/-- Every generating loop `bouquetLoopSimplex B b` is a nondegenerate `1`-simplex. -/
theorem bouquetLoopSimplex_mem_nonDegenerate (B : Type u) (b : B) :
    bouquetLoopSimplex B b ∈ (bouquetSSet B).nonDegenerate 1 := by
  intro hdeg
  rw [SSet.mem_degenerate_iff] at hdeg
  obtain ⟨m, hm, f, _, y, hy⟩ := hdeg
  have hm0 : m = 0 := by omega
  subst hm0
  have hy0 : y = none := Subsingleton.elim y (bouquetVertex B)
  rw [hy0] at hy
  have hy' : (none : Option (B × { g : ⦋1⦌ ⟶ ⦋1⦌ // Function.Surjective g.toOrderHom })) =
      some (b, ⟨𝟙 ⦋1⦌, Function.surjective_id⟩) := hy
  cases hy'

/-- `bouquetSSet B` is one-dimensional (`IsOneDimensional (bouquetSSet B)`). -/
theorem bouquetSSet_isOneDimensional (B : Type u) : IsOneDimensional (bouquetSSet B) := by
  rw [isOneDimensional_iff_dim_lt]
  intro s
  by_contra hlt
  have hge : 2 ≤ s.dim := Nat.le_of_not_lt hlt
  apply s.nonDegenerate
  rw [SSet.mem_degenerate_iff]
  generalize hx : (s.simplex : Option (B × { f : ⦋s.dim⦌ ⟶ ⦋1⦌ // Function.Surjective f.toOrderHom })) = x
  cases x with
  | none =>
    refine ⟨0, by omega, SimplexCategory.const ⦋s.dim⦌ ⦋0⦌ 0, ?_, none, rfl⟩
    rw [SimplexCategory.epi_iff_surjective]
    intro y
    let : Subsingleton (Fin (⦋0⦌.len + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    exact ⟨0, Subsingleton.elim _ _⟩
  | some p =>
    rcases p with ⟨b, f, hf⟩
    refine ⟨1, by omega, f, (SimplexCategory.epi_iff_surjective (f := f)).2 hf,
      bouquetLoopSimplex B b, ?_⟩
    have hf' : Function.Surjective (f ≫ 𝟙 ⦋1⦌).toOrderHom := by simpa using hf
    change bouquetMapFn B f (bouquetLoopSimplex B b) = some (b, ⟨f, hf⟩)
    unfold bouquetMapFn bouquetLoopSimplex
    dsimp only
    rw [dite_eq_left hf']
    simp

/-- Every cell of `realizationCW (bouquetSSet B)` has dimension at most `1`. -/
theorem bouquetSSet_cwComplex_cells_le_one (B : Type u) :
    ∀ e : (realizationCW (bouquetSSet B)).Cells, ((e.j : ℕ) : WithBot ℕ) ≤ (1 : ℕ) := by
  intro e
  let s := realizationCWCellsEquiv _ e
  have hdim : s.dim = e.j := realizationCWCellsEquiv_dim _ e
  have hlt : s.dim < 2 := (isOneDimensional_iff_dim_lt _).1 (bouquetSSet_isOneDimensional B) s
  exact WithBot.coe_le_coe.2 (hdim ▸ Nat.lt_succ_iff.1 hlt)

/-- Every nondegenerate `1`-simplex of `bouquetSSet B` is `bouquetLoopSimplex B b` for a unique
`b : B`. -/
def bouquetNonDegenerateOneEquiv (B : Type u) :
    (bouquetSSet B).nonDegenerate 1 ≃ B where
  toFun e :=
    match h : e.1 with
    | none => False.elim (e.2 (by
        have hσ : (bouquetSSet B).σ 0 (bouquetVertex B) = none := rfl
        rw [h, ← hσ]
        exact (bouquetSSet B).σ_mem_degenerate 0 (bouquetVertex B)))
    | some p => p.1
  invFun b := ⟨bouquetLoopSimplex B b, bouquetLoopSimplex_mem_nonDegenerate B b⟩
  left_inv e := by
    rcases e with ⟨x, hx⟩
    apply Subtype.ext
    cases x with
    | none =>
      exact False.elim (hx (by
        have hσ : (bouquetSSet B).σ 0 (bouquetVertex B) = none := rfl
        rw [← hσ]
        exact (bouquetSSet B).σ_mem_degenerate 0 (bouquetVertex B)))
    | some p =>
      rcases p with ⟨b, f, hf⟩
      have hf1 : f = 𝟙 ⦋1⦌ := by
        have h0 : f.toOrderHom 0 = 0 := by
          obtain ⟨j, hj⟩ := hf 0
          have hle := f.toOrderHom.monotone (Fin.zero_le j)
          rw [hj] at hle
          exact Fin.le_zero_iff.1 hle
        have h1 : f.toOrderHom 1 = 1 := by
          obtain ⟨j, hj⟩ := hf 1
          have hle := f.toOrderHom.monotone (Fin.le_last j)
          rw [hj] at hle
          exact le_antisymm (Fin.le_last _) hle
        ext i
        fin_cases i
        · exact congrArg Fin.val h0
        · exact congrArg Fin.val h1
      subst hf1
      rfl
  right_inv _ := rfl

@[simp]
theorem bouquetNonDegenerateOneEquiv_symm_apply (B : Type u) (b : B) :
    ((bouquetNonDegenerateOneEquiv B).symm b).1 = bouquetLoopSimplex B b := by rfl

@[simp]
theorem bouquetNonDegenerateOneEquiv_loop (B : Type u) (b : B) :
    bouquetNonDegenerateOneEquiv B
      ⟨bouquetLoopSimplex B b, bouquetLoopSimplex_mem_nonDegenerate B b⟩ = b := by
  exact (bouquetNonDegenerateOneEquiv B).apply_symm_apply b

private theorem bouquetFundamentalGroupoid_eq_mk (B : Type u)
    (x : (bouquetSSet B).FundamentalGroupoid) :
    x = SSet.FundamentalGroupoid.mk (bouquetVertex B) := by
  cases x with | mk v =>
  have hv : (v : (bouquetSSet B) _⦋0⦌) = bouquetVertex B := Subsingleton.elim _ _
  exact congrArg SSet.FundamentalGroupoid.mk hv

/-- The fundamental group of the realized bouquet `|bouquetSSet B|` is canonically isomorphic
to `FreeGroup B`, sending `FreeGroup.of b` to the loop class of `realizedEdgePath (bouquetLoop B b)`. -/
def bouquetFundamentalGroupEquiv (B : Type u) :
    FreeGroup B ≃* FundamentalGroup |bouquetSSet B| (realizedVertex (bouquetVertex B)) := by
  letI : IsFreeGroupoid (bouquetSSet B).FundamentalGroupoid :=
    isFreeGroupoid_fundamentalGroupoid_of_isOneDimensional (bouquetSSet_isOneDimensional B)
  let gen : B → End (SSet.FundamentalGroupoid.mk (bouquetVertex B)) :=
    fun b ↦ End.of (SSet.FundamentalGroupoid.homMk (bouquetLoop B b))
  let basis : FreeGroupBasis B (End (SSet.FundamentalGroupoid.mk (bouquetVertex B))) :=
    FreeGroupBasis.ofUniqueLift B gen (by
      intro H _ f
      let lab : Quiver.Labelling (IsFreeGroupoid.Generators (bouquetSSet B).FundamentalGroupoid) H :=
        fun a b e ↦ f (bouquetNonDegenerateOneEquiv B ⟨e.1.edge, e.2⟩)
      obtain ⟨F, hF, uF⟩ := IsFreeGroupoid.unique_lift lab
      refine ⟨(SingleObj.toEnd H).symm.toMonoidHom.comp
        (F.mapEnd (SSet.FundamentalGroupoid.mk (bouquetVertex B))), ?_, ?_⟩
      · intro b
        exact hF (SSet.FundamentalGroupoid.mk (bouquetVertex B))
          (SSet.FundamentalGroupoid.mk (bouquetVertex B))
          ⟨bouquetLoop B b, bouquetLoopSimplex_mem_nonDegenerate B b⟩
      · intro E hE
        let G : (bouquetSSet B).FundamentalGroupoid ⥤ SingleObj H :=
          { obj := fun _ ↦ SingleObj.star H
            map := fun {x y} p ↦
              have hx := bouquetFundamentalGroupoid_eq_mk B x
              have hy := bouquetFundamentalGroupoid_eq_mk B y
              (SingleObj.toEnd H (E (End.of (eqToHom hx.symm ≫ p ≫ eqToHom hy)))).asHom
            map_id := fun x ↦ by
              have hx := bouquetFundamentalGroupoid_eq_mk B x
              subst hx
              change (SingleObj.toEnd H (E (End.of (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _)))).asHom = 𝟙 (SingleObj.star H)
              rw [Category.id_comp, Category.comp_id]
              change (SingleObj.toEnd H (E 1)).asHom = (1 : End (SingleObj.star H)).asHom
              rw [map_one, map_one]
            map_comp := fun {x y z} p q ↦ by
              have hx := bouquetFundamentalGroupoid_eq_mk B x
              have hy := bouquetFundamentalGroupoid_eq_mk B y
              have hz := bouquetFundamentalGroupoid_eq_mk B z
              subst hx; subst hy; subst hz
              change (SingleObj.toEnd H (E (End.of (𝟙 _ ≫ (p ≫ q) ≫ 𝟙 _)))).asHom =
                (SingleObj.toEnd H (E (End.of (𝟙 _ ≫ p ≫ 𝟙 _)))).asHom ≫
                (SingleObj.toEnd H (E (End.of (𝟙 _ ≫ q ≫ 𝟙 _)))).asHom
              simp only [Category.id_comp, Category.comp_id]
              change (SingleObj.toEnd H (E (End.of q * End.of p))).asHom =
                (SingleObj.toEnd H (E (End.of q)) * SingleObj.toEnd H (E (End.of p))).asHom
              rw [map_mul, map_mul] }
        have hGF : G = F := uF G fun a b e ↦ by
          cases a with | mk va =>
          cases b with | mk vb =>
          have hva : va = bouquetVertex B := (bouquetSSet_obj_zero_unique B).uniq va
          have hvb : vb = bouquetVertex B := (bouquetSSet_obj_zero_unique B).uniq vb
          subst hva; subst hvb
          let idx : B := bouquetNonDegenerateOneEquiv B ⟨e.1.edge, e.2⟩
          have hedge : e.1.edge = bouquetLoopSimplex B idx :=
            congrArg Subtype.val ((bouquetNonDegenerateOneEquiv B).symm_apply_apply ⟨e.1.edge, e.2⟩).symm
          have heq : e.1 = bouquetLoop B idx := SSet.Edge.ext hedge
          change (SingleObj.toEnd H (E (End.of (𝟙 _ ≫
            SSet.FundamentalGroupoid.homMk e.1 ≫ 𝟙 _)))).asHom = f idx
          rw [Category.id_comp, Category.comp_id, heq]
          exact hE idx
        ext m
        have hGm : (SingleObj.toEnd H).symm (G.mapEnd (SSet.FundamentalGroupoid.mk (bouquetVertex B)) m) =
            E m := by
          change (SingleObj.toEnd H).symm (SingleObj.toEnd H (E (End.of (𝟙 _ ≫ m.asHom ≫ 𝟙 _)))) = E m
          rw [Category.id_comp, Category.comp_id, MulEquiv.symm_apply_apply]
        have hEq := congrArg (fun K : (bouquetSSet B).FundamentalGroupoid ⥤ SingleObj H ↦
          (SingleObj.toEnd H).symm (K.mapEnd (SSet.FundamentalGroupoid.mk (bouquetVertex B)) m)) hGF
        exact hGm.symm.trans hEq)
  exact basis.repr.symm.trans (realizedFundamentalGroupMulEquiv (bouquetSSet B) (bouquetVertex B))

@[simp]
theorem bouquetFundamentalGroupEquiv_of (B : Type u) (b : B) :
    bouquetFundamentalGroupEquiv B (FreeGroup.of b) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (realizedEdgePath (bouquetLoop B b))) := by
  unfold bouquetFundamentalGroupEquiv
  dsimp only [MulEquiv.trans_apply]
  change (realizedFundamentalGroupMulEquiv (bouquetSSet B) (bouquetVertex B))
    (FreeGroup.lift (fun b : B ↦ End.of (SSet.FundamentalGroupoid.homMk (bouquetLoop B b)))
      (FreeGroup.of b)) = _
  rw [FreeGroup.lift_apply_of, realizedFundamentalGroupMulEquiv_apply]
  apply End.ext
  exact realizationFundamentalGroupoidFunctor_map_homMk (bouquetSSet B) (bouquetLoop B b)

/-! ### Section 4: Complete `(1) ⇔ (2) ⇔ (3)` for HTT Example 7.2.1.4 at `n = 1` -/

private theorem subsingleton_piZero_skeleton_two {X : SSet.{u}} (hSub : Subsingleton (π₀ X)) :
    Subsingleton (π₀ (X.skeleton 2 : SSet.{u})) := by
  have hInj : Function.Injective (SSet.mapπ₀ (X.skeleton 2).ι) := by
    let mkSk : X _⦋0⦌ → (X.skeleton 2 : SSet.{u}) _⦋0⦌ :=
      fun v ↦ ⟨v, X.mem_skeleton v (by omega)⟩
    let invFun : π₀ X → π₀ (X.skeleton 2 : SSet.{u}) :=
      π₀.lift (fun v ↦ π₀.mk (mkSk v)) (fun a b e ↦ by
        refine π₀.sound (SSet.Edge.mk (⟨e.edge, X.mem_skeleton e.edge (by omega)⟩ :
          (X.skeleton 2 : SSet.{u}) _⦋1⦌) ?_ ?_)
        · exact Subtype.ext e.src_eq
        · exact Subtype.ext e.tgt_eq)
    apply Function.LeftInverse.injective (g := invFun)
    intro c
    induction c using π₀.rec with
    | mk v =>
      change invFun (π₀.mk v.val) = π₀.mk v
      exact π₀.lift_mk _ _ v.val
  exact hInj.subsingleton

private theorem pathConnectedSpace_toTop_of_subsingleton_piZero {L : SSet.{u}}
    (hSub : Subsingleton (π₀ L)) (v₀ : L _⦋0⦌) : PathConnectedSpace |L| := by
  have hSubZ : Subsingleton (ZerothHomotopy |L|) :=
    (realizationComponentEquiv L).symm.injective.subsingleton
  refine ⟨⟨realizedVertex v₀⟩, fun x y ↦ ?_⟩
  exact Quotient.exact (Subsingleton.elim (ZerothHomotopy.mk x) (ZerothHomotopy.mk y))

/-- Fundamental-group naturality along a continuous homotopy `H : (s ≫ r) ∼ id`: conjugating
`(s ≫ r)_*` by the basepoint track `H.evalAt x₀` yields the identity on `π₁(Z, x₀)`. -/
private theorem fundamentalGroup_retract_left_inv {Z Y : TopCat.{u}}
    (s : Z ⟶ Y) (r : Y ⟶ Z) (H : (s ≫ r).hom.Homotopy (ContinuousMap.id Z))
    {x₀ : Z} {y₀ : Y} (γ : Path y₀ (s x₀)) :
    let k : Path (r y₀) x₀ := (γ.map r.hom.continuous).trans (H.evalAt x₀)
    let S : FundamentalGroup Z x₀ →* FundamentalGroup Y y₀ :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm).toMonoidHom.comp
        (FundamentalGroup.map s.hom x₀)
    let R : FundamentalGroup Y y₀ →* FundamentalGroup Z x₀ :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath k).toMonoidHom.comp
        (FundamentalGroup.map r.hom y₀)
    ∀ α : FundamentalGroup Z x₀, R (S α) = α := by
  intro k S R α
  apply End.ext
  let γM : (FundamentalGroupoid.mk y₀ : FundamentalGroupoid Y) ⟶ FundamentalGroupoid.mk (s x₀) :=
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ)
  let rγM : (FundamentalGroupoid.mk (r y₀) : FundamentalGroupoid Z) ⟶
      FundamentalGroupoid.mk (r (s x₀)) :=
    (FundamentalGroupoid.map r.hom).map γM
  let hM : (FundamentalGroupoid.mk (r (s x₀)) : FundamentalGroupoid Z) ⟶
      FundamentalGroupoid.mk x₀ :=
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (H.evalAt x₀))
  have hkM : (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk k) :
      (FundamentalGroupoid.mk (r y₀) : FundamentalGroupoid Z) ⟶ FundamentalGroupoid.mk x₀) =
      rγM ≫ hM := by
    dsimp only [k, rγM, γM, hM]
    change Path.Homotopic.Quotient.mk ((γ.map r.hom.continuous).trans (H.evalAt x₀)) =
      Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk γ) r.hom)
        (Path.Homotopic.Quotient.mk (H.evalAt x₀))
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_map]
  have hNat := (FundamentalGroupoidFunctor.homotopicMapsNatIso H).naturality α.asHom
  have hSR : (FundamentalGroupoid.map (s ≫ r).hom).map α.asHom ≫ hM = hM ≫ α.asHom := by
    have hid : (FundamentalGroupoid.map (ContinuousMap.id Z)).map α.asHom = α.asHom :=
      Quotient.inductionOn α.asHom fun q ↦ by
        change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk q) (ContinuousMap.id Z) =
          Path.Homotopic.Quotient.mk q
        rw [← Path.Homotopic.Quotient.mk_map]
        rfl
    change (FundamentalGroupoid.map (s ≫ r).hom).map α.asHom ≫ hM =
      hM ≫ (FundamentalGroupoid.map (ContinuousMap.id Z)).map α.asHom at hNat
    rw [hid] at hNat
    exact hNat
  let sα : (FundamentalGroupoid.mk (s x₀) : FundamentalGroupoid Y) ⟶ FundamentalGroupoid.mk (s x₀) :=
    (FundamentalGroupoid.map s.hom).map α.asHom
  let γSymmM : (FundamentalGroupoid.mk (s x₀) : FundamentalGroupoid Y) ⟶ FundamentalGroupoid.mk y₀ :=
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ.symm)
  have hS : (S α).asHom = γM ≫ sα ≫ γSymmM := by
    rw [show S α = FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm
      (FundamentalGroup.map s.hom x₀ α) from rfl,
      fundamentalGroupMulEquivOfPath_asHom]
    have hinvγ : (inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ.symm) :
        (FundamentalGroupoid.mk (s x₀) : FundamentalGroupoid Y) ⟶ FundamentalGroupoid.mk y₀)) =
        γM := by
      rw [← fundamentalGroupoid_inv_fromPath γ, IsIso.inv_inv]
    rw [hinvγ]
    rfl
  have hR : (R (S α)).asHom =
      inv (rγM ≫ hM) ≫ (FundamentalGroupoid.map r.hom).map (S α).asHom ≫ (rγM ≫ hM) := by
    rw [show R (S α) = FundamentalGroup.fundamentalGroupMulEquivOfPath k
      (FundamentalGroup.map r.hom y₀ (S α)) from rfl,
      fundamentalGroupMulEquivOfPath_asHom]
    have hcongr : ∀ {a b : FundamentalGroupoid Z} (f g : a ⟶ b)
        (m : a ⟶ a), f = g → inv f ≫ m ≫ f = inv g ≫ m ≫ g := by
      rintro _ _ f _ m rfl; rfl
    exact hcongr (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk k)) (rγM ≫ hM) _ hkM
  rw [hR, hS, Functor.map_comp, Functor.map_comp]
  let srα : (FundamentalGroupoid.mk (r (s x₀)) : FundamentalGroupoid Z) ⟶
      FundamentalGroupoid.mk (r (s x₀)) :=
    (FundamentalGroupoid.map (s ≫ r).hom).map α.asHom
  have hComp : (FundamentalGroupoid.map r.hom).map sα = srα := by
    dsimp only [sα, srα]
    exact Quotient.inductionOn α.asHom fun q ↦ by
      change Path.Homotopic.Quotient.map
          (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk q) s.hom) r.hom =
        Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk q) (s ≫ r).hom
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_map]
      rfl
  have hSymm : (FundamentalGroupoid.map r.hom).map γSymmM =
      (inv rγM : (FundamentalGroupoid.mk (r (s x₀)) : FundamentalGroupoid Z) ⟶
        FundamentalGroupoid.mk (r y₀)) := by
    refine IsIso.eq_inv_of_hom_inv_id (f := rγM) ?_
    change (FundamentalGroupoid.map r.hom).map γM ≫ (FundamentalGroupoid.map r.hom).map γSymmM = 𝟙 _
    rw [← Functor.map_comp]
    have hγid : γM ≫ γSymmM = 𝟙 _ := by
      change Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk γ)
        (Path.Homotopic.Quotient.mk γ.symm) = Path.Homotopic.Quotient.mk (Path.refl y₀)
      rw [← Path.Homotopic.Quotient.mk_trans]
      exact Quotient.sound ⟨(Path.Homotopy.reflTransSymm γ).symm⟩
    rw [hγid, (FundamentalGroupoid.map r.hom).map_id]
  rw [hComp, hSymm]
  have hSR' : srα ≫ hM = hM ≫ α.asHom := hSR
  have hcancel : inv (rγM ≫ hM) ≫
      (rγM ≫ srα ≫
        (inv rγM : (FundamentalGroupoid.mk (r (s x₀)) : FundamentalGroupoid Z) ⟶
          FundamentalGroupoid.mk (r y₀))) ≫
      (rγM ≫ hM) = α.asHom := by
    rw [IsIso.inv_comp]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc, hSR']
  exact hcancel

/-- **Connected `n = 1` bouquet equivalence**: if a connected Kan complex `X` satisfies condition (1)
of HTT Example 7.2.1.4 at `n = 1`, then `|X|` is homotopy equivalent to a simplicial bouquet of
circles `|bouquetSSet B|` for a free basis `B` of `π₁(|X|, x₀)`. -/
theorem exists_bouquet_homotopyEquiv_of_hasHomotopyDimensionLE_one_connected (X : KanCat.{u})
    (hSub : Subsingleton (π₀ X.obj)) (vX : X.obj _⦋0⦌)
    (h1 : HasHomotopyDimensionLE
      (simplicialOvercategory (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
      (overcategoryVertex (Edge.id (spaces.ofKan X))) (1 : ℕ)) :
    ∃ B : Type u, Nonempty (ContinuousMap.HomotopyEquiv (toTop.obj X.obj) (toTop.obj (bouquetSSet B))) := by
  obtain ⟨s, ⟨H⟩⟩ := exists_skeleton_retraction_of_hasHomotopyDimensionLE X 1 h1
  let Y : SSet.{u} := X.obj.skeleton 2
  let r : |Y| ⟶ |X.obj| := toTop.map (X.obj.skeleton 2).ι
  have hY1 : IsOneDimensional Y := isOneDimensional_skeleton_two X.obj
  have hSubY : Subsingleton (π₀ Y) := subsingleton_piZero_skeleton_two hSub
  let v₀ : Y _⦋0⦌ := ⟨vX, X.obj.mem_skeleton vX (by omega)⟩
  have hPCY : PathConnectedSpace |Y| := pathConnectedSpace_toTop_of_subsingleton_piZero hSubY v₀
  let y₀ : |Y| := realizedVertex v₀
  let x₀ : |X.obj| := r y₀
  let γ : Path y₀ (s x₀) := PathConnectedSpace.somePath y₀ (s x₀)
  let k : Path (r y₀) x₀ := (γ.map r.hom.continuous).trans (H.evalAt x₀)
  let S : FundamentalGroup |X.obj| x₀ →* FundamentalGroup |Y| y₀ :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm).toMonoidHom.comp
      (FundamentalGroup.map s.hom x₀)
  let R : FundamentalGroup |Y| y₀ →* FundamentalGroup |X.obj| x₀ :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath k).toMonoidHom.comp
      (FundamentalGroup.map r.hom y₀)
  have hRS : ∀ α : FundamentalGroup |X.obj| x₀, R (S α) = α :=
    fundamentalGroup_retract_left_inv s r H γ
  have hSInj : Function.Injective S := Function.LeftInverse.injective hRS
  have hFreeY : IsFreeGroup (FundamentalGroup |Y| y₀) :=
    isFreeGroup_fundamentalGroup_of_isOneDimensional hY1 hSubY v₀
  have hFreeRange : IsFreeGroup S.range := Subgroup.isFreeGroupOfIsFreeGroup S.range
  have hFreeX : IsFreeGroup (FundamentalGroup |X.obj| x₀) :=
    IsFreeGroup.ofMulEquiv (MulEquiv.ofBijective S.rangeRestrict
      ⟨fun a b h ↦ hSInj (congrArg Subtype.val h), S.rangeRestrict_surjective⟩).symm
  let G := FundamentalGroup |X.obj| x₀
  let B : Type u := IsFreeGroup.Generators G
  let eG : FreeGroup B ≃* G := IsFreeGroup.mulEquiv G
  let W : SSet.{u} := bouquetSSet B
  let w₀ : W _⦋0⦌ := bouquetVertex B
  have hW1 : IsOneDimensional W := bouquetSSet_isOneDimensional B
  have hPCW : PathConnectedSpace |W| :=
    pathConnectedSpace_toTop_of_subsingleton_piZero (bouquetSSet_subsingleton_piZero B) w₀
  let eW : FreeGroup B ≃* FundamentalGroup |W| (realizedVertex w₀) :=
    bouquetFundamentalGroupEquiv B
  let aIso : FundamentalGroup |W| (realizedVertex w₀) ≃* G := eW.symm.trans eG
  -- Construct `a : |W| ⟶ |X|` realizing `aIso : π₁(|W|) ≃* G`
  let a : |W| ⟶ |X.obj| :=
    graphMapOfEdgePaths hW1 (fun _ ↦ x₀) fun e ↦
      Quot.out (eG (FreeGroup.of (bouquetNonDegenerateOneEquiv B e))).asHom
  have ha₀ : a (realizedVertex w₀) = x₀ := graphMapOfEdgePaths_vertex hW1 _ _ w₀
  have haMap : ∀ β : FundamentalGroup |W| (realizedVertex w₀),
      FundamentalGroup.mapOfEq a.hom ha₀ β = aIso β := by
    have hEqHom : (FundamentalGroup.mapOfEq a.hom ha₀).comp eW.toMonoidHom = eG.toMonoidHom := by
      apply FreeGroup.ext_hom
      intro b
      change FundamentalGroup.mapOfEq a.hom ha₀ (eW (FreeGroup.of b)) = eG (FreeGroup.of b)
      rw [bouquetFundamentalGroupEquiv_of, FundamentalGroup.mapOfEq_apply]
      apply End.ext
      let eB : W.nonDegenerate 1 := ⟨bouquetLoopSimplex B b, bouquetLoopSimplex_mem_nonDegenerate B b⟩
      have hpath : ((realizedEdgePath (bouquetLoop B b)).map a.hom.continuous).cast ha₀.symm ha₀.symm =
          Quot.out (eG (FreeGroup.of b)).asHom := by
        ext t
        have heval := graphMapOfEdgePaths_edge hW1 (fun _ ↦ x₀)
          (fun e ↦ Quot.out (eG (FreeGroup.of (bouquetNonDegenerateOneEquiv B e))).asHom) eB t
        have hloop : realizedEdgePath (bouquetLoop B b) t = realizedEdgePath (SSet.Edge.mk' eB.1) t := by
          rw [realizedEdgePath_apply, realizedEdgePath_apply]
          rfl
        change a (realizedEdgePath (bouquetLoop B b) t) = _
        rw [hloop, heval]
        rfl
      change Path.Homotopic.Quotient.mk
        (((realizedEdgePath (bouquetLoop B b)).map a.hom.continuous).cast ha₀.symm ha₀.symm) =
        (eG (FreeGroup.of b)).asHom
      rw [hpath]
      exact Quotient.out_eq _
    intro β
    have h := DFunLike.congr_fun hEqHom (eW.symm β)
    simpa [aIso] using h
  -- Construct `t : |Y| ⟶ |W|` realizing `aIso⁻¹ ∘ R : π₁(|Y|, y₀) →* π₁(|W|, w₀)`
  let : IsFreeGroupoid Y.FundamentalGroupoid :=
    isFreeGroupoid_fundamentalGroupoid_of_isOneDimensional hY1
  let : CategoryTheory.IsConnected Y.FundamentalGroupoid :=
    isConnected_fundamentalGroupoid_of_subsingleton_piZero hSubY v₀
  let rootY : Quiver.Symmetrify (IsFreeGroupoid.Generators Y.FundamentalGroupoid) :=
    SSet.FundamentalGroupoid.mk v₀
  have : Quiver.RootedConnected rootY :=
    IsFreeGroupoid.generators_connected Y.FundamentalGroupoid (SSet.FundamentalGroupoid.mk v₀)
  let T : _root_.WideSubquiver (Quiver.Symmetrify (IsFreeGroupoid.Generators Y.FundamentalGroupoid)) :=
    Quiver.geodesicSubtree rootY
  let φ : End (SSet.FundamentalGroupoid.mk v₀) →* FundamentalGroup |W| (realizedVertex w₀) :=
    aIso.symm.toMonoidHom.comp (R.comp (realizedFundamentalGroupMulEquiv Y v₀).toMonoidHom)
  let t : |Y| ⟶ |W| :=
    graphMapOfEdgePaths hY1 (fun _ ↦ realizedVertex w₀) fun e ↦
      Quot.out (φ (IsFreeGroupoid.SpanningTree.loopOfHom T
        (SSet.FundamentalGroupoid.homMk (SSet.Edge.mk' e.1)))).asHom
  have htv : ∀ v : Y _⦋0⦌, t (realizedVertex v) = realizedVertex w₀ :=
    fun v ↦ graphMapOfEdgePaths_vertex hY1 _ _ v
  have htMap : ∀ α : FundamentalGroup |Y| y₀,
      FundamentalGroup.mapOfEq t.hom (htv v₀) α = aIso.symm (R α) := by
    let F₁ : Y.FundamentalGroupoid ⥤ SingleObj (FundamentalGroup |W| (realizedVertex w₀)) :=
      IsFreeGroupoid.SpanningTree.functorOfMonoidHom T φ
    have hobjT : ∀ z : Y.FundamentalGroupoid,
        (FundamentalGroupoid.map t.hom).obj ((realizationFundamentalGroupoidFunctor Y).obj z) =
          FundamentalGroupoid.mk (realizedVertex w₀) :=
      fun z ↦ congrArg FundamentalGroupoid.mk (htv z.pt)
    let F₂ : Y.FundamentalGroupoid ⥤ SingleObj (FundamentalGroup |W| (realizedVertex w₀)) :=
      { obj := fun _ ↦ SingleObj.star _
        map := fun {u v} m ↦
          (SingleObj.toEnd _ (End.of
            (eqToHom (hobjT u).symm ≫
              (FundamentalGroupoid.map t.hom).map ((realizationFundamentalGroupoidFunctor Y).map m) ≫
              eqToHom (hobjT v)))).asHom
        map_id := fun u ↦ by
          change (SingleObj.toEnd _ (End.of _)).asHom = 𝟙 (SingleObj.star _)
          rw [(realizationFundamentalGroupoidFunctor Y).map_id,
            (FundamentalGroupoid.map t.hom).map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
          rfl
        map_comp := fun {u v w} m₁ m₂ ↦ by
          change (SingleObj.toEnd _ (End.of _)).asHom =
            (SingleObj.toEnd _ (End.of _)).asHom ≫ (SingleObj.toEnd _ (End.of _)).asHom
          rw [(realizationFundamentalGroupoidFunctor Y).map_comp,
            (FundamentalGroupoid.map t.hom).map_comp]
          have hcomp :
              eqToHom (hobjT u).symm ≫
                ((FundamentalGroupoid.map t.hom).map ((realizationFundamentalGroupoidFunctor Y).map m₁) ≫
                (FundamentalGroupoid.map t.hom).map ((realizationFundamentalGroupoidFunctor Y).map m₂)) ≫
                eqToHom (hobjT w) =
              (eqToHom (hobjT u).symm ≫
                (FundamentalGroupoid.map t.hom).map ((realizationFundamentalGroupoidFunctor Y).map m₁) ≫
                eqToHom (hobjT v)) ≫
              (eqToHom (hobjT v).symm ≫
                (FundamentalGroupoid.map t.hom).map ((realizationFundamentalGroupoidFunctor Y).map m₂) ≫
                eqToHom (hobjT w)) := by
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [hcomp]
          rfl }
    have hF12 : F₁ = F₂ := by
      refine IsFreeGroupoid.ext_functor F₁ F₂ fun u v g ↦ ?_
      let eY : Y.nonDegenerate 1 := ⟨g.1.edge, g.2⟩
      have hEqLoop : IsFreeGroupoid.SpanningTree.loopOfHom T
          (SSet.FundamentalGroupoid.homMk (SSet.Edge.mk' eY.1)) =
          IsFreeGroupoid.SpanningTree.loopOfHom T (SSet.FundamentalGroupoid.homMk g.1) := by
        have hEdge : ∀ {a b : Y _⦋0⦌} (e : Y.Edge a b),
            IsFreeGroupoid.SpanningTree.loopOfHom T
              (SSet.FundamentalGroupoid.homMk (SSet.Edge.mk' e.edge)) =
            IsFreeGroupoid.SpanningTree.loopOfHom T (SSet.FundamentalGroupoid.homMk e) := by
          rintro _ _ ⟨edge, rfl, rfl⟩
          rfl
        exact hEdge g.1
      have h1 : F₁.map (IsFreeGroupoid.of g) =
          (SingleObj.toEnd _ (φ (IsFreeGroupoid.SpanningTree.loopOfHom T
            (SSet.FundamentalGroupoid.homMk g.1)))).asHom := rfl
      have h2 : F₂.map (IsFreeGroupoid.of g) =
          (SingleObj.toEnd _ (φ (IsFreeGroupoid.SpanningTree.loopOfHom T
            (SSet.FundamentalGroupoid.homMk g.1)))).asHom := by
        change (SingleObj.toEnd _ (End.of _)).asHom = _
        congr 1
        congr 1
        apply End.ext
        let u' : Y.FundamentalGroupoid := u
        let v' : Y.FundamentalGroupoid := v
        let g' : Y.Edge u'.pt v'.pt := g.1
        refine (congrArg
          (fun m ↦ eqToHom (hobjT u').symm ≫ (FundamentalGroupoid.map t.hom).map m ≫ eqToHom (hobjT v'))
          (realizationFundamentalGroupoidFunctor_map_homMk Y g')).trans ?_
        have hcast : ∀ {p q p' q' : |W|} (γ₀ : Path p q) (hp : p' = p) (hq : q' = q),
            eqToHom (congrArg FundamentalGroupoid.mk hp) ≫
              (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ₀) :
                FundamentalGroupoid.mk p ⟶ FundamentalGroupoid.mk q) ≫
              eqToHom (congrArg FundamentalGroupoid.mk hq.symm) =
            FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (γ₀.cast hp hq)) := by
          rintro p q _ _ γ₀ rfl rfl
          simp
        change eqToHom (congrArg FundamentalGroupoid.mk (htv u'.pt).symm) ≫
            (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk ((realizedEdgePath g').map t.hom.continuous)) :
              FundamentalGroupoid.mk _ ⟶ FundamentalGroupoid.mk _) ≫
            eqToHom (congrArg FundamentalGroupoid.mk (htv v'.pt).symm.symm) = _
        rw [hcast ((realizedEdgePath g').map t.hom.continuous) (htv u'.pt).symm (htv v'.pt).symm]
        have hpath : ((realizedEdgePath g').map t.hom.continuous).cast (htv u'.pt).symm (htv v'.pt).symm =
            Quot.out (φ (IsFreeGroupoid.SpanningTree.loopOfHom T
              (SSet.FundamentalGroupoid.homMk (SSet.Edge.mk' eY.1)))).asHom := by
          ext τ
          have heval := graphMapOfEdgePaths_edge hY1 (fun _ ↦ realizedVertex w₀)
            (fun e ↦ Quot.out (φ (IsFreeGroupoid.SpanningTree.loopOfHom T
              (SSet.FundamentalGroupoid.homMk (SSet.Edge.mk' e.1)))).asHom) eY τ
          have hge : realizedEdgePath g' τ = realizedEdgePath (SSet.Edge.mk' eY.1) τ := by
            rw [realizedEdgePath_apply, realizedEdgePath_apply]
            rfl
          change t (realizedEdgePath g' τ) = _
          rw [hge, heval]
        rw [hpath, hEqLoop]
        exact Quotient.out_eq _
      exact h1.trans h2.symm
    intro α
    obtain ⟨m, rfl⟩ := (realizedFundamentalGroupMulEquiv Y v₀).surjective α
    have hEqm := congrArg (fun K : Y.FundamentalGroupoid ⥤
        SingleObj (FundamentalGroup |W| (realizedVertex w₀)) ↦
      (SingleObj.toEnd _).symm (K.mapEnd (SSet.FundamentalGroupoid.mk v₀) m)) hF12
    have hLHS : (SingleObj.toEnd _).symm (F₁.mapEnd (SSet.FundamentalGroupoid.mk v₀) m) = φ m := by
      change φ (IsFreeGroupoid.SpanningTree.loopOfHom T m.asHom) = φ m
      congr 1
      apply End.ext
      have hloop : ∀ {C : Type u} [Groupoid C] {a : C} (f g : a ⟶ a),
          f = 𝟙 a → f ≫ g ≫ inv f = g := by
        rintro C _ a _ g rfl; simp
      exact hloop _ m.asHom (IsFreeGroupoid.SpanningTree.treeHom_root T)
    have hRHS : (SingleObj.toEnd _).symm (F₂.mapEnd (SSet.FundamentalGroupoid.mk v₀) m) =
        FundamentalGroup.mapOfEq t.hom (htv v₀) (realizedFundamentalGroupMulEquiv Y v₀ m) := by
      rw [realizedFundamentalGroupMulEquiv_apply]
      apply End.ext
      change eqToHom (congrArg FundamentalGroupoid.mk (htv v₀).symm) ≫
          (FundamentalGroupoid.map t.hom).map
            ((realizationFundamentalGroupoidFunctor Y).map m.asHom) ≫
          eqToHom (congrArg FundamentalGroupoid.mk (htv v₀)) =
        (FundamentalGroup.mapOfEq t.hom (htv v₀)
          ((realizationFundamentalGroupoidFunctor Y).mapEnd (SSet.FundamentalGroupoid.mk v₀) m)).asHom
      rfl
    rw [hLHS, hRHS] at hEqm
    exact hEqm.symm
  -- Step A: `r ∼ t ≫ a` on `|Y|`
  have hta_r : (t ≫ a).hom.Homotopic r.hom := by
    have hta0 : (t ≫ a) y₀ = x₀ := by
      change a (t y₀) = x₀
      rw [htv v₀, ha₀]
    let k' : Path (r y₀) ((t ≫ a) y₀) := k.cast rfl hta0
    have hπ₁ : ∀ α : FundamentalGroup |Y| y₀,
        FundamentalGroup.fundamentalGroupMulEquivOfPath k'
          (FundamentalGroup.map r.hom y₀ α) =
        FundamentalGroup.map (t ≫ a).hom y₀ α := by
      intro α
      have h1 : FundamentalGroup.mapOfEq (t ≫ a).hom hta0 α =
          FundamentalGroup.mapOfEq a.hom ha₀ (FundamentalGroup.mapOfEq t.hom (htv v₀) α) := by
        apply End.ext
        have htObj : (FundamentalGroupoid.map t.hom).obj (FundamentalGroupoid.mk y₀) =
            FundamentalGroupoid.mk (realizedVertex w₀) := congrArg FundamentalGroupoid.mk (htv v₀)
        have haObj : (FundamentalGroupoid.map a.hom).obj (FundamentalGroupoid.mk (realizedVertex w₀)) =
            FundamentalGroupoid.mk x₀ := congrArg FundamentalGroupoid.mk ha₀
        have htaObj : (FundamentalGroupoid.map (t ≫ a).hom).obj (FundamentalGroupoid.mk y₀) =
            FundamentalGroupoid.mk x₀ := congrArg FundamentalGroupoid.mk hta0
        have htaComp : (FundamentalGroupoid.map (t ≫ a).hom).map α.asHom =
            (FundamentalGroupoid.map a.hom).map ((FundamentalGroupoid.map t.hom).map α.asHom) :=
          Quotient.inductionOn α.asHom fun q ↦ by
            change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk q) (t ≫ a).hom =
              Path.Homotopic.Quotient.map
                (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk q) t.hom) a.hom
            rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
              ← Path.Homotopic.Quotient.mk_map]
            rfl
        change eqToHom htaObj.symm ≫ (FundamentalGroupoid.map (t ≫ a).hom).map α.asHom ≫ eqToHom htaObj =
          eqToHom haObj.symm ≫ (FundamentalGroupoid.map a.hom).map
            (eqToHom htObj.symm ≫ (FundamentalGroupoid.map t.hom).map α.asHom ≫ eqToHom htObj) ≫
            eqToHom haObj
        rw [htaComp]
        simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans,
          eqToHom_trans_assoc]
        rfl
      have h2 : FundamentalGroup.mapOfEq (t ≫ a).hom hta0 α = R α := by
        rw [h1, htMap α, haMap, MulEquiv.apply_symm_apply]
      apply End.ext
      have h3 := congrArg End.asHom h2
      have h4 : (FundamentalGroup.fundamentalGroupMulEquivOfPath k'
          (FundamentalGroup.map r.hom y₀ α)).asHom =
          eqToHom (congrArg FundamentalGroupoid.mk hta0) ≫ (R α).asHom ≫
            eqToHom (congrArg FundamentalGroupoid.mk hta0.symm) := by
        have hk' : (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk k') :
            (FundamentalGroupoid.mk (r y₀) : FundamentalGroupoid |X.obj|) ⟶
              FundamentalGroupoid.mk ((t ≫ a) y₀)) =
            FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk k) ≫
              eqToHom (congrArg FundamentalGroupoid.mk hta0.symm) := by
          have hcastR : ∀ {p q q' : |X.obj|} (γ₀ : Path p q) (hq : q' = q),
              (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (γ₀.cast rfl hq)) :
                (FundamentalGroupoid.mk p : FundamentalGroupoid |X.obj|) ⟶
                  FundamentalGroupoid.mk q') =
                FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ₀) ≫
                  eqToHom (congrArg FundamentalGroupoid.mk hq.symm) := by
            rintro p q _ γ₀ rfl; simp
          exact hcastR k hta0
        have hcongr : ∀ {u v : FundamentalGroupoid |X.obj|} (f g : u ⟶ v) (m : u ⟶ u),
            f = g → inv f ≫ m ≫ f = inv g ≫ m ≫ g := by
          rintro _ _ f _ m rfl; rfl
        rw [fundamentalGroupMulEquivOfPath_asHom,
          show (R α).asHom =
            inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk k) :
                (FundamentalGroupoid.mk (r y₀) : FundamentalGroupoid |X.obj|) ⟶
                  FundamentalGroupoid.mk x₀) ≫
              (FundamentalGroupoid.map r.hom).map α.asHom ≫
              FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk k) from
            fundamentalGroupMulEquivOfPath_asHom k _]
        have hstep := hcongr (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk k'))
          (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk k) ≫
            eqToHom (congrArg FundamentalGroupoid.mk hta0.symm))
          ((FundamentalGroupoid.map r.hom).map α.asHom) hk'
        refine hstep.trans ?_
        have hInvEq : ∀ {a b : FundamentalGroupoid |X.obj|} (h : a = b),
            inv (eqToHom h) = eqToHom h.symm := by rintro a _ rfl; simp
        simp only [IsIso.inv_comp, hInvEq, Category.assoc]
        congr 1; congr 1
        exact (Category.assoc _ _ _).symm
      rw [h4, ← h3]
      have hObjTA : (FundamentalGroupoid.map (t ≫ a).hom).obj (FundamentalGroupoid.mk y₀) =
          FundamentalGroupoid.mk x₀ := congrArg FundamentalGroupoid.mk hta0
      change eqToHom hObjTA ≫
          (eqToHom hObjTA.symm ≫ (FundamentalGroupoid.map (t ≫ a).hom).map α.asHom ≫ eqToHom hObjTA) ≫
          eqToHom hObjTA.symm =
        (FundamentalGroupoid.map (t ≫ a).hom).map α.asHom
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        eqToHom_trans, Category.comp_id]
    exact (homotopic_of_fundamentalGroup_eq_on_graph hY1 hPCY v₀ r (t ≫ a) k' hπ₁).symm
  -- Step B: `b := s ≫ t : |X| ⟶ |W|` satisfies `b ≫ a ∼ id` and `a ≫ b ∼ id`
  let b : |X.obj| ⟶ |W| := s ≫ t
  have hba : (b ≫ a).hom.Homotopic (ContinuousMap.id |X.obj|) := by
    have h1 : (s ≫ t ≫ a).hom.Homotopic (s ≫ r).hom :=
      hta_r.comp (.refl s.hom)
    exact h1.trans ⟨H⟩
  have hab : (a ≫ b).hom.Homotopic (ContinuousMap.id |W|) := by
    let pW : Path ((a ≫ b) (realizedVertex w₀)) (realizedVertex w₀) :=
      ((γ.symm.map t.hom.continuous).cast (by change t (s (a (realizedVertex w₀))) = t (s x₀); rw [ha₀])
        (htv v₀).symm)
    have hπ₁ : ∀ β : FundamentalGroup |W| (realizedVertex w₀),
        FundamentalGroup.fundamentalGroupMulEquivOfPath pW
          (FundamentalGroup.map (a ≫ b).hom (realizedVertex w₀) β) =
        FundamentalGroup.map (ContinuousMap.id |W|) (realizedVertex w₀) β := by
      intro β
      have hEq1 : FundamentalGroup.fundamentalGroupMulEquivOfPath pW
          (FundamentalGroup.map (a ≫ b).hom (realizedVertex w₀) β) =
          FundamentalGroup.mapOfEq t.hom (htv v₀) (S (FundamentalGroup.mapOfEq a.hom ha₀ β)) := by
        apply End.ext
        have hp1 : (FundamentalGroupoid.mk ((a ≫ b) (realizedVertex w₀)) : FundamentalGroupoid |W|) =
            (FundamentalGroupoid.map t.hom).obj (FundamentalGroupoid.mk (s x₀)) :=
          congrArg FundamentalGroupoid.mk (by
            change t (s (a (realizedVertex w₀))) = t (s x₀); rw [ha₀])
        have hp2 : (FundamentalGroupoid.map t.hom).obj (FundamentalGroupoid.mk y₀) =
            (FundamentalGroupoid.mk (realizedVertex w₀) : FundamentalGroupoid |W|) :=
          congrArg FundamentalGroupoid.mk (htv v₀)
        have hpW : (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk pW) :
            (FundamentalGroupoid.mk ((a ≫ b) (realizedVertex w₀)) : FundamentalGroupoid |W|) ⟶
              FundamentalGroupoid.mk (realizedVertex w₀)) =
            eqToHom hp1 ≫
            (FundamentalGroupoid.map t.hom).map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ.symm)) ≫
            eqToHom hp2 := by
          dsimp only [pW]
          have hcast : ∀ {p q p' q' : |W|} (γ₀ : Path p q) (hp : p' = p) (hq : q' = q),
              (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (γ₀.cast hp hq)) :
                (FundamentalGroupoid.mk p' : FundamentalGroupoid |W|) ⟶
                  FundamentalGroupoid.mk q') =
                eqToHom (congrArg FundamentalGroupoid.mk hp) ≫
                  FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ₀) ≫
                  eqToHom (congrArg FundamentalGroupoid.mk hq.symm) := by
            rintro p q _ _ γ₀ rfl rfl; simp
          exact hcast _ _ _
        have hcongr : ∀ {u v : FundamentalGroupoid |W|} (f g : u ⟶ v) (m : u ⟶ u),
            f = g → inv f ≫ m ≫ f = inv g ≫ m ≫ g := by
          rintro _ _ f _ m rfl; rfl
        have hInvEqW : ∀ {u v : FundamentalGroupoid |W|} (h : u = v),
            inv (eqToHom h) = eqToHom h.symm := by rintro u _ rfl; simp
        rw [fundamentalGroupMulEquivOfPath_asHom]
        have hstep := hcongr (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk pW)) _
          ((FundamentalGroupoid.map (a ≫ b).hom).map β.asHom) hpW
        refine hstep.trans ?_
        rw [IsIso.inv_comp, IsIso.inv_comp, hInvEqW, hInvEqW]
        have habcomp : (FundamentalGroupoid.map (a ≫ b).hom).map β.asHom =
            (FundamentalGroupoid.map t.hom).map
              ((FundamentalGroupoid.map s.hom).map ((FundamentalGroupoid.map a.hom).map β.asHom)) :=
          Quotient.inductionOn β.asHom fun q ↦ by
            change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk q) (a ≫ b).hom =
              Path.Homotopic.Quotient.map
                (Path.Homotopic.Quotient.map
                  (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk q) a.hom) s.hom) t.hom
            rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
              ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
            rfl
        rw [habcomp]
        let sβ : (FundamentalGroupoid.mk (s x₀) : FundamentalGroupoid |Y|) ⟶
            FundamentalGroupoid.mk (s x₀) :=
          (FundamentalGroupoid.map s.hom).map (FundamentalGroup.mapOfEq a.hom ha₀ β).asHom
        have hSapp : (S (FundamentalGroup.mapOfEq a.hom ha₀ β)).asHom =
            inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ.symm) :
                (FundamentalGroupoid.mk (s x₀) : FundamentalGroupoid |Y|) ⟶
                  FundamentalGroupoid.mk y₀) ≫
              sβ ≫
              FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ.symm) :=
          fundamentalGroupMulEquivOfPath_asHom γ.symm _
        have hsβ_eq : (FundamentalGroupoid.map t.hom).map sβ =
            eqToHom hp1.symm ≫
              (FundamentalGroupoid.map t.hom).map
                ((FundamentalGroupoid.map s.hom).map ((FundamentalGroupoid.map a.hom).map β.asHom)) ≫
              eqToHom hp1 := by
          have haObj : (FundamentalGroupoid.map a.hom).obj (FundamentalGroupoid.mk (realizedVertex w₀)) =
              FundamentalGroupoid.mk x₀ := congrArg FundamentalGroupoid.mk ha₀
          change (FundamentalGroupoid.map t.hom).map
              ((FundamentalGroupoid.map s.hom).map
                (eqToHom haObj.symm ≫ (FundamentalGroupoid.map a.hom).map β.asHom ≫ eqToHom haObj)) = _
          simp only [Functor.map_comp, eqToHom_map]
          rfl
        simp only [Category.assoc]
        change eqToHom hp2.symm ≫ inv ((FundamentalGroupoid.map t.hom).map
              (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ.symm))) ≫ eqToHom hp1.symm ≫
            ((FundamentalGroupoid.map t.hom).map
              ((FundamentalGroupoid.map s.hom).map ((FundamentalGroupoid.map a.hom).map β.asHom))) ≫
            eqToHom hp1 ≫ (FundamentalGroupoid.map t.hom).map
              (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ.symm)) ≫ eqToHom hp2 =
          eqToHom hp2.symm ≫
            (FundamentalGroupoid.map t.hom).map (S (FundamentalGroup.mapOfEq a.hom ha₀ β)).asHom ≫
            eqToHom hp2
        rw [hSapp, Functor.map_comp, Functor.map_comp, Functor.map_inv, hsβ_eq]
        simp only [Category.assoc]
        congr 1; congr 1; congr 1
        exact (Category.assoc _ _ _).symm
      rw [hEq1, haMap β, htMap, hRS, MulEquiv.symm_apply_apply]
      apply End.ext
      have hidW : ∀ p : Path.Homotopic.Quotient (realizedVertex w₀) (realizedVertex w₀),
          p = p.map (ContinuousMap.id |W|) :=
        fun p ↦ Quotient.inductionOn p fun q ↦ by
          change Path.Homotopic.Quotient.mk q =
            (Path.Homotopic.Quotient.mk q).map (ContinuousMap.id |W|)
          rw [← Path.Homotopic.Quotient.mk_map]
          rfl
      exact hidW β.asHom
    exact homotopic_of_fundamentalGroup_eq_on_graph hW1 hPCW w₀ (a ≫ b) (𝟙 |W|) pW hπ₁
  exact ⟨B, ⟨{
    toFun := b.hom
    invFun := a.hom
    left_inv := hba
    right_inv := hab }⟩⟩

/-- **HTT Example 7.2.1.4, `(1) ⇔` componentwise bouquet characterization for `n = 1`.**
For any (possibly disconnected) Kan complex `X`, the slice `𝒮/X` has homotopy dimension at most
`1` if and only if every connected component of `|X|` is homotopy equivalent to a simplicial
bouquet of circles `|bouquetSSet B|`. -/
theorem hasHomotopyDimensionLE_slice_spaces_one_iff_forall_bouquet (X : KanCat.{u}) :
    HasHomotopyDimensionLE
        (simplicialOvercategory (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
        (overcategoryVertex (Edge.id (spaces.ofKan X))) (1 : ℕ) ↔
      ∀ c : π₀ X.obj,
        ∃ B : Type u,
          Nonempty (ContinuousMap.HomotopyEquiv
            (toTop.obj (componentSubcomplex (· = c) : SSet.{u}))
            (toTop.obj (bouquetSSet B))) := by
  constructor
  · intro h1 c
    have hc := (hasHomotopyDimensionLE_slice_spaces_iff_forall_component X 1).1 h1 c
    have hSub : Subsingleton (π₀ (kanComponent X c).obj) :=
      (componentSubcomplexComponentsEquiv (X := X.obj) (· = c)).injective.subsingleton
    obtain ⟨v, hv⟩ := π₀.mk_surjective c
    let vC : (kanComponent X c).obj _⦋0⦌ :=
      ⟨v, (mem_componentSubcomplex_obj_zero (· = c) v).2 hv⟩
    exact exists_bouquet_homotopyEquiv_of_hasHomotopyDimensionLE_one_connected
      (kanComponent X c) hSub vC hc
  · intro hB
    refine hasHomotopyDimensionLE_slice_spaces_of_isHomotopyEquivToCWComplex X ?_
    refine isHomotopyEquivToCWComplex_toTop_of_forall_component X.obj 1 fun c ↦ ?_
    obtain ⟨B, ⟨e⟩⟩ := hB c
    exact ⟨toTop.obj (bouquetSSet B), realizationCW (bouquetSSet B),
      bouquetSSet_cwComplex_cells_le_one B, ⟨e⟩⟩

/-- **HTT Example 7.2.1.4, `(1) ⇔ (3)` for `n = 1`.** For any (possibly disconnected) Kan complex
`X`, the slice `𝒮/X` has homotopy dimension at most `1` if and only if `|X|` is homotopy
equivalent to a CW complex of dimension at most `1`. -/
theorem hasHomotopyDimensionLE_slice_spaces_one_iff_isHomotopyEquivToCWComplex (X : KanCat.{u}) :
    HasHomotopyDimensionLE
        (simplicialOvercategory (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
        (overcategoryVertex (Edge.id (spaces.ofKan X))) (1 : ℕ) ↔
      IsHomotopyEquivToCWComplex (toTop.obj X.obj) (1 : ℕ) := by
  refine ⟨fun h1 ↦ ?_, hasHomotopyDimensionLE_slice_spaces_of_isHomotopyEquivToCWComplex X⟩
  have hB := (hasHomotopyDimensionLE_slice_spaces_one_iff_forall_bouquet X).1 h1
  refine isHomotopyEquivToCWComplex_toTop_of_forall_component X.obj 1 fun c ↦ ?_
  obtain ⟨B, ⟨e⟩⟩ := hB c
  exact ⟨toTop.obj (bouquetSSet B), realizationCW (bouquetSSet B),
    bouquetSSet_cwComplex_cells_le_one B, ⟨e⟩⟩

/-- **HTT Example 7.2.1.4, `(2) ⇔ (3)` for `n = 1`.** For every (possibly disconnected) simplicial
set `X`, `|X|` is a homotopy retract of a `1`-dimensional CW complex if and only if `|X|` is
homotopy equivalent to a `1`-dimensional CW complex. -/
theorem isHomotopyRetractOfCWComplex_one_iff_isHomotopyEquivToCWComplex (X : SSet.{u}) :
    IsHomotopyRetractOfCWComplex (toTop.obj X) (1 : ℕ) ↔
      IsHomotopyEquivToCWComplex (toTop.obj X) (1 : ℕ) := by
  refine ⟨fun h2 ↦ ?_, IsHomotopyEquivToCWComplex.isHomotopyRetractOfCWComplex⟩
  let K : KanCat.{u} := singularKan.obj (toTop.obj X)
  let e : ContinuousMap.HomotopyEquiv (toTop.obj K.obj) (toTop.obj X) :=
    realizedSingularCounitHomotopyEquiv X
  have h2K : IsHomotopyRetractOfCWComplex (toTop.obj K.obj) (1 : ℕ) := h2.congr e.symm
  have h1K := (hasHomotopyDimensionLE_slice_spaces_iff K 1).2 h2K
  have h3K := (hasHomotopyDimensionLE_slice_spaces_one_iff_isHomotopyEquivToCWComplex K).1 h1K
  exact h3K.congr e

end

end HigherToposTheory
