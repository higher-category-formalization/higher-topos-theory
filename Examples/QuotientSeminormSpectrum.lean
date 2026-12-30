module

import HigherToposTheory.Chapter7.QuotientSeminormSpectrum
import Mathlib.Algebra.Field.ZMod

/-!
# Concrete quotient-seminorm spectra

The first projection of the product of two trivially valued fields selects one
of the two points of the actual product spectrum. The next witness uses a
submultiplicative control on `ℤ × ℤ` whose infimum on each fiber of the first
projection is finite but never attained. Its quotient spectrum still has an
actual point, and the homeomorphism recovers its evaluation on representatives. Finally, reduction from
`ZMod 4` to `ZMod 2` realizes an entire nonempty spectrum with a nonzero nilpotent
in the kernel.

Adapted from Yonoha's released and independently replayed Lean handoffs on
[Hub #3750](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3750#issuecomment-7975971181)
and [the nonattainment witness](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3750#issuecomment-7981855272).
-/

open HigherToposTheory HigherToposTheory.BoundedSpectrum Set Topology

namespace HigherToposTheory.BoundedSpectrum.QuotientExamples

section Projection

variable {K : Type*} [Ring K] {v : K → ℝ} (l : Laws (RingHom.id K) v v)

private def baseControl : Control K where
  value := v
  nonneg := l.nonneg
  mul_le a b := (l.mul a b).le

private theorem fstQuotient : QuotientControl (RingHom.fst K K) (productControl l) (baseControl l) where
  contract a := le_max_left _ _
  approx b ε hε := ⟨(b, 0), rfl, by
    change max (v b) (v 0) < v b + ε
    rw [l.zero, max_eq_left (l.nonneg b)]
    exact lt_add_of_pos_right _ hε⟩

/-- In the actual two-point product spectrum, the locus vanishing on the first projection's kernel
consists of the left point alone. -/
private theorem fst_kernel_locus :
    kernelLocus (RingHom.fst K K) (diagonal K) v (productControl l) = {leftPoint l} := by
  ext q
  constructor
  · intro hq
    rcases product_dichotomy l q with h | h
    · exact h
    · subst q
      have eq := hq (0, 1) (by rfl)
      change v 1 = 0 at eq
      exact False.elim (one_ne_zero (l.one.symm.trans eq))
  · intro hq
    change q = leftPoint l at hq
    subst q
    intro a ha
    change v a.1 = 0
    change a.1 = 0 at ha
    rw [ha, l.zero]

private def basePoint : Points (RingHom.id K) v (baseControl l) :=
  ⟨v, l, (bounded_iff_dominated l _).2 fun _ => le_rfl⟩

/-- The quotient of the product by the kernel of its first projection is realized by the actual
homeomorphism, and pulls the base point to the left point rather than the right point. -/
example :
    let l := trivialLaws ℚ
    let e := quotientHomeo (ι := diagonal ℚ) (j := RingHom.id ℚ)
      (f := RingHom.fst ℚ ℚ) rfl (fstQuotient l)
    (e (basePoint l)).val = leftPoint l ∧ (e (basePoint l)).val ≠ rightPoint l := by
  intro l e
  have he : (e (basePoint l)).val = leftPoint l := by
    let a : ProductPoints l := (e (basePoint l)).val
    have h : a ∈ kernelLocus (RingHom.fst ℚ ℚ) (diagonal ℚ) _ (productControl l) :=
      (e (basePoint l)).property
    rw [fst_kernel_locus l] at h
    exact h
  exact ⟨he, fun h => left_ne_right l (he.symm.trans h)⟩

end Projection

namespace Nonattained

noncomputable section

private def weight (z : ℤ) : ℝ := 1 / ((z.natAbs : ℝ) + 1)
private theorem weight_pos (z : ℤ) : 0 < weight z := by
  apply one_div_pos.mpr
  exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one

private theorem weight_le (z : ℤ) : weight z ≤ 1 := by
  apply (div_le_iff₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)).mpr
  simp

/-- A submultiplicative control, not a normalized Banach norm. -/
private def N : Control (ℤ × ℤ) where
  value a := 2 + weight a.2
  nonneg a := add_nonneg (by norm_num) (weight_pos _).le
  mul_le a b := by
    have a2 : (2 : ℝ) ≤ 2 + weight a.2 := le_add_of_nonneg_right (weight_pos _).le
    have b2 : (2 : ℝ) ≤ 2 + weight b.2 := le_add_of_nonneg_right (weight_pos _).le
    calc
      _ ≤ (2 : ℝ) + 1 := add_le_add_right (weight_le _) _
      _ ≤ 2 * 2 := by norm_num
      _ ≤ _ := mul_le_mul a2 b2 (by norm_num) (le_trans (by norm_num : (0 : ℝ) ≤ 2) a2)

private def two : Control ℤ where
  value _ := 2
  nonneg _ := by norm_num
  mul_le _ _ := by norm_num

private abbrev f := RingHom.fst ℤ ℤ

private theorem surj : Function.Surjective f := fun b => ⟨(b, 0), rfl⟩

private theorem approx : QuotientControl f N two where
  contract a := le_add_of_nonneg_right (weight_pos _).le
  approx b ε hε := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨(b, n), rfl, ?_⟩
    change (2 : ℝ) + weight (n : ℤ) < 2 + ε
    apply add_lt_add_right
    simpa [weight] using hn

/-- The actual representative infimum exists on every fiber and is smaller than the control value
of every representative. Thus no minimum-attaining lift is available to the quotient proof. -/
example (b : ℤ) (a : ℤ × ℤ) (_ha : f a = b) :
    (infControl N f surj).value b = 2 ∧
      (infControl N f surj).value b < N.value a := by
  have he := infControl_unique N f surj two approx b
  refine ⟨he, ?_⟩
  rw [he]
  exact lt_add_of_pos_right 2 (weight_pos a.2)

private abbrev c := Int.castRingHom ℚ

private def v (z : ℤ) : ℝ := trivialValue ℚ (c z)

private theorem integral_laws : Laws (f.comp (diagonal ℤ)) v v := by
  let l := trivialLaws ℚ
  refine ⟨fun a => l.nonneg _, ?_, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  · simpa only [v, map_zero] using l.zero
  · simpa only [v, map_one] using l.one
  · intro x y
    simpa only [v, map_mul] using l.mul (c x) (c y)
  · intro x
    simpa only [v, map_neg] using l.neg (c x)
  · intro x y
    simpa only [v, map_add] using l.ultra (c x) (c y)

private def q : Points (f.comp (diagonal ℤ)) v (infControl N f surj) := by
  refine ⟨v, integral_laws, (bounded_iff_dominated integral_laws _).2 ?_⟩
  intro a
  rw [infControl_unique N f surj two approx a]
  change (if c a = 0 then (0 : ℝ) else 1) ≤ 2
  split <;> norm_num

/-- The homeomorphism still realizes an actual nonempty quotient-spectrum point on the control
with no minimizing lifts. Its pullback has different values on `(1,t)` and `(0,t)`. -/
example (t : ℤ) :
    (infQuotientHomeo N f surj (diagonal ℤ) v q).val.val (1, t) = 1 ∧
      (infQuotientHomeo N f surj (diagonal ℤ) v q).val.val (0, t) = 0 := by
  rw [infQuotientHomeo_apply, infQuotientHomeo_apply]
  change trivialValue ℚ (c 1) = 1 ∧ trivialValue ℚ (c 0) = 0
  simp [trivialValue]

end

end Nonattained

namespace NilpotentKernel

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def f : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) (ZMod 2)

private theorem surj : Function.Surjective f := ZMod.castHom_surjective (by decide)

private theorem square_zero : ∀ a : ZMod 4, f a = 0 → a ^ 2 = 0 := by decide

private theorem nil_kernel : ∀ a : ZMod 4, f a = 0 → IsNilpotent a :=
  fun a ha => ⟨2, square_zero a ha⟩

private def c (A : Type*) [Ring A] : Control A where
  value _ := 1
  nonneg _ := zero_le_one
  mul_le _ _ := by simp

private def v (a : ZMod 4) : ℝ := trivialValue (ZMod 2) (f a)

private theorem ll : Laws f v (trivialValue (ZMod 2)) :=
  ⟨(trivialLaws (ZMod 2)).nonneg,
    (trivialLaws (ZMod 2)).zero,
    (trivialLaws (ZMod 2)).one,
    (trivialLaws (ZMod 2)).mul,
    (trivialLaws (ZMod 2)).neg,
    (trivialLaws (ZMod 2)).ultra,
    fun _ => rfl⟩

private theorem qc : QuotientControl f (c (ZMod 4)) (c (ZMod 2)) where
  contract _ := le_rfl
  approx b ε hε := by
    obtain ⟨a, ha⟩ := surj b
    exact ⟨a, ha, lt_add_of_pos_right 1 hε⟩

private def q : Points f v (c (ZMod 2)) :=
  ⟨trivialValue (ZMod 2), ll,
    (bounded_iff_dominated ll _).2 (by
      intro a
      change (if a = 0 then (0 : ℝ) else 1) ≤ 1
      split <;> norm_num)⟩

/-- For the reduction map `ZMod 4 → ZMod 2`, the actual quotient spectrum pulls back to a
nonempty closed subspace which is the entire source spectrum; its point kills the nonzero
nilpotent element 2. -/
example :
    kernelLocus f (RingHom.id (ZMod 4)) v (c (ZMod 4)) = univ ∧
      (2 : ZMod 4) ≠ 0 ∧
      (quotientHomeo (ι := RingHom.id (ZMod 4)) (j := f) (by simp) qc q).val.val (2 : ZMod 4) = 0 := by
  refine ⟨kernelLocus_eq_univ_of_nil nil_kernel, by decide, ?_⟩
  rw [quotientHomeo_apply]
  change trivialValue (ZMod 2) (f 2) = 0
  have h : f 2 = 0 := by decide
  rw [h, (trivialLaws (ZMod 2)).zero]

end NilpotentKernel

end HigherToposTheory.BoundedSpectrum.QuotientExamples
