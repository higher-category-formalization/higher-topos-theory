module

import HigherToposTheory.Chapter5.FlatModulesLiteralInd
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Witnesses for HTT Example 5.4.2.3 (Literal Book `Ind` and `IsCompactObject`)

1. **Commutative product ring `ℤ × ℤ`**: `nerve (FlatModuleCat (ℤ × ℤ))` is literally
   `ℵ₀`-accessible (`IsIndKappaAccessible`), and `firstFactorFlat ℤ ℤ` (`ℤ × {0}`) is a
   native Book compact object (`IsCompactObject`) in `nerve (FlatModuleCat (ℤ × ℤ))` and in
   `indObjects (nerve (FiniteFreeSkeleton (ℤ × ℤ))) ℵ₀`, yet is not free and not equivalent
   in the homotopy category to any printed Yoneda vertex `j(n)`.
2. **Strictly noncommutative ring `Matrix (Fin 2) (Fin 2) ℤ × ℤ`**: witnesses the general-ring
   (`Ring R`, noncommutative) scope of the literal Book equivalence and non-free compact object.
3. **Negative control (`ℚ` over `ℤ`)**: `ℚ` is a flat `ℤ`-module, giving a vertex of
   `nerve (FlatModuleCat ℤ)`, yet `¬ IsCompactObject (nerveVertex ratFlat)`.
4. **Moving-map regression over `ℤ`**: multiplication by `2` and multiplication by `3` on the
   rank-1 free generator `Fin 1 →₀ ℤ` map to distinct endomorphisms in the homotopy category
   of `indObjects (nerve (FiniteFreeSkeleton ℤ)) ℵ₀`.
-/

open CategoryTheory Opposite SSet
open HigherToposTheory
open HigherToposTheory.FlatModuleIndCompletion
open HigherToposTheory.FlatModulesLiteralInd
open scoped Simplicial

namespace HigherToposTheory.Examples.FlatModulesLiteralInd

/-! ### 1. Commutative `ℤ × ℤ`: literal accessibility and compact non-free witness -/

theorem zProdZ_isIndAccessible :
    IsIndAccessible.{0} (nerve (FlatModuleCat.{0} (ℤ × ℤ))) :=
  isIndAccessible_nerve_flatModuleCat (ℤ × ℤ)

theorem zProdZ_firstFactor_compact_not_free :
    IsCompactObject.{1, 0} (nerveVertex (firstFactorFlat ℤ ℤ)) ∧
    ∃ x : (indObjects (nerve (FiniteFreeSkeleton (ℤ × ℤ)))
        Cardinal.aleph0.{1} : SSet.{1}) _⦋0⦌,
      IsCompactObject.{1, 0} x ∧
      ¬ Module.Free (ℤ × ℤ)
        (nerveEquiv ((indNerveFiniteFreeToNerveFlat (ℤ × ℤ)).app (op ⦋0⦌) x)).obj ∧
      ∀ n : FiniteFreeSkeleton (ℤ × ℤ),
        IsEmpty (HomotopyCategory.mk x ≅
          HomotopyCategory.mk (printedIndYonedaVertex
            (C := nerve (FiniteFreeSkeleton (ℤ × ℤ)))
            Cardinal.isRegular_aleph0.{1} (nerveVertex n))) := by
  obtain ⟨x, hx, _, hnf, hny⟩ := exists_compact_indNerveFiniteFree_not_yoneda ℤ ℤ
  exact ⟨firstFactorFlat_isCompactObject_nerve ℤ ℤ, x, hx, hnf, hny⟩

/-! ### 2. Strictly noncommutative ring `Matrix (Fin 2) (Fin 2) ℤ × ℤ` -/

private abbrev Mat2Z : Type := Matrix (Fin 2) (Fin 2) ℤ

private theorem mat2Z_noncommutative : ∃ x y : Mat2Z × ℤ, x * y ≠ y * x := by
  let e01 : Mat2Z := Matrix.of ![![0, 1], ![0, 0]]
  let e11 : Mat2Z := Matrix.of ![![0, 0], ![0, 1]]
  refine ⟨(e01, 0), (e11, 0), fun h ↦ ?_⟩
  have h01 := congrArg (fun p : Mat2Z × ℤ ↦ p.1 0 1) h
  simp [e01, e11, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem mat2Z_firstFactor_compact_not_free :
    (∃ x y : Mat2Z × ℤ, x * y ≠ y * x) ∧
    IsCompactObject.{1, 0} (nerveVertex (firstFactorFlat Mat2Z ℤ)) ∧
    ∃ x : (indObjects (nerve (FiniteFreeSkeleton (Mat2Z × ℤ)))
        Cardinal.aleph0.{1} : SSet.{1}) _⦋0⦌,
      IsCompactObject.{1, 0} x ∧
      ¬ Module.Free (Mat2Z × ℤ)
        (nerveEquiv ((indNerveFiniteFreeToNerveFlat (Mat2Z × ℤ)).app (op ⦋0⦌) x)).obj ∧
      ∀ n : FiniteFreeSkeleton (Mat2Z × ℤ),
        IsEmpty (HomotopyCategory.mk x ≅
          HomotopyCategory.mk (printedIndYonedaVertex
            (C := nerve (FiniteFreeSkeleton (Mat2Z × ℤ)))
            Cardinal.isRegular_aleph0.{1} (nerveVertex n))) := by
  obtain ⟨x, hx, _, hnf, hny⟩ := exists_compact_indNerveFiniteFree_not_yoneda Mat2Z ℤ
  exact ⟨mat2Z_noncommutative, firstFactorFlat_isCompactObject_nerve Mat2Z ℤ, x, hx, hnf, hny⟩

/-! ### 3. Negative control: `ℚ` is flat over `ℤ` yet not natively compact -/

private theorem rat_mul_den_eq_num (q : ℚ) : q * (q.den : ℚ) = (q.num : ℚ) := by
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  calc
    q * (q.den : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by rw [Rat.num_div_den]
    _ = (q.num : ℚ) := div_mul_cancel₀ _ hden_ne

private theorem rat_isFlat : IsFlatModule ℤ ℚ := by
  rw [isFlatModule_iff_trivialRelation ℤ ℚ]
  intro l r x hrx
  let d : ℕ := ∏ i : Fin l, (x i).den
  have hd_ne : (d : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ ↦ (x i).den_nz)
  have hdvd (i : Fin l) : (x i).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let a : Fin l → Fin 1 → ℤ := fun i _ ↦ (x i).num * ((d / (x i).den : ℕ) : ℤ)
  let y : Fin 1 → ℚ := fun _ ↦ (1 : ℚ) / (d : ℚ)
  have ha_cast (i : Fin l) : (a i 0 : ℚ) = (d : ℚ) * x i := by
    have hmul : ((x i).den : ℚ) * ((d / (x i).den : ℕ) : ℚ) = (d : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' (hdvd i)
    calc
      (a i 0 : ℚ) = ((x i).num : ℚ) * ((d / (x i).den : ℕ) : ℚ) := by
        simp only [a, Int.cast_mul, Int.cast_natCast]
      _ = (x i * ((x i).den : ℚ)) * ((d / (x i).den : ℕ) : ℚ) := by rw [rat_mul_den_eq_num]
      _ = (((x i).den : ℚ) * ((d / (x i).den : ℕ) : ℚ)) * x i := by ring
      _ = (d : ℚ) * x i := by rw [hmul]
  refine ⟨1, a, y, ?_, ?_⟩
  · intro i
    simp only [Fin.sum_univ_one, zsmul_eq_mul, y]
    rw [ha_cast i]
    field_simp [hd_ne]
  · intro j
    fin_cases j
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hsum : ∑ i : Fin l, (r i : ℚ) * (a i 0 : ℚ) =
        (d : ℚ) * ∑ i : Fin l, (r i : ℚ) * x i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ha_cast i]
      ring
    rw [hsum]
    have hrx' : ∑ i : Fin l, (r i : ℚ) * x i = 0 := by
      simpa [zsmul_eq_mul] using hrx
    rw [hrx', mul_zero]

private noncomputable def ratFlat : FlatModuleCat.{0} ℤ :=
  ⟨ModuleCat.of ℤ ℚ, rat_isFlat⟩

private theorem rat_not_finite : ¬ Module.Finite ℤ ℚ := by
  intro hfin
  obtain ⟨s, hs⟩ := hfin.fg_top
  let d : ℕ := ∏ q ∈ s, q.den
  have hd_ne : (d : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun q _ ↦ q.den_nz)
  have hmem : ∀ x ∈ Submodule.span ℤ (s : Set ℚ), ∃ m : ℤ, (d : ℚ) * x = m := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem q hq =>
        have hq' : q ∈ s := hq
        have hdvd : q.den ∣ d := Finset.dvd_prod_of_mem _ hq'
        refine ⟨q.num * ((d / q.den : ℕ) : ℤ), ?_⟩
        have hmul : (q.den : ℚ) * ((d / q.den : ℕ) : ℚ) = (d : ℚ) := by
          exact_mod_cast Nat.mul_div_cancel' hdvd
        calc
          (d : ℚ) * q = ((q.den : ℚ) * ((d / q.den : ℕ) : ℚ)) * q := by rw [hmul]
          _ = (q * (q.den : ℚ)) * ((d / q.den : ℕ) : ℚ) := by ring
          _ = (q.num : ℚ) * ((d / q.den : ℕ) : ℚ) := by rw [rat_mul_den_eq_num]
          _ = ((q.num * ((d / q.den : ℕ) : ℤ) : ℤ) : ℚ) := by push_cast; rfl
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
        obtain ⟨mx, hmx⟩ := hx
        obtain ⟨my, hmy⟩ := hy
        exact ⟨mx + my, by rw [mul_add, hmx, hmy]; push_cast; rfl⟩
    | smul c x _ hx =>
        obtain ⟨mx, hmx⟩ := hx
        refine ⟨c * mx, ?_⟩
        calc
          (d : ℚ) * (c • x) = (c : ℚ) * ((d : ℚ) * x) := by rw [zsmul_eq_mul]; ring
          _ = (c : ℚ) * (mx : ℚ) := by rw [hmx]
          _ = ((c * mx : ℤ) : ℚ) := by push_cast; rfl
  have hhalf : ((1 : ℚ) / (2 * (d : ℚ))) ∈ Submodule.span ℤ (s : Set ℚ) := by
    rw [hs]
    trivial
  obtain ⟨m, hm⟩ := hmem _ hhalf
  have h2m : (2 * m : ℤ) = 1 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hmul : (2 : ℚ) * ((d : ℚ) * ((1 : ℚ) / (2 * (d : ℚ)))) = 1 := by
      field_simp [hd_ne]
    rw [← hm, hmul]
  omega

theorem rat_not_isCompactObject_nerve :
    ¬ IsCompactObject.{1, 0} (nerveVertex ratFlat) := by
  intro hcompact
  exact rat_not_finite ((isCompactObject_nerve_flatModuleCat_iff ℤ ratFlat).1 hcompact).1

/-! ### 4. Moving-map regression: distinct endomorphisms on the rank-1 generator -/

private noncomputable def scaleRankOne (k : ℤ) :
    freeFinFlat ℤ 1 ⟶ freeFinFlat ℤ 1 :=
  ObjectProperty.homMk (ModuleCat.ofHom (k • LinearMap.id))

theorem scaleRankOne_distinct_in_ind :
    (homotopyCategoryIndNerveFiniteFreeEquivalence ℤ).inverse.map (scaleRankOne 2) ≠
      (homotopyCategoryIndNerveFiniteFreeEquivalence ℤ).inverse.map (scaleRankOne 3) := by
  intro h
  have hEq : scaleRankOne 2 = scaleRankOne 3 :=
    (homotopyCategoryIndNerveFiniteFreeEquivalence ℤ).inverse.map_injective h
  have hEval := congrArg (fun f : freeFinFlat ℤ 1 ⟶ freeFinFlat ℤ 1 ↦
    ((flatInclusion ℤ).map f).hom (Finsupp.single (0 : Fin 1) (1 : ℤ))) hEq
  have h0 : ((2 : ℤ) • Finsupp.single (0 : Fin 1) (1 : ℤ)) 0 =
      ((3 : ℤ) • Finsupp.single (0 : Fin 1) (1 : ℤ)) 0 :=
    congrArg (fun v : Fin 1 →₀ ℤ ↦ v 0) hEval
  simp at h0

end HigherToposTheory.Examples.FlatModulesLiteralInd
