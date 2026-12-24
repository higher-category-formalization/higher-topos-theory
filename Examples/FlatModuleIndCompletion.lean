module

import HigherToposTheory.Chapter5.FlatModuleIndCompletion
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Witnesses for HTT Example 5.4.2.3 (Flat modules as Ind of finite free modules)

1. Over `ℤ × ℤ`, the first factor `ℤ × {0}` is flat (matching Mathlib's `Module.Flat`),
   compact in `FlatModuleCat (ℤ × ℤ)`, finitely generated projective, yet not free and not
   in the essential image of `finiteFreeToFlat (ℤ × ℤ)`.
2. Over the noncommutative ring `Matrix (Fin 2) (Fin 2) ℤ × ℤ`, the first factor is likewise
   compact in `FlatModuleCat` yet not free, witnessing the general-ring (`Ring R`) scope.
3. Over `ℤ`, `ℚ` is flat (`IsFlatModule ℤ ℚ`) yet not compact (`¬ IsFinitelyPresentable`),
   and `ZMod 2` is not flat (`¬ IsFlatModule ℤ (ZMod 2)`).
4. Tracking concrete morphisms `ℤ → ℚ` through `flatModuleIndEquivalence ℤ` via
   `flatModuleIndCompInclusion ℤ` distinguishes distinct scalar maps.
-/

open CategoryTheory Opposite Presheaf

namespace HigherToposTheory.Examples.FlatModuleIndCompletion

open HigherToposTheory.FlatModuleIndCompletion

/-! ### 1. Compact non-free projective witness over `ℤ × ℤ` -/

example : IsFinitelyPresentable.{0} (firstFactorFlat ℤ ℤ) :=
  firstFactorFlat_isFinitelyPresentable ℤ ℤ

example : Module.Flat (ℤ × ℤ) (firstFactorSubmodule ℤ ℤ) :=
  (isFlatModule_iff_moduleFlat (firstFactorSubmodule ℤ ℤ)).1 (firstFactor_isFlat ℤ ℤ)

example : ¬ Module.Free (ℤ × ℤ) (firstFactorSubmodule ℤ ℤ) :=
  firstFactor_not_free ℤ ℤ

example : ¬ (finiteFreeToFlat (ℤ × ℤ)).essImage (firstFactorFlat ℤ ℤ) :=
  firstFactorFlat_not_mem_essImage_finiteFree ℤ ℤ

/-! ### 2. Strictly noncommutative ring witness: `Matrix (Fin 2) (Fin 2) ℤ × ℤ` -/

private abbrev Mat2Z : Type := Matrix (Fin 2) (Fin 2) ℤ

private theorem mat2Z_noncommutative : ∃ x y : Mat2Z × ℤ, x * y ≠ y * x := by
  let e01 : Mat2Z := Matrix.of ![![0, 1], ![0, 0]]
  let e11 : Mat2Z := Matrix.of ![![0, 0], ![0, 1]]
  refine ⟨(e01, 0), (e11, 0), fun h ↦ ?_⟩
  have h01 := congrArg (fun p : Mat2Z × ℤ ↦ p.1 0 1) h
  simp [e01, e11, Matrix.mul_apply, Fin.sum_univ_two] at h01

example : IsFinitelyPresentable.{0} (firstFactorFlat Mat2Z ℤ) ∧
    ¬ Module.Free (Mat2Z × ℤ) (firstFactorSubmodule Mat2Z ℤ) ∧
    ¬ (finiteFreeToFlat (Mat2Z × ℤ)).essImage (firstFactorFlat Mat2Z ℤ) :=
  ⟨firstFactorFlat_isFinitelyPresentable Mat2Z ℤ,
   firstFactor_not_free Mat2Z ℤ,
   firstFactorFlat_not_mem_essImage_finiteFree Mat2Z ℤ⟩

/-! ### 3. Non-compact flat module witness (`ℚ` over `ℤ`) and non-flat witness (`ZMod 2` over `ℤ`) -/

private theorem rat_mul_den_eq_num (q : ℚ) : q * (q.den : ℚ) = (q.num : ℚ) := by
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  calc
    q * (q.den : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by
      rw [Rat.num_div_den]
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
      _ = (x i * ((x i).den : ℚ)) * ((d / (x i).den : ℕ) : ℚ) := by
        rw [rat_mul_den_eq_num]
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

example : ¬ IsFinitelyPresentable.{0} ratFlat := by
  intro hcompact
  exact rat_not_finite ((isFinitelyPresentable_flatModuleCat_iff ℤ ratFlat).1 hcompact).1

example : ¬ IsFlatModule ℤ (ZMod 2) := by
  intro hflat
  rw [isFlatModule_iff_trivialRelation ℤ (ZMod 2)] at hflat
  have hrel : ∑ _ : Fin 1, (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
  obtain ⟨k, a, y, hay, ha⟩ := hflat hrel
  have ha0 (j : Fin k) : a 0 j = 0 := by
    have hj := ha j
    simp only [Fin.sum_univ_one] at hj
    omega
  have h1 : (1 : ZMod 2) = 0 := by
    have h0 := hay 0
    dsimp only at h0
    rw [h0]
    simp [ha0]
  exact one_ne_zero h1

/-! ### 4. Tracking distinct morphisms through `flatModuleIndEquivalence` -/

private noncomputable def generatorMap (q : ℚ) : freeFinFlat ℤ 1 ⟶ ratFlat :=
  ObjectProperty.homMk (ModuleCat.ofHom (Finsupp.linearCombination ℤ (fun _ : Fin 1 ↦ q)))

private noncomputable def readGenerator
    (g : (flatModuleIndEquivalence ℤ).functor.obj (freeFinFlat ℤ 1) ⟶
      (flatModuleIndEquivalence ℤ).functor.obj ratFlat) : ℚ :=
  let e := flatModuleIndCompInclusion ℤ
  let v := (e.inv.app (freeFinFlat ℤ 1)).app (op (freeFinObj ℤ 1)) (𝟙 (freeFinFlat ℤ 1))
  let w := ((Ind.inclusion (FiniteFreeModuleCat.{0} ℤ)).map g).app (op (freeFinObj ℤ 1)) v
  let f : freeFinFlat ℤ 1 ⟶ ratFlat := (e.hom.app ratFlat).app (op (freeFinObj ℤ 1)) w
  ((flatInclusion ℤ).map f).hom (Finsupp.single (0 : Fin 1) (1 : ℤ))

private theorem readGenerator_map (q : ℚ) :
    readGenerator ((flatModuleIndEquivalence ℤ).functor.map (generatorMap q)) = q := by
  let e := flatModuleIndCompInclusion ℤ
  let v := (e.inv.app (freeFinFlat ℤ 1)).app (op (freeFinObj ℤ 1)) (𝟙 (freeFinFlat ℤ 1))
  have hp : (e.hom.app (freeFinFlat ℤ 1)).app (op (freeFinObj ℤ 1)) v = 𝟙 (freeFinFlat ℤ 1) := by
    change ((e.inv.app (freeFinFlat ℤ 1) ≫ e.hom.app (freeFinFlat ℤ 1)).app (op (freeFinObj ℤ 1)))
      (𝟙 (freeFinFlat ℤ 1)) = _
    have he : e.inv.app (freeFinFlat ℤ 1) ≫ e.hom.app (freeFinFlat ℤ 1) = 𝟙 _ :=
      (e.app (freeFinFlat ℤ 1)).inv_hom_id
    rw [he]
    rfl
  have h := congrArg (fun η ↦ η.app (op (freeFinObj ℤ 1)) v) (e.hom.naturality (generatorMap q))
  change (e.hom.app ratFlat).app (op (freeFinObj ℤ 1))
      (((Ind.inclusion (FiniteFreeModuleCat.{0} ℤ)).map
        ((flatModuleIndEquivalence ℤ).functor.map (generatorMap q))).app (op (freeFinObj ℤ 1)) v) =
    ((restrictedYoneda (finiteFreeToFlat ℤ)).map (generatorMap q)).app (op (freeFinObj ℤ 1))
      ((e.hom.app (freeFinFlat ℤ 1)).app (op (freeFinObj ℤ 1)) v) at h
  rw [hp] at h
  have hh := congrArg (fun f : freeFinFlat ℤ 1 ⟶ ratFlat ↦
    ((flatInclusion ℤ).map f).hom (Finsupp.single (0 : Fin 1) (1 : ℤ))) h
  refine hh.trans ?_
  change Finsupp.linearCombination ℤ (fun _ : Fin 1 ↦ q) (Finsupp.single (0 : Fin 1) (1 : ℤ)) = q
  simp

example :
    (flatModuleIndEquivalence ℤ).functor.map (generatorMap 2) ≠
      (flatModuleIndEquivalence ℤ).functor.map (generatorMap 3) := by
  intro h
  have he := congrArg readGenerator h
  rw [readGenerator_map, readGenerator_map] at he
  norm_num at he

end HigherToposTheory.Examples.FlatModuleIndCompletion
