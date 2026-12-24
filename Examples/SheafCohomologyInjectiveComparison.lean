module

import HigherToposTheory.Chapter7.SheafCohomologyInjectiveComparison
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Divisible

/-!
# Witnesses for injective-resolution sheaf cohomology comparison (HTT Remark 7.2.2.17)

This file provides concrete positive and negative witnesses illustrating
`HigherToposTheory.Chapter7.SheafCohomologyInjectiveComparison`:

1. **Positive witness (`ℤ ↪ ℚ ↠ ℚ/ℤ` on the point site `PUnit` and in `AddCommGrpCat`)**:
   Constructs the explicit injective resolution `0 ⟶ ℤ ⟶ ℚ ⟶ ℚ/ℤ ⟶ 0` in `AddCommGrpCat.{0}`
   (using divisibility of `ℚ` and `ℚ/ℤ`), lifts it to `Sheaf (⊥ : GrothendieckTopology PUnit.{1}) AddCommGrpCat.{0}`,
   and computes `H⁰(ℤ) ≅ ℤ` (nontrivial) and `H¹(ℤ) = 0` via the truncated-resolution cokernel
   comparison `sheafCohomologyIsoCokernelOfTruncatedResolution` and `Functor.rightDerived`.
2. **Positive witness (finite two-object poset site `(Fin 2, ⊥)`)**:
   Constructs a non-constant abelian sheaf `ℤ ⟶ ℤ/2ℤ` on `(Fin 2, ⊥)` with nontrivial `H⁰ ≅ ℤ`
   and vanishing `H^{k+1}(I) = 0` on injectives.
3. **Positive witness with nontrivial `H¹` and negative boundary contrast (non-injective
   resolution)**:
   Considers the additive functor `twoTorsionFunctor = Hom(ℤ/2ℤ, -)` on `AddCommGrpCat.{0}`.
   Using the injective resolution `0 ⟶ ℤ ⟶ ℚ ⟶ ℚ/ℤ ⟶ 0`, proves that
   `R¹(twoTorsionFunctor)(ℤ)` is nontrivial (`¬ IsZero`), witnessed by `[1/2] ∈ ℚ/ℤ`. By
   contrast, proves `¬ Injective (AddCommGrpCat.of ℤ)` and shows that the non-injective exact
   resolution `0 ⟶ ℤ ⟶ ℤ ⟶ 0 ⟶ ⋯` yields degree-`1` cohomology `0` under `twoTorsionFunctor`,
   which is not isomorphic to `R¹(twoTorsionFunctor)(ℤ)` — confirming that injectivity of the
   resolving terms is essential in HTT Remark 7.2.2.17.
-/

namespace HigherToposTheory.Examples.SheafCohomologyInjectiveComparison

open CategoryTheory Category Limits Opposite
open scoped ZeroObject
open HigherToposTheory.SheafCohomologyInjectiveComparison

noncomputable section

/-! ### 1. Explicit injective resolution `0 ⟶ ℤ ⟶ ℚ ⟶ ℚ/ℤ ⟶ 0` in `AddCommGrpCat.{0}` -/

/-- The divisible quotient group `ℚ / ℤ`. -/
abbrev QModZ : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

/-- The canonical inclusion `ℤ ⟶ ℚ` in `AddCommGrpCat.{0}`. -/
def intToRat : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℚ :=
  AddCommGrpCat.ofHom (Int.castAddHom ℚ)

/-- The canonical quotient `ℚ ⟶ ℚ/ℤ` in `AddCommGrpCat.{0}`. -/
def ratToQModZ : AddCommGrpCat.of ℚ ⟶ AddCommGrpCat.of QModZ :=
  AddCommGrpCat.ofHom (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)))

theorem intToRat_comp_ratToQModZ : intToRat ≫ ratToQModZ = 0 := by
  apply ConcreteCategory.hom_ext
  intro n
  change QuotientAddGroup.mk (n : ℚ) = (0 : QModZ)
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨n, by simp⟩

/-- The short complex `ℤ ⟶ ℚ ⟶ ℚ/ℤ` in `AddCommGrpCat.{0}`. -/
def zToQToQModZ : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk intToRat ratToQModZ intToRat_comp_ratToQModZ

theorem mono_intToRat : Mono intToRat := by
  rw [AddCommGrpCat.mono_iff_injective]
  intro a b hab
  exact Int.cast_injective hab

theorem epi_ratToQModZ : Epi ratToQModZ := by
  rw [AddCommGrpCat.epi_iff_surjective]
  exact QuotientAddGroup.mk'_surjective _

/-- The sequence `0 ⟶ ℤ ⟶ ℚ ⟶ ℚ/ℤ ⟶ 0` is short exact in `AddCommGrpCat.{0}`. -/
theorem shortExact_zToQToQModZ : zToQToQModZ.ShortExact where
  exact := by
    rw [ShortComplex.ab_exact_iff]
    intro q hq
    let q' : ℚ := q
    have hq' : (QuotientAddGroup.mk q' : QModZ) = 0 := hq
    rw [QuotientAddGroup.eq_zero_iff] at hq'
    rcases hq' with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    change (n : ℚ) = q'
    simpa using hn
  mono_f := mono_intToRat
  epi_g := epi_ratToQModZ

/-- `ℚ` is injective in `AddCommGrpCat.{0}` (as a `ℤ`-divisible group). -/
theorem injective_rat : Injective (AddCommGrpCat.of ℚ) :=
  AddCommGrpCat.injective_of_divisible ℚ

/-- `ℚ/ℤ` is `ℤ`-divisible, hence injective in `AddCommGrpCat.{0}`. -/
theorem injective_qModZ : Injective (AddCommGrpCat.of QModZ) := by
  let _ : DivisibleBy QModZ ℤ :=
    Function.Surjective.divisibleBy
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)))
      (QuotientAddGroup.mk'_surjective _)
      (fun q n ↦ map_zsmul (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) n q)
  exact AddCommGrpCat.injective_of_divisible QModZ

/-- The cochain complex `0 ⟶ ℚ ⟶ ℚ/ℤ ⟶ 0 ⟶ ⋯` in `AddCommGrpCat.{0}`. -/
def zInjectiveCocomplex : CochainComplex AddCommGrpCat.{0} ℕ where
  X
    | 0 => AddCommGrpCat.of ℚ
    | 1 => AddCommGrpCat.of QModZ
    | _ + 2 => 0
  d
    | 0, 1 => ratToQModZ
    | _, _ => 0
  shape i j hij := by
    match i, j with
    | 0, 1 => exact absurd rfl hij
    | 0, 0 => rfl
    | 0, _ + 2 => rfl
    | _ + 1, _ => rfl
  d_comp_d' i j k _ _ := by
    match i, j, k with
    | 0, 1, _ => exact comp_zero
    | 0, 0, _ => exact zero_comp
    | 0, _ + 2, _ => exact zero_comp
    | _ + 1, _, _ => exact zero_comp

/-- Full Mathlib injective resolution `0 ⟶ ℤ ⟶ ℚ ⟶ ℚ/ℤ ⟶ 0 ⟶ ⋯` of `ℤ` in `AddCommGrpCat.{0}`. -/
def zInjectiveResolution : InjectiveResolution (AddCommGrpCat.of ℤ) where
  cocomplex := zInjectiveCocomplex
  ι := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨intToRat, intToRat_comp_ratToQModZ⟩
  injective n := by
    match n with
    | 0 => exact injective_rat
    | 1 => exact injective_qModZ
    | _ + 2 =>
      change Injective (0 : AddCommGrpCat.{0})
      infer_instance
  quasiIso := ⟨fun n ↦ by
    match n with
    | 0 =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
          ⟨shortExact_zToQToQModZ.exact, mono_intToRat⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by apply ConcreteCategory.hom_ext; intro x; rfl)
          (by simp [zToQToQModZ, zInjectiveCocomplex])
      · rfl
      · rfl
      · rfl
    | 1 =>
      rw [quasiIsoAt_iff_exactAt]
      · rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)]
        rw [ShortComplex.ab_exact_iff]
        intro y _
        exact QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) y
      · exact CochainComplex.exactAt_succ_single_obj _ 0
    | n + 2 =>
      rw [quasiIsoAt_iff_exactAt]
      · rw [HomologicalComplex.exactAt_iff' _ (n + 1) (n + 2) (n + 3) (by simp) (by simp)]
        exact ShortComplex.exact_of_isZero_X₂ _ (isZero_zero _)
      · exact CochainComplex.exactAt_succ_single_obj _ (n + 1)⟩

/-- Positive witness on `AddCommGrpCat.{0}`: `R⁰(id)(ℤ) ≅ ℤ`. -/
def idRightDerivedZeroIntIso :
    ((Functor.id AddCommGrpCat.{0}).rightDerived 0).obj (AddCommGrpCat.of ℤ) ≅
      AddCommGrpCat.of ℤ :=
  (Functor.rightDerivedZeroIsoSelf (Functor.id AddCommGrpCat.{0})).app (AddCommGrpCat.of ℤ)

/-- Positive witness on `AddCommGrpCat.{0}`: `R¹(id)(ℤ) = 0`, computed via the explicit injective
resolution `0 ⟶ ℤ ⟶ ℚ ⟶ ℚ/ℤ ⟶ 0`. -/
theorem idRightDerivedOneInt_isZero :
    IsZero (((Functor.id AddCommGrpCat.{0}).rightDerived 1).obj (AddCommGrpCat.of ℤ)) := by
  refine IsZero.of_iso ?_ (zInjectiveResolution.isoRightDerivedObj (Functor.id AddCommGrpCat.{0}) 1)
  change IsZero (((Functor.id AddCommGrpCat.{0}).mapHomologicalComplex (ComplexShape.up ℕ) |>.obj
    zInjectiveCocomplex).homology 1)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)]
  rw [ShortComplex.ab_exact_iff]
  intro y _
  exact QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) y

/-! ### 2. Point-site sheaf cohomology witness via `sheafCohomologyIsoCokernelOfTruncatedResolution` -/

/-- Constant abelian sheaf `ℤ` on the point site `(PUnit.{1}, ⊥)`. -/
def pointSheafZ : Sheaf (⊥ : GrothendieckTopology PUnit.{1}) AddCommGrpCat.{0} :=
  pointSiteSheafEquiv.inverse.obj (AddCommGrpCat.of ℤ)

/-- Short exact sequence `0 ⟶ ℤ ⟶ ℚ ⟶ ℚ/ℤ ⟶ 0` in abelian sheaves on the point site. -/
def pointSheafZResolution : TruncatedInjectiveResolution pointSheafZ 0 :=
  .base (zToQToQModZ.map pointSiteSheafEquiv.inverse)
    (ShortComplex.ShortExact.map_of_exact shortExact_zToQToQModZ pointSiteSheafEquiv.inverse)
    rfl
    (pointSiteSheafEquiv.toAdjunction.map_injective (AddCommGrpCat.of ℚ) injective_rat)

/-- Positive witness on the point site `PUnit.{1}`: `H⁰(*; ℤ) ≅ ℤ` (nontrivial). -/
def pointSheafZ_H0_iso :
    AddCommGrpCat.of (Sheaf.H pointSheafZ 0) ≅ AddCommGrpCat.of ℤ :=
  pointSiteHZeroIso pointSheafZ

theorem pointSheafZ_H0_nontrivial : Nontrivial (Sheaf.H pointSheafZ 0) :=
  (pointSheafZ_H0_iso.addCommGroupIsoToAddEquiv.symm.injective).nontrivial

/-- Positive witness on the point site `PUnit.{1}`: `H¹(*; ℤ) = 0`, computed directly via
`sheafCohomologyIsoCokernelOfTruncatedResolution` from `0 ⟶ ℤ ⟶ ℚ ⟶ ℚ/ℤ ⟶ 0`. -/
theorem pointSheafZ_H1_isZero :
    IsZero (AddCommGrpCat.of (Sheaf.H pointSheafZ 1)) := by
  refine IsZero.of_iso ?_
    (sheafCohomologyIsoCokernelOfTruncatedResolution
      (⊥ : GrothendieckTopology PUnit.{1}) pointSiteTerminal pointSheafZResolution)
  have : Epi ((globalSectionsFunctor (⊥ : GrothendieckTopology PUnit.{1}) pointSiteTerminal).map
      pointSheafZResolution.lastMap) := epi_ratToQModZ
  exact isZero_cokernel_of_epi _

/-! ### 3. Finite two-object poset site `(Fin 2, ⊥)` witness -/

/-- Value of the non-constant presheaf `ℤ ⟶ ℤ/2ℤ` on `(Fin 2)ᵒᵖ`. -/
private def twoPosetObj : (Fin 2)ᵒᵖ → AddCommGrpCat.{0}
  | ⟨⟨0, _⟩⟩ => AddCommGrpCat.of (ZMod 2)
  | ⟨⟨1, _⟩⟩ => AddCommGrpCat.of ℤ

/-- Action on morphisms of the non-constant presheaf `ℤ ⟶ ℤ/2ℤ` on `(Fin 2)ᵒᵖ`. -/
private def twoPosetMap : ∀ {x y : (Fin 2)ᵒᵖ}, (x ⟶ y) → (twoPosetObj x ⟶ twoPosetObj y)
  | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _ => 𝟙 (AddCommGrpCat.of (ZMod 2))
  | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, f => absurd (Nat.not_succ_le_zero 0 (leOfHom f.unop)) (by trivial) |> False.elim
  | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, _ => AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2))
  | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _ => 𝟙 (AddCommGrpCat.of ℤ)

/-- A non-constant abelian sheaf on the two-object poset site `(Fin 2, ⊥)` with value `ℤ` at `1`
and `ℤ/2ℤ` at `0`, with restriction equal to reduction mod `2`. -/
def twoPosetSheafZToZMod2 : Sheaf (⊥ : GrothendieckTopology (Fin 2)) AddCommGrpCat.{0} :=
  (sheafBotEquivalence AddCommGrpCat.{0}).inverse.obj
    { obj := twoPosetObj
      map := twoPosetMap
      map_id := fun x ↦ by
        rcases x with ⟨⟨x, hx⟩⟩
        match x, hx with
        | 0, _ => rfl
        | 1, _ => rfl
      map_comp := fun {x y z} f g ↦ by
        rcases x with ⟨⟨x, hx⟩⟩
        rcases y with ⟨⟨y, hy⟩⟩
        rcases z with ⟨⟨z, hz⟩⟩
        match x, hx, y, hy, z, hz with
        | 0, _, 0, _, 0, _ => exact (Category.comp_id _).symm
        | 0, _, 0, _, 1, _ => exact False.elim (Nat.not_succ_le_zero 0 (leOfHom g.unop))
        | 0, _, 1, _, 0, _ => exact False.elim (Nat.not_succ_le_zero 0 (leOfHom f.unop))
        | 0, _, 1, _, 1, _ => exact False.elim (Nat.not_succ_le_zero 0 (leOfHom f.unop))
        | 1, _, 0, _, 0, _ => exact (Category.comp_id _).symm
        | 1, _, 0, _, 1, _ => exact False.elim (Nat.not_succ_le_zero 0 (leOfHom g.unop))
        | 1, _, 1, _, 0, _ => exact (Category.id_comp _).symm
        | 1, _, 1, _, 1, _ => exact (Category.comp_id _).symm }

/-- On the two-object poset site `(Fin 2, ⊥)`, `H⁰(twoPosetSheafZToZMod2) ≅ ℤ` is nontrivial. -/
def twoPosetSheafZToZMod2_H0_iso :
    AddCommGrpCat.of (Sheaf.H twoPosetSheafZToZMod2 0) ≅ AddCommGrpCat.of ℤ :=
  twoPosetHZeroIso twoPosetSheafZToZMod2

theorem twoPosetSheafZToZMod2_H0_nontrivial :
    Nontrivial (Sheaf.H twoPosetSheafZToZMod2 0) :=
  (twoPosetSheafZToZMod2_H0_iso.addCommGroupIsoToAddEquiv.symm.injective).nontrivial

/-! ### 4. Nontrivial `H¹` and negative boundary contrast (non-injective resolution) -/

/-- The left-exact additive functor `A ↦ Hom(ℤ/2ℤ, A)` (the `2`-torsion functor) on
`AddCommGrpCat.{0}`. -/
def twoTorsionFunctor : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} where
  obj A := AddCommGrpCat.of (ZMod 2 →+ A)
  map {A B} f := AddCommGrpCat.ofHom
    { toFun := fun φ ↦ f.hom.comp φ
      map_zero' := by ext x; simp
      map_add' := fun φ ψ ↦ by ext x; simp }
  map_id A := by apply ConcreteCategory.hom_ext; intro φ; exact AddMonoidHom.ext fun _ ↦ rfl
  map_comp f g := by apply ConcreteCategory.hom_ext; intro φ; exact AddMonoidHom.ext fun _ ↦ rfl

theorem twoTorsionFunctor_additive : twoTorsionFunctor.Additive where
  map_add {A B} f g := by
    apply ConcreteCategory.hom_ext; intro φ; exact AddMonoidHom.ext fun _ ↦ rfl

/-- `twoTorsionFunctor` kills `ℚ` since `ℚ` has no nonzero `2`-torsion. -/
theorem isZero_twoTorsionFunctor_rat :
    IsZero (twoTorsionFunctor.obj (AddCommGrpCat.of ℚ)) := by
  have : Subsingleton (ZMod 2 →+ ℚ) := by
    refine ⟨fun φ ψ ↦ ?_⟩
    ext x
    have hφ : (2 : ℕ) • φ x = 0 := by
      rw [← map_nsmul]
      have hx : (2 : ℕ) • x = 0 := by fin_cases x <;> decide
      rw [hx, map_zero]
    have hψ : (2 : ℕ) • ψ x = 0 := by
      rw [← map_nsmul]
      have hx : (2 : ℕ) • x = 0 := by fin_cases x <;> decide
      rw [hx, map_zero]
    have hφ0 : φ x = 0 := by
      rw [nsmul_eq_mul] at hφ
      exact (mul_eq_zero.mp hφ).resolve_left (by norm_num)
    have hψ0 : ψ x = 0 := by
      rw [nsmul_eq_mul] at hψ
      exact (mul_eq_zero.mp hψ).resolve_left (by norm_num)
    rw [hφ0, hψ0]
  dsimp only [twoTorsionFunctor]
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- Helper homomorphism `ℤ →+ ℚ/ℤ` sending `n ↦ [n / 2]`. -/
private def intHalfToQModZ : ℤ →+ QModZ where
  toFun n := QuotientAddGroup.mk ((n : ℚ) / 2)
  map_zero' := by simp
  map_add' a b := by
    change QuotientAddGroup.mk (((a + b : ℤ) : ℚ) / 2) =
      QuotientAddGroup.mk ((a : ℚ) / 2) + QuotientAddGroup.mk ((b : ℚ) / 2)
    rw [← QuotientAddGroup.mk_add]
    congr 1
    push_cast
    ring

/-- Explicit nonzero `2`-torsion element `ℤ/2ℤ →+ ℚ/ℤ` sending `1 ↦ [1/2]`. -/
def halfInQModZ : ZMod 2 →+ QModZ :=
  AddMonoidHom.liftOfRightInverse (Int.castAddHom (ZMod 2))
    (fun x ↦ (x.val : ℤ)) (fun x ↦ ZMod.natCast_zmod_val x)
    ⟨intHalfToQModZ, fun n hn ↦ by
      change QuotientAddGroup.mk ((n : ℚ) / 2) = (0 : QModZ)
      rw [QuotientAddGroup.eq_zero_iff]
      have h2 : (2 : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).1 hn
      rcases h2 with ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      push_cast
      ring⟩

theorem halfInQModZ_ne_zero : halfInQModZ ≠ 0 := by
  intro h
  have h1 : halfInQModZ (1 : ZMod 2) = 0 := congrFun (congrArg DFunLike.coe h) 1
  have hval : halfInQModZ (1 : ZMod 2) = QuotientAddGroup.mk ((1 : ℚ) / 2) := by
    change intHalfToQModZ ((1 : ZMod 2).val : ℤ) = QuotientAddGroup.mk ((1 : ℚ) / 2)
    have hv : ((1 : ZMod 2).val : ℤ) = 1 := rfl
    rw [hv]
    simp [intHalfToQModZ]
  rw [hval, QuotientAddGroup.eq_zero_iff] at h1
  rcases h1 with ⟨k, hk⟩
  have hk' : (k : ℚ) = 1 / 2 := by simpa using hk
  have h2k : (2 * k : ℤ) = 1 := by
    exact_mod_cast (show ((2 * k : ℤ) : ℚ) = (1 : ℚ) by push_cast; linarith)
  omega

/-- Positive witness with nontrivial `H¹`: `R¹(twoTorsionFunctor)(ℤ)` is NOT zero (it receives
the nonzero `2`-torsion class `[1/2] ∈ Hom(ℤ/2ℤ, ℚ/ℤ)` via the injective resolution
`0 ⟶ ℤ ⟶ ℚ ⟶ ℚ/ℤ ⟶ 0`). -/
theorem twoTorsion_rightDerivedOne_int_not_isZero :
    letI := twoTorsionFunctor_additive
    ¬ IsZero ((twoTorsionFunctor.rightDerived 1).obj (AddCommGrpCat.of ℤ)) := by
  let _ := twoTorsionFunctor_additive
  intro hz
  have hzH : IsZero (((twoTorsionFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      zInjectiveCocomplex).homology 1) :=
    IsZero.of_iso hz (zInjectiveResolution.isoRightDerivedObj twoTorsionFunctor 1).symm
  have hex : (((twoTorsionFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      zInjectiveCocomplex).sc' 0 1 2).Exact := by
    rw [← ShortComplex.exact_iff_of_iso
      (((twoTorsionFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        zInjectiveCocomplex).isoSc' 0 1 2 (by simp) (by simp))]
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ 1).2 hzH
  have hf0 : (((twoTorsionFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      zInjectiveCocomplex).sc' 0 1 2).f = 0 :=
    isZero_twoTorsionFunctor_rat.eq_of_src _ _
  have hg0 : (((twoTorsionFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      zInjectiveCocomplex).sc' 0 1 2).g = 0 :=
    (twoTorsionFunctor.map_isZero (isZero_zero _)).eq_of_tgt _ _
  have hzX2 : IsZero (twoTorsionFunctor.obj (AddCommGrpCat.of QModZ)) := by
    rw [ShortComplex.exact_iff_isZero_homology] at hex
    exact IsZero.of_iso hex (ShortComplex.HomologyData.ofZeros _ hf0 hg0).left.homologyIso.symm
  have hsub : Subsingleton (ZMod 2 →+ QModZ) := AddCommGrpCat.subsingleton_of_isZero hzX2
  exact halfInQModZ_ne_zero (Subsingleton.elim halfInQModZ 0)

/-- **Negative witness (failure of injectivity)**: `ℤ` is NOT an injective object of
`AddCommGrpCat.{0}`. -/
theorem not_injective_int : ¬ Injective (AddCommGrpCat.of ℤ) := by
  intro hI
  let mul2 : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ :=
    AddCommGrpCat.ofHom (zsmulAddGroupHom (2 : ℤ))
  have hmono : Mono mul2 := by
    rw [AddCommGrpCat.mono_iff_injective]
    intro a b hab
    let a' : ℤ := a
    let b' : ℤ := b
    have hmul : (2 : ℤ) * a' = (2 : ℤ) * b' := by
      simpa [mul2, zsmul_eq_mul, a', b'] using hab
    exact Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) hmul
  obtain ⟨r, hr⟩ := hI.factors (𝟙 (AddCommGrpCat.of ℤ)) mul2
  let x : ℤ := r.hom (1 : ℤ)
  have h1 : (r.hom (2 : ℤ) : ℤ) = 1 := by
    have := ConcreteCategory.congr_hom hr (1 : ℤ)
    simpa [mul2, zsmul_eq_mul] using this
  have h2 : (r.hom (2 : ℤ) : ℤ) = x + x := by
    simpa [x] using map_add r.hom (1 : ℤ) (1 : ℤ)
  have h12 : x + x = 1 := h2.symm.trans h1
  omega

/-- A non-injective exact resolution of `ℤ`: `0 ⟶ ℤ ⟶ ℤ ⟶ 0 ⟶ 0 ⟶ ⋯` (concentrated in degree `0`
at the non-injective group `ℤ`). -/
def nonInjectiveZComplex : CochainComplex AddCommGrpCat.{0} ℕ :=
  (CochainComplex.single₀ AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ)

/-- Applying `twoTorsionFunctor` to the non-injective resolution `0 ⟶ ℤ ⟶ ℤ ⟶ 0 ⟶ ⋯` produces
zero cohomology in degree `1`. -/
theorem isZero_homology_one_nonInjectiveZComplex :
    letI := twoTorsionFunctor_additive
    IsZero (((twoTorsionFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      nonInjectiveZComplex).homology 1) := by
  let _ := twoTorsionFunctor_additive
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)]
  exact ShortComplex.exact_of_isZero_X₂ _ (twoTorsionFunctor.map_isZero (isZero_zero _))

/-- **Negative contrast (essentiality of injectivity in HTT Remark 7.2.2.17)**: the degree-`1`
cohomology of `twoTorsionFunctor` on the non-injective resolution `0 ⟶ ℤ ⟶ ℤ ⟶ 0 ⟶ ⋯` is `0`,
hence is **not** isomorphic to the true derived cohomology `R¹(twoTorsionFunctor)(ℤ)` computed by
the injective resolution `0 ⟶ ℤ ⟶ ℚ ⟶ ℚ/ℤ ⟶ 0`. -/
theorem nonInjectiveZComplex_disagrees_with_rightDerivedOne :
    letI := twoTorsionFunctor_additive
    IsEmpty (((twoTorsionFunctor.rightDerived 1).obj (AddCommGrpCat.of ℤ)) ≅
      (((twoTorsionFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        nonInjectiveZComplex).homology 1)) := by
  let _ := twoTorsionFunctor_additive
  refine ⟨fun e ↦ twoTorsion_rightDerivedOne_int_not_isZero ?_⟩
  exact IsZero.of_iso isZero_homology_one_nonInjectiveZComplex e

end

end HigherToposTheory.Examples.SheafCohomologyInjectiveComparison
