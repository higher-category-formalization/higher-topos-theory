module

import HigherToposTheory.Chapter7.NisnevichEtalePointHeight
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Examples for heights under étale maps

1. Along the étale open immersion `D(2) = Spec ℤ[1/2] → Spec ℤ`, each prime of `ℤ[1/2]` has the
   height of its contraction. A prime with nonzero contraction has height `1`. In particular the
   prime over `(3)` has height `1`.
2. The flat map `ℚ → ℚ[X]` does not preserve heights: `(X)` has height `1` over the prime `0` of
   height `0`. By the height theorem it is therefore not quasi-finite.
3. The quasi-finite map `ℚ[X] → ℚ`, `X ↦ 0`, does not preserve heights: the prime `0` of `ℚ`
   lies over `(X)`. By the height theorem it is therefore not flat.
4. The split double cover `Spec (Bool → ℤ) → Spec ℤ` is finite étale but not injective: it has
   two distinct points over `(5)`, both of height `1`. Deleting the closure of one keeps the other
   (`etale_height_shrink`).
-/

open CategoryTheory AlgebraicGeometry Polynomial HigherToposTheory.NisnevichEtalePointHeight

namespace HigherToposTheory.NisnevichEtalePointHeight.Examples

/-- The ring `ℤ[1/2]` of the open subscheme `D(2)` of `Spec ℤ`. -/
abbrev IntHalf := Localization.Away (2 : ℤ)

/-- The inclusion of `D(2)` into `Spec ℤ`, as a map of commutative rings. -/
noncomputable abbrev toIntHalf : CommRingCat.of ℤ ⟶ CommRingCat.of IntHalf :=
  CommRingCat.ofHom (algebraMap ℤ IntHalf)

theorem etale_toIntHalf : toIntHalf.hom.Etale :=
  RingHom.etale_algebraMap.mpr inferInstance

/-- Every prime of `ℤ[1/2]` has the height of its contraction to `ℤ`. -/
theorem height_eq_height_comap_intHalf (Q : PrimeSpectrum IntHalf) :
    Q.asIdeal.height = (Q.asIdeal.comap (algebraMap ℤ IntHalf)).height :=
  height_eq_height_comap_of_etale toIntHalf etale_toIntHalf Q

/-- A prime of `ℤ[1/2]` with nonzero contraction has height `1`. -/
theorem height_eq_one_intHalf (Q : PrimeSpectrum IntHalf)
    (hQ : Q.asIdeal.comap (algebraMap ℤ IntHalf) ≠ ⊥) : Q.asIdeal.height = 1 := by
  rw [height_eq_height_comap_intHalf]
  have : (Q.asIdeal.comap (algebraMap ℤ IntHalf)).IsMaximal := IsPrime.to_maximal_ideal hQ
  exact IsPrincipalIdealRing.height_eq_one_of_isMaximal _ Int.not_isField

theorem three_isPrime : (Ideal.span {(3 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_three

theorem disjoint_powers_two_three :
    Disjoint (Submonoid.powers (2 : ℤ) : Set ℤ) (Ideal.span {(3 : ℤ)}) := by
  rw [Set.disjoint_left]
  rintro _ ⟨k, rfl⟩ h
  have h3 : (3 : ℤ) ∣ 2 := Int.prime_three.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp h)
  norm_num at h3

/-- The point of `D(2)` over the point `(3)` of `Spec ℤ`. -/
noncomputable def pointOverThree : PrimeSpectrum IntHalf :=
  ⟨(Ideal.span {(3 : ℤ)}).map (algebraMap ℤ IntHalf),
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers 2) IntHalf _ three_isPrime
      disjoint_powers_two_three⟩

theorem comap_pointOverThree :
    pointOverThree.asIdeal.comap (algebraMap ℤ IntHalf) = Ideal.span {(3 : ℤ)} :=
  IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers 2) IntHalf three_isPrime
    disjoint_powers_two_three

/-- The prime over `(3)` in `ℤ[1/2]` has height `1`, the height of `(3)` in `ℤ`. -/
theorem height_pointOverThree : pointOverThree.asIdeal.height = 1 :=
  height_eq_one_intHalf _ (by
    rw [comap_pointOverThree, Ne, Ideal.span_singleton_eq_bot]
    norm_num)

/-- The local ring of `D(2)` at each point has the Krull dimension of the local ring of
`Spec ℤ` at its image. -/
theorem ringKrullDim_stalk_intHalf (x : Spec (CommRingCat.of IntHalf)) :
    ringKrullDim ((Spec (CommRingCat.of IntHalf)).presheaf.stalk x) =
      ringKrullDim ((Spec (CommRingCat.of ℤ)).presheaf.stalk (Spec.map toIntHalf x)) :=
  have : Etale (Spec.map toIntHalf) := HasRingHomProperty.Spec_iff.mpr etale_toIntHalf
  ringKrullDim_stalk_eq_of_etale (Spec.map toIntHalf) x

/-- The point `(X)` of `Spec ℚ[X]`. -/
noncomputable def pointX : PrimeSpectrum ℚ[X] :=
  ⟨Ideal.span {X}, (Ideal.span_singleton_prime X_ne_zero).mpr prime_X⟩

theorem height_pointX_ne_zero : pointX.asIdeal.height ≠ 0 := by
  rw [Ne, Ideal.height_eq_zero_iff_eq_bot]
  change Ideal.span {X} ≠ ⊥
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact X_ne_zero

theorem height_prime_rat (P : PrimeSpectrum ℚ) : P.asIdeal.height = 0 := by
  rw [Ideal.height_eq_zero_iff_eq_bot]
  exact (Ideal.eq_bot_or_top P.asIdeal).resolve_right Ideal.IsPrime.ne_top'

/-- The flat map `ℚ → ℚ[X]` is not quasi-finite: it does not preserve the height of `(X)`. -/
theorem not_quasiFinite_C : ¬ (algebraMap ℚ ℚ[X]).QuasiFinite := by
  intro hqf
  have hflat : (algebraMap ℚ ℚ[X]).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have h := height_eq_height_comap_of_flat_of_quasiFinite
    (CommRingCat.ofHom (algebraMap ℚ ℚ[X])) hflat hqf pointX
  exact height_pointX_ne_zero (h.trans (height_prime_rat (PrimeSpectrum.comap _ pointX)))

/-- The quasi-finite map `ℚ[X] → ℚ`, `X ↦ 0`, is not flat: the prime `0` of `ℚ`, of height `0`,
lies over `(X)`. -/
theorem not_flat_evalZero : ¬ (evalRingHom (0 : ℚ)).Flat := by
  intro hflat
  have hqf : (evalRingHom (0 : ℚ)).QuasiFinite :=
    .of_finite (.of_surjective _ fun a ↦ ⟨C a, eval_C⟩)
  have h := height_eq_height_comap_of_flat_of_quasiFinite
    (CommRingCat.ofHom (evalRingHom (0 : ℚ))) hflat hqf (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℚ)
  have hX : (⊥ : Ideal ℚ).comap (evalRingHom (0 : ℚ)) ≠ ⊥ := fun he ↦ X_ne_zero (by
    simpa using (he ▸ (Ideal.mem_comap.mpr (by simp) :
      (X : ℚ[X]) ∈ (⊥ : Ideal ℚ).comap (evalRingHom (0 : ℚ)))))
  have h0 : ((⊥ : Ideal ℚ).comap (evalRingHom (0 : ℚ))).height ≠ 0 := by
    rw [Ne, Ideal.height_eq_zero_iff_eq_bot]
    exact hX
  exact h0 (h.symm.trans (height_prime_rat ⟨⊥, Ideal.isPrime_bot⟩))


/-! ### A non-injective finite étale map

The split double cover `Spec (ℤ × ℤ) → Spec ℤ`, written with `Bool → ℤ`, is finite étale. Over
the prime `(5)` it has two distinct points. Both have height `1`, and either one survives deleting
the closure of the other. -/

/-- The split double cover of `Spec ℤ`, as a map of commutative rings. -/
noncomputable abbrev toTwoSheets : CommRingCat.of ℤ ⟶ CommRingCat.of (Bool → ℤ) :=
  CommRingCat.ofHom (algebraMap ℤ (Bool → ℤ))

theorem etale_toTwoSheets : toTwoSheets.hom.Etale :=
  RingHom.etale_algebraMap.mpr inferInstance

theorem five_isPrime : (Ideal.span {(5 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by norm_num)).mpr (Int.prime_ofNat_iff.mpr (by decide))

/-- The point `(5)` on the sheet `b` of the split double cover. -/
noncomputable def sheetFive (b : Bool) : PrimeSpectrum (Bool → ℤ) :=
  ⟨(Ideal.span {(5 : ℤ)}).comap (Pi.evalRingHom (fun _ ↦ ℤ) b),
    by have := five_isPrime; infer_instance⟩

/-- The point `sheetFive b` of the scheme `Spec (Bool → ℤ)`, with its specialization order. -/
noncomputable abbrev sheetPt (b : Bool) : Spec (CommRingCat.of (Bool → ℤ)) := sheetFive b

theorem comap_sheetFive (b : Bool) :
    (sheetFive b).asIdeal.comap (algebraMap ℤ (Bool → ℤ)) = Ideal.span {(5 : ℤ)} := by
  change Ideal.comap _ (Ideal.comap _ _) = _
  have : (Pi.evalRingHom (fun _ ↦ ℤ) b).comp (algebraMap ℤ (Bool → ℤ)) = RingHom.id ℤ :=
    RingHom.ext fun _ ↦ by simp
  rw [Ideal.comap_comap, this, Ideal.comap_id]

/-- The two points over `(5)` are distinct, so the cover is not injective on points. -/
theorem sheetFive_true_ne_false : sheetFive true ≠ sheetFive false := by
  intro h
  have hmem : (fun c : Bool ↦ if c then (0 : ℤ) else 1) ∈ (sheetFive true).asIdeal := by
    change (0 : ℤ) ∈ Ideal.span {(5 : ℤ)}
    exact Ideal.zero_mem _
  rw [h] at hmem
  change (1 : ℤ) ∈ Ideal.span {(5 : ℤ)} at hmem
  rw [Ideal.mem_span_singleton] at hmem
  norm_num at hmem

theorem height_five : (Ideal.span {(5 : ℤ)}).height = 1 := by
  have := five_isPrime
  have : (Ideal.span {(5 : ℤ)}).IsMaximal :=
    IsPrime.to_maximal_ideal (by rw [Ne, Ideal.span_singleton_eq_bot]; norm_num)
  exact IsPrincipalIdealRing.height_eq_one_of_isMaximal _ Int.not_isField

/-- Both points over `(5)` have height `1`, through the étale height theorem. -/
theorem height_sheetFive (b : Bool) : (sheetFive b).asIdeal.height = 1 := by
  rw [height_eq_height_comap_of_etale toTwoSheets etale_toTwoSheets (sheetFive b)]
  exact (congrArg Ideal.height (comap_sheetFive b)).trans height_five

theorem coheight_sheetFive (b : Bool) :
    Order.coheight (sheetPt b) = 1 := by
  rw [← idealHeight_eq_coheight]
  exact height_sheetFive b

/-- Deleting the closure of the point over `(5)` on one sheet keeps the point on the other sheet:
an application of `etale_height_shrink` with `U = X'`. -/
theorem sheetFive_survives :
    have : Etale (Spec.map toTwoSheets) := HasRingHomProperty.Spec_iff.mpr etale_toTwoSheets
    IsOpen (⋃ _ : Unit, closure ({sheetPt false} : Set (Spec (CommRingCat.of (Bool → ℤ)))))ᶜ ∧
      sheetPt true ∈
        (⋃ _ : Unit, closure ({sheetPt false} : Set (Spec (CommRingCat.of (Bool → ℤ)))))ᶜ := by
  intro this
  have hx : Order.coheight (Spec.map toTwoSheets (sheetPt true)) = (1 : ℕ) := by
    rw [← coheight_eq_of_etale]
    exact_mod_cast coheight_sheetFive true
  obtain ⟨ho, hm, -⟩ := etale_height_shrink (𝟙 _) (Spec.map toTwoSheets) (sheetPt true) hx
    (fun _ : Unit ↦ sheetPt false) (fun _ ↦ by rw [coheight_sheetFive]; rfl)
    (fun _ ↦ sheetFive_true_ne_false.symm)
  exact ⟨ho, hm⟩

end HigherToposTheory.NisnevichEtalePointHeight.Examples
