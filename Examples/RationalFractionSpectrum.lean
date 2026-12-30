module

import HigherToposTheory.Chapter7.RationalFractionSpectrum
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Group.Ultra

/-!
# A rational fraction quotient with a zero-divisor denominator

Take the product of two complete 2-adic fields with its supremum norm. The denominator `(1,0)`
is a nonzero zero divisor, and the sole numerator is `(1,1)`. The two product seminorms are
separated by the rational-locus condition: the first lies in it, and the second vanishes on the
denominator. The actual Gauss-completion quotient has a point pulling back to the first seminorm;
evaluation of every coefficient is the norm of its first coordinate.
-/

open Set Topology
open HigherToposTheory.BoundedSpectrum

namespace HigherToposTheory.RationalFractionSpectrum.Examples

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev A := ℚ_[2] × ℚ_[2]

local instance : IsUltrametricDist A :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun a b ↦ by
    change max ‖a.1 + b.1‖ ‖a.2 + b.2‖ ≤ max ‖a‖ ‖b‖
    exact max_le ((Padic.nonarchimedean a.1 b.1).trans
        (max_le_max (norm_fst_le a) (norm_fst_le b)))
      ((Padic.nonarchimedean a.2 b.2).trans (max_le_max (norm_snd_le a) (norm_snd_le b)))

private def g : A := (1, 0)
private def f (_ : Unit) : A := (1, 1)

private theorem generators : Ideal.span (insert g (Set.range f)) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).2
  apply Ideal.subset_span
  exact Set.mem_insert_of_mem _ ⟨(), rfl⟩

private theorem padicLaws : Laws (RingHom.id ℚ_[2]) (fun a ↦ ‖a‖) (fun a ↦ ‖a‖) :=
  ⟨norm_nonneg, norm_zero, norm_one, norm_mul, norm_neg, Padic.nonarchimedean, fun _ ↦ rfl⟩

private theorem isNormControlProduct : productControl padicLaws = normControl A := rfl

private def left : Points (diagonal ℚ_[2]) (fun a ↦ ‖a‖) (normControl A) :=
  isNormControlProduct ▸ leftPoint padicLaws

private def right : Points (diagonal ℚ_[2]) (fun a ↦ ‖a‖) (normControl A) :=
  isNormControlProduct ▸ rightPoint padicLaws

private theorem left_mem : left ∈ rationalLocus (diagonal ℚ_[2]) (fun a ↦ ‖a‖) (normControl A) g f := by
  refine ⟨?_, fun _ ↦ ?_⟩
  · change ‖(1 : ℚ_[2])‖ ≠ 0
    rw [norm_one]
    exact one_ne_zero
  · change ‖(1 : ℚ_[2])‖ ≤ ‖(1 : ℚ_[2])‖
    exact le_rfl

private theorem right_not_mem : right ∉ rationalLocus (diagonal ℚ_[2]) (fun a ↦ ‖a‖) (normControl A) g f := by
  intro h
  apply h.1
  change ‖(0 : ℚ_[2])‖ = 0
  exact norm_zero

/-- The denominator genuinely vanishes on the second point of the product spectrum and has a
nonzero annihilator in the source ring. It is a unit in the actual rational fraction quotient. -/
example : g ≠ 0 ∧ ((0, 1) : A) ≠ 0 ∧ g * (0, 1) = 0 ∧
    right ∉ rationalLocus (diagonal ℚ_[2]) (fun a ↦ ‖a‖) (normControl A) g f ∧
    IsUnit (ρ g f g) := by
  refine ⟨?_, ?_, ?_, right_not_mem, denominator_isUnit g f generators⟩
  · intro h
    exact one_ne_zero (congrArg Prod.fst h)
  · intro h
    exact one_ne_zero (congrArg Prod.snd h)
  · ext <;> simp [g]

/-- Even though the denominator is a zero divisor in A, the actual ordinary localization of A
away from the denominator maps densely into the Gauss-completion quotient. -/
example : DenseRange (IsLocalization.Away.lift (S := Localization.Away g) (g := ρ g f) g
    (denominator_isUnit g f generators)) :=
  denseRange_awayLift g f generators

/-- A point of the actual rational quotient recovers every coefficient evaluation of the
selected left seminorm. -/
example : ∃ q : Points ((ρ g f).comp (diagonal ℚ_[2])) (fun a ↦ ‖a‖)
    (normControl (ChartRing g f)), ∀ a b : ℚ_[2], q.val (ρ g f (a,b)) = ‖a‖ := by
  let H := rationalSpectrumHomeo g f (diagonal ℚ_[2]) (fun a ↦ ‖a‖) generators
  let q := H.symm ⟨left, left_mem⟩
  refine ⟨q, fun a b ↦ ?_⟩
  have h := rationalSpectrumHomeo_eval g f (diagonal ℚ_[2]) (fun a ↦ ‖a‖) generators q (a,b)
  change (H q).val.val (a,b) = _ at h
  rw [show H q = ⟨left, left_mem⟩ from H.apply_symm_apply _] at h
  exact h.symm

end
end HigherToposTheory.RationalFractionSpectrum.Examples
