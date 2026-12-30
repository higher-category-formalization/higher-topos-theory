module

import HigherToposTheory.Chapter7.NormedQuotientSpectrum
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# An actual normed-ring quotient with a nonempty spectrum

Take the product of two 2-adic fields with its actual supremum norm, and quotient by the
kernel of first projection. The bounded multiplicative seminorm given by the first coordinate
vanishes on that ideal. Pullback of the resulting point of the actual Mathlib quotient
spectrum agrees with the first coordinate, so it distinguishes the two real-valued
seminorm evaluations of the coordinate idempotents.
-/

namespace HigherToposTheory.BoundedSpectrum.NormedQuotientExample

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def firstIdeal : Ideal (ℚ_[2] × ℚ_[2]) := RingHom.ker (RingHom.fst ℚ_[2] ℚ_[2])

private theorem padicLaws : Laws (RingHom.id ℚ_[2]) (fun c ↦ ‖c‖) (fun c ↦ ‖c‖) :=
  ⟨norm_nonneg, norm_zero, norm_one, norm_mul, norm_neg, Padic.nonarchimedean, fun _ ↦ rfl⟩

private def sourcePoint :
    Points (diagonal ℚ_[2]) (fun c ↦ ‖c‖) (normControl (ℚ_[2] × ℚ_[2])) := by
  have l : Laws (diagonal ℚ_[2]) (fun c ↦ ‖c‖) (fun a ↦ ‖a.1‖) :=
    padicLaws.comp (RingHom.fst ℚ_[2] ℚ_[2]) rfl
  exact ⟨_, l, (bounded_iff_dominated l _).2 (fun a ↦ norm_fst_le a)⟩

private theorem sourcePoint_mem :
    sourcePoint ∈ kernelLocus (Ideal.Quotient.mk firstIdeal) (diagonal ℚ_[2]) (fun c ↦ ‖c‖)
      (normControl (ℚ_[2] × ℚ_[2])) := by
  apply (mem_kernelLocus_ideal_iff firstIdeal _ _ _).2
  intro a ha
  change a.1 = 0 at ha
  change ‖a.1‖ = 0
  rw [ha, norm_zero]

private def quotientPoint : Points ((Ideal.Quotient.mk firstIdeal).comp (diagonal ℚ_[2]))
    (fun c ↦ ‖c‖) (normControl ((ℚ_[2] × ℚ_[2]) ⧸ firstIdeal)) :=
  (idealQuotientHomeo firstIdeal (diagonal ℚ_[2]) (fun c ↦ ‖c‖)).symm ⟨sourcePoint, sourcePoint_mem⟩

private theorem quotientPoint_eval (a : ℚ_[2] × ℚ_[2]) :
    quotientPoint.val (Ideal.Quotient.mk firstIdeal a) = ‖a.1‖ := by
  rw [← idealQuotientHomeo_apply firstIdeal (diagonal ℚ_[2]) (fun c ↦ ‖c‖), quotientPoint,
    Homeomorph.apply_symm_apply]
  rfl

example : (0, 1) ∈ firstIdeal ∧ (1, 0) ∉ firstIdeal := by
  change ((0 : ℚ_[2]) = 0) ∧ ((1 : ℚ_[2]) ≠ 0)
  exact ⟨rfl, one_ne_zero⟩

/-- The actual ideal quotient spectrum is inhabited, and its evaluation on the two classes of
coordinate idempotents takes the two distinct values. -/
example : ∃ p : Points ((Ideal.Quotient.mk firstIdeal).comp (diagonal ℚ_[2]))
    (fun c ↦ ‖c‖) (normControl ((ℚ_[2] × ℚ_[2]) ⧸ firstIdeal)),
    p.val (Ideal.Quotient.mk firstIdeal (1, 0)) = 1 ∧
    p.val (Ideal.Quotient.mk firstIdeal (0, 1)) = 0 := by
  exact ⟨quotientPoint, (quotientPoint_eval (1, 0)).trans norm_one,
    (quotientPoint_eval (0, 1)).trans norm_zero⟩

end
end HigherToposTheory.BoundedSpectrum.NormedQuotientExample
