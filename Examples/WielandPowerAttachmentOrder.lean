module

import HigherToposTheory.Chapter7.WielandPowerAttachmentOrder
import HigherToposTheory.Chapter1.SphereClassExtension

/-!
# Witnesses and composite-order limit example for `WielandPowerAttachmentOrder`

1. Concrete `k = 2` consumer: the literal bottom class in `WielandPowerAttachment.space 2`
   has exact order `2`, is non-identity, and the literal bottom inclusion
   `WielandPowerAttachment.bottom 2` does not extend continuously over the closed 3-ball.
2. Concrete prime `p = 3` non-factorization witness: the literal bottom class in
   `WielandPowerAttachment.space 3` has exact order `3`, so its square is non-identity and
   `WielandPowerAttachment.bottom 3` does not extend across `WielandPowerAttachment.bottom 2`
   (in contrast to `space 4 → space 2` in `Examples/WielandPowerAttachment.lean`).
3. Sharpness boundary at `k = 1`: `SpherePower.classAt pole (bottom 1) rfl = 1` and
   `bottom 1` extends over the closed 3-ball, showing `2 ≤ k` is sharp among positive integers.
4. Checked composite-order limit example at `k = 4`: a pointed-set bijection
   `e : Multiplicative (ZMod 4) ≃ G` preserving `1` does not by itself force an element of
   order `4` in `G` (witnessed by `G = Multiplicative (ZMod 2 × ZMod 2)`). Thus a single-object
   pointed bijection such as `emRealizationPi2Equiv 4` with `emRealizationPi2Equiv_one 4` alone
   does not establish composite exact order `4` for `WielandPowerAttachment.bottom 4`, without
   excluding other possible proofs (such as via naturality and H-space/product structure or via
   group/power compatibility on `singularHomotopyGroupEquiv`).
-/

open HigherToposTheory HigherToposTheory.WielandPowerAttachment
open scoped Topology

namespace HigherToposTheoryExamples.WielandPowerAttachmentOrder

/-- Concrete `k = 2` consumer: the literal bottom inclusion `bottom 2 : S² → space 2` has
exact order `2` in `π_2`, does not vanish, and admits no continuous extension over the closed
unit 3-ball. -/
example :
    orderOf (SpherePower.classAt pole (bottom 2) rfl) = 2 ∧
      ¬ ∃ g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, space 2),
        g.comp (SphereExtendsToBall.sphereInclusion 2) = bottom 2 := by
  refine ⟨bottomClass_two_orderOf, fun hex => ?_⟩
  exact bottomClass_ne_one 2 (le_refl 2)
    ((SpherePower.classAt_eq_one_iff_extends pole (bottom 2) rfl).mpr hex)

/-- Concrete prime `p = 3` non-factorization witness: no continuous map
`F : C(space 2, space 3)` satisfies `F.comp (bottom 2) = bottom 3`, because `bottom 3` has
exact order `3` in `π_2(space 3)` so its square is non-identity. -/
example : ¬ ∃ F : C(space 2, space 3), F.comp (bottom 2) = bottom 3 := by
  intro hF
  have hsq : SpherePower.classAt pole (bottom 3) rfl ^ 2 = 1 :=
    (extends_iff_pow_eq_one 2 (bottom 3) rfl).mp hF
  have hdvd : orderOf (SpherePower.classAt pole (bottom 3) rfl) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one hsq
  rw [bottomClass_orderOf_of_prime 3 Nat.prime_three] at hdvd
  omega

/-- Sharpness boundary at `k = 1`: `bottom 1` has trivial class in `π_2(space 1)` and extends
over the closed unit 3-ball. -/
example :
    SpherePower.classAt pole (bottom 1) rfl = 1 ∧
      ∃ g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, space 1),
        g.comp (SphereExtendsToBall.sphereInclusion 2) = bottom 1 := by
  have h1 : SpherePower.classAt pole (bottom 1) rfl = 1 := by
    simpa [pow_one] using bottomClass_pow 1
  exact ⟨h1, (SpherePower.classAt_eq_one_iff_extends pole (bottom 1) rfl).mp h1⟩

/-- Checked composite-order limit example at `k = 4`: a pointed-set bijection
`Multiplicative (ZMod 4) ≃ G` preserving `1` does not by itself force `G` to contain an element
of order `4` (witnessed by the Klein four-group `G = Multiplicative (ZMod 2 × ZMod 2)`).
Hence `emRealizationPi2Equiv 4` together with `emRealizationPi2Equiv_one 4` alone does not
establish exact order `4` for `WielandPowerAttachment.bottom 4`, without excluding other
possible proofs. -/
theorem pointedSetEquiv_zmod4_not_implies_order4 :
    ∃ (G : Type) (_ : Group G) (e : Multiplicative (ZMod 4) ≃ G),
      e 1 = 1 ∧ (∀ g : G, g ^ 2 = 1) ∧ ¬ ∃ g : G, orderOf g = 4 := by
  refine ⟨Multiplicative (ZMod 2 × ZMod 2), inferInstance, ?_, ?_, ?_, ?_⟩
  · refine
      { toFun := fun x => Multiplicative.ofAdd <| match (Multiplicative.toAdd x).val with
          | 0 => (0, 0)
          | 1 => (1, 0)
          | 2 => (0, 1)
          | _ => (1, 1)
        invFun := fun y => Multiplicative.ofAdd <| match (Multiplicative.toAdd y).1.val,
            (Multiplicative.toAdd y).2.val with
          | 0, 0 => 0
          | 1, 0 => 1
          | 0, 1 => 2
          | _, _ => 3
        left_inv := fun x => by
          rcases x with x
          fin_cases x <;> rfl
        right_inv := fun y => by
          rcases y with ⟨a, b⟩
          fin_cases a <;> fin_cases b <;> rfl }
  · rfl
  · intro g
    rcases g with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> rfl
  · rintro ⟨g, hg⟩
    have h2 : g ^ 2 = 1 := by
      rcases g with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> rfl
    have hdvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one h2
    rw [hg] at hdvd
    omega

end HigherToposTheoryExamples.WielandPowerAttachmentOrder
