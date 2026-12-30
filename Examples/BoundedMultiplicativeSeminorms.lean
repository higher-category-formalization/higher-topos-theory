module

import HigherToposTheory.Chapter7.BoundedMultiplicativeSeminorms
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.ZMod.Defs
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Non-vacuous witnesses for `BoundedMultiplicativeSeminorms`

Checks that the public API of `HigherToposTheory.Chapter7.BoundedMultiplicativeSeminorms` applies
to concrete non-trivial inputs:

1. `ℚ × ℚ` over trivially valued `ℚ`: `ProductPoints (trivialLaws ℚ)` is homeomorphic to `Bool`.
2. Non-trivial contravariant pullback: the coordinate swap automorphism of `ℚ × ℚ` pulls
   `leftPoint` to `rightPoint` and `rightPoint` to `leftPoint` via `pull`.
3. Clipped separation: on `ℚ × ℚ`, `(1, 0)` agrees on both points at threshold `(1/2)^0 = 1`
   and separates them at threshold `(1/2)^3 = 1/8`.
4. Split zero-dimensional spectrum on `Fin 3 → K` (for arbitrary control `N`) and nilpotent killing
   on the nonreduced ring `ZMod 4` (`2 ≠ 0` and `p 2 = 0`).
5. Nonempty split test of the finite-dimensional Artinian theorem
   (`ResidueSupport.finite_discrete_of_finiteDimensional`,
   `ResidueSupport.hasCoveringDimLE_zero_of_finiteDimensional`) on `ℚ_[2] × ℚ_[2]` over the
   complete nontrivially normed nonarchimedean field `ℚ_[2]` (`ℚ_[2] × ℚ_[2]` is split and reduced,
   though the theorem itself requires neither): the spectrum is nonempty, finite, discrete, and of
   covering dimension `≤ 0`.
-/

open HigherToposTheory HigherToposTheory.BoundedSpectrum

/-- Concrete discrete two-point spectrum on `ℚ × ℚ` over trivially valued `ℚ`. -/
noncomputable example : Bool ≃ₜ ProductPoints (trivialLaws ℚ) :=
  product_homeo (trivialLaws ℚ)

/-- The coordinate-swap ring endomorphism of `ℚ × ℚ` is bounded for `productControl` and exchanges
`leftPoint` and `rightPoint` under `pull`. -/
example :
    let l := trivialLaws ℚ
    let swap : ℚ × ℚ →+* ℚ × ℚ := (RingHom.snd ℚ ℚ).prod (RingHom.fst ℚ ℚ)
    have hfac : swap.comp (diagonal ℚ) = diagonal ℚ := by
      ext x <;> rfl
    have hbdd : BoundedMap (productControl l) (productControl l) swap :=
      ⟨1, zero_le_one, fun z => by
        change max (trivialValue ℚ z.2) (trivialValue ℚ z.1) ≤
          1 * max (trivialValue ℚ z.1) (trivialValue ℚ z.2)
        rw [one_mul, max_comm]⟩
    pull swap hfac hbdd (leftPoint l) = rightPoint l ∧
      pull swap hfac hbdd (rightPoint l) = leftPoint l := by
  intro l swap hfac hbdd
  constructor <;> (apply Subtype.ext; funext z; rfl)

/-- On `ℚ × ℚ`, clipping at `(1/2)^0 = 1` merges both points on `(1, 0)`, while clipping at
`(1/2)^3 = 1/8` separates them. -/
example :
    let l := trivialLaws ℚ
    clipped (diagonal ℚ) _ (productControl l) (1 / 2) ((1, 0), 0) (leftPoint l) =
        clipped (diagonal ℚ) _ (productControl l) (1 / 2) ((1, 0), 0) (rightPoint l) ∧
      clipped (diagonal ℚ) _ (productControl l) (1 / 2) ((1, 0), 3) (leftPoint l) ≠
        clipped (diagonal ℚ) _ (productControl l) (1 / 2) ((1, 0), 3) (rightPoint l) := by
  change max ((1 / 2 : ℝ) ^ 0) (trivialValue ℚ 1) = max ((1 / 2 : ℝ) ^ 0) (trivialValue ℚ 0) ∧
    max ((1 / 2 : ℝ) ^ 3) (trivialValue ℚ 1) ≠ max ((1 / 2 : ℝ) ^ 3) (trivialValue ℚ 0)
  norm_num [trivialValue, max_def]

/-- Split zero-dimensional spectrum on `Fin 3 → K` for any control `N`: finite, discrete, and
covering dimension `≤ 0`. -/
example {K : Type*} [CommRing K] (v : K → ℝ) (N : Control (Fin 3 → K)) :
    Finite (Points (Pi.constRingHom (Fin 3) K) v N) ∧
      DiscreteTopology (Points (Pi.constRingHom (Fin 3) K) v N) ∧
      HasCoveringDimLE (Points (Pi.constRingHom (Fin 3) K) v N) 0 := by
  have h1 := ResidueSupport.finite_discrete_of_joint_nilpotence
    (ι := Pi.constRingHom (Fin 3) K) (v := v)
    (fun i : Fin 3 => Pi.evalRingHom (fun _ => K) i)
    (fun _ => rfl)
    (fun a ha => by have : a = 0 := funext ha; rw [this]; exact IsNilpotent.zero) N
  have h2 := ResidueSupport.hasCoveringDimLE_zero_of_joint_nilpotence
    (ι := Pi.constRingHom (Fin 3) K) (v := v)
    (fun i : Fin 3 => Pi.evalRingHom (fun _ => K) i)
    (fun _ => rfl)
    (fun a ha => by have : a = 0 := funext ha; rw [this]; exact IsNilpotent.zero) N
  exact ⟨h1.1, h1.2, h2⟩

/-- Nonreduced input test: `2 ∈ ZMod 4` is nonzero and nilpotent, hence killed by every normalized
multiplicative seminorm. -/
example {p : ZMod 4 → ℝ} (L : Laws (RingHom.id (ZMod 4)) p p) :
    (2 : ZMod 4) ≠ 0 ∧ p 2 = 0 := by
  constructor
  · decide
  · exact ResidueSupport.nil_eval L (show IsNilpotent (2 : ZMod 4) from ⟨2, by decide⟩)

/-- Nonempty split test of the general finite-dimensional Artinian theorem
(`ResidueSupport.finite_discrete_of_finiteDimensional`,
`ResidueSupport.hasCoveringDimLE_zero_of_finiteDimensional`) over the complete nontrivially
normed nonarchimedean field `ℚ_[2]`: `ℚ_[2] × ℚ_[2]` is split and reduced, the `2`-adic absolute
value satisfies `Laws` giving a real point in `Points (algebraMap ℚ_[2] (ℚ_[2] × ℚ_[2])) norm N`,
and the spectrum is finite, discrete, and has covering dimension `≤ 0`. -/
example :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let l : Laws (RingHom.id ℚ_[2]) (fun c => ‖c‖) (fun c => ‖c‖) :=
      ⟨norm_nonneg, norm_zero, norm_one, norm_mul, norm_neg,
        Padic.nonarchimedean, fun _ => rfl⟩
    let N : Control (ℚ_[2] × ℚ_[2]) := productControl l
    Nonempty (Points (algebraMap ℚ_[2] (ℚ_[2] × ℚ_[2])) (fun c => ‖c‖) N) ∧
      Finite (Points (algebraMap ℚ_[2] (ℚ_[2] × ℚ_[2])) (fun c => ‖c‖) N) ∧
      DiscreteTopology (Points (algebraMap ℚ_[2] (ℚ_[2] × ℚ_[2])) (fun c => ‖c‖) N) ∧
      HasCoveringDimLE (Points (algebraMap ℚ_[2] (ℚ_[2] × ℚ_[2])) (fun c => ‖c‖) N) 0 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let l : Laws (RingHom.id ℚ_[2]) (fun c => ‖c‖) (fun c => ‖c‖) :=
    ⟨norm_nonneg, norm_zero, norm_one, norm_mul, norm_neg,
      Padic.nonarchimedean, fun _ => rfl⟩
  let N : Control (ℚ_[2] × ℚ_[2]) := productControl l
  have hfd := ResidueSupport.finite_discrete_of_finiteDimensional (K := ℚ_[2])
    (A := ℚ_[2] × ℚ_[2]) N
  have hdim := ResidueSupport.hasCoveringDimLE_zero_of_finiteDimensional (K := ℚ_[2])
    (A := ℚ_[2] × ℚ_[2]) N
  exact ⟨⟨leftPoint l⟩, hfd.1, hfd.2, hdim⟩
