module

public import Examples.WielandUnstableSquares
import Mathlib.Algebra.BigOperators.Pi

/-!
# Polynomial extension along a split inclusion

For the Sullivan approach to HTT Warning 7.2.2.31, compare a genuine direct sum
with the weak action adjoining a generator in degree two.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

abbrev polynomialDoubleAction : SquareAction where
  grade n := polynomial.grade n × polynomial.grade n
  sq i n := (polynomial.sq i n).prodMap (polynomial.sq i n)
  sq_zero n y := Prod.ext (polynomial.sq_zero n y.1) (polynomial.sq_zero n y.2)
  unstable h y := Prod.ext (polynomial.unstable h y.1) (polynomial.unstable h y.2)

private theorem double_composite (a b n d : ℕ) (e : n + b + a = d)
    (y : polynomialDoubleAction.grade n) :
    polynomialDoubleAction.composite a b n d e y =
      (polynomial.composite a b n d e y.1, polynomial.composite a b n d e y.2) := by
  subst d
  rfl

/-- Two polynomial summands with componentwise squares. -/
def polynomialDouble : UnstableModule where
  toSquareAction := polynomialDoubleAction
  adem := by
    intro a b hab n y
    apply Prod.ext
    · rw [Prod.fst_sum]
      simp only [double_composite]
      exact polynomial_adem a b hab n y.1
    · rw [Prod.snd_sum]
      simp only [double_composite]
      exact polynomial_adem a b hab n y.2

def polynomialInl : polynomialModule.Hom polynomialDouble where
  map _ := LinearMap.inl _ _ _
  comm_sq i n _ := Prod.ext rfl (map_zero (polynomial.sq i n)).symm

def polynomialFst : polynomialDouble.Hom polynomialModule where
  map _ := LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)
  comm_sq _ _ _ := rfl

def polynomialId : polynomialModule.Hom polynomialModule where
  map _ := LinearMap.id
  comm_sq _ _ _ := rfl

theorem polynomialInl_injective (n : ℕ) : Function.Injective (polynomialInl.map n) :=
  fun _ _ h => congrArg Prod.fst h

/-- The second summand supplies a vector outside the image in every degree. -/
theorem polynomialInl_not_surjective (n : ℕ) : ¬ Function.Surjective (polynomialInl.map n) := by
  intro h
  obtain ⟨y, hy⟩ := h (0, monomial n)
  exact (one_ne_zero (α := ZMod 2)) (congrArg Prod.snd hy.symm)

/-- Projection extends the identity and detects every basis monomial. -/
theorem polynomial_split_extension :
    (∀ n y, polynomialFst.map n (polynomialInl.map n y) = polynomialId.map n y) ∧
    ∀ n, polynomialFst.map n (polynomialInl.map n (monomial n)) ≠ 0 :=
  ⟨fun _ _ => rfl, fun _ => one_ne_zero (α := ZMod 2)⟩

/-- Even nonlinear assignments fail these two equations on the weak action. -/
theorem incompatible_values (v : ∀ n, enlarged.grade n → polynomial.grade n)
    (hr : v 3 (inclusion.map 3 (monomial 3)) = monomial 3)
    (hs : v 3 (enlarged.sq 1 2 x) = polynomial.sq 1 2 (v 2 x)) : False := by
  rw [sq_one_x, hr] at hs
  change (1 : ZMod 2) = (↑(Nat.choose 2 1) : ZMod 2) • (v 2 x : ZMod 2) at hs
  rw [show (↑(Nat.choose 2 1) : ZMod 2) = 0 by decide, zero_smul] at hs
  exact (one_ne_zero (α := ZMod 2)) hs

end HigherToposTheory.WielandUnstableSquares
