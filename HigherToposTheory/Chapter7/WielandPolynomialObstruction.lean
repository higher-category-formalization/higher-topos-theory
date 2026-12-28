module

public import HigherToposTheory.Chapter7.WielandFiniteExtension
public import HigherToposTheory.Chapter7.WielandPolynomialSquares
public import Mathlib.Algebra.Module.Pi

/-!
# Linear obstructions to polynomial extension

For the Sullivan approach to
[HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
each homogeneous value in the polynomial target is a single binary coefficient.
The source actions need not satisfy the Adem relations.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

local notation "F" => ZMod 2

variable {M N : SquareAction}

/-- The linear part of a polynomial extension constraint on raw assignments. -/
def Constraint.polynomialLhs (c : Constraint M N) (i : M.Hom N) :
    (∀ n, N.grade n → F) →ₗ[F] F :=
  let coeffAt (n : ℕ) (x : N.grade n) : (∀ d, N.grade d → F) →ₗ[F] F :=
    (LinearMap.proj (R := F) (φ := fun _ => F) x).comp
      (LinearMap.proj (R := F) (φ := fun d => N.grade d → F) n)
  match c with
  | .add n x y => coeffAt n (x + y) - (coeffAt n x + coeffAt n y)
  | .smul n a x => coeffAt n (a • x) - a • coeffAt n x
  | .sq k n x => coeffAt (n + k) (N.sq k n x) - (n.choose k : F) • coeffAt n x
  | .restrict n x => coeffAt n (i.map n x)

/-- Only the restriction equations prescribe an inhomogeneous term. -/
def Constraint.polynomialRhs (c : Constraint M N) (f : M.Hom polynomial) : F :=
  match c with
  | .restrict n x => f.map n x
  | _ => 0

/-- The scalar equation is equivalent to the original constraint, even before
the assignment is known to be linear. -/
theorem Constraint.holds_iff_polynomial_eq (c : Constraint M N) (i : M.Hom N)
    (f : M.Hom polynomial) (v : ∀ n, N.grade n → F) :
    c.Holds i f v ↔ c.polynomialLhs i v = c.polynomialRhs f := by
  cases c with
  | restrict => rfl
  | add | smul | sq => exact sub_eq_zero.symm

end HigherToposTheory.WielandUnstableSquares
