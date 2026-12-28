module

public import HigherToposTheory.Chapter7.WielandFiniteExtension
public import HigherToposTheory.Chapter7.WielandPolynomialSquares
public import Mathlib.Algebra.Module.Pi

import HigherToposTheory.Chapter7.WielandFiniteDuality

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

/-- A map to the polynomial action extends exactly when no finite binary combination
of the constraints cancels on every assignment but has right hand side one.
This applies in particular to maps of unstable modules into `polynomialModule`. -/
theorem polynomial_extension_iff_no_obstruction (i : M.Hom N) (f : M.Hom polynomial) :
    (∃ g : N.Hom polynomial, ∀ n x, g.map n (i.map n x) = f.map n x) ↔
      ¬ ∃ (t : Finset (Constraint M N)) (w : ↥t → F),
        (∀ v : ∀ n, N.grade n → F, ∑ c, w c * c.val.polynomialLhs i v = 0) ∧
          ∑ c, w c * c.val.polynomialRhs f = 1 := by
  let : ∀ n, Finite (polynomial.grade n) := fun _ => inferInstanceAs (Finite F)
  rw [← finitelySolvable_iff_exists_extension, not_exists]
  refine forall_congr' fun t => ?_
  rw [← finite_system_iff_no_obstruction (C := ↥t)
    (fun c => c.val.polynomialLhs i) (fun c => c.val.polynomialRhs f)]
  refine exists_congr fun v => ?_
  rw [Subtype.forall]
  exact forall_congr' fun c => forall_congr' fun _ => c.holds_iff_polynomial_eq i f v

end HigherToposTheory.WielandUnstableSquares
