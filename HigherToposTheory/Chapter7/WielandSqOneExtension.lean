module

public import HigherToposTheory.Chapter7.WielandFiniteExtension
public import HigherToposTheory.Chapter7.WielandPolynomialSquares
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Extension through the first square

For the polynomial extension problem on the Sullivan route to
[HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
one assignment solves all equations involving only Sq⁰ and Sq¹. This leaves the
systems involving higher squares in `FinitelySolvable` open.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

/-- Allow all linearity and restriction equations, but only Sq⁰ and Sq¹. -/
@[expose] def Constraint.SqAtMostOne {M N : SquareAction} : Constraint M N → Prop
  | .sq k _ _ => k ≤ 1
  | _ => True

private theorem polynomial_sq_one (n : ℕ) (x : ZMod 2) :
    polynomial.sq 1 n x = ((n % 2 : ℕ) : ZMod 2) * x := by
  change (n.choose 1 : ZMod 2) * x = _
  rw [Nat.choose_one_right, ZMod.natCast_mod]

variable {M N : UnstableModule} (i : M.Hom N)
  (hi : ∀ n, Function.Injective (i.map n)) (f : M.Hom polynomialModule)

include hi

/-- Extend independently in even degrees. In odd degrees pull the next functional
back along Sq¹, which acts as the identity on polynomial coefficients there. -/
theorem exists_sq_one_assignment :
    ∃ v : Assignment N.toSquareAction polynomial, ∀ c : Constraint M.toSquareAction N.toSquareAction,
      c.SqAtMostOne → c.Holds i f v := by
  let L (n : ℕ) : N.grade n →ₗ[ZMod 2] ZMod 2 :=
    (f.map n).comp (i.map n).leftInverse
  have ext (n : ℕ) (x : M.grade n) : L n (i.map n x) = f.map n x := by
    exact congrArg (f.map n) (LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (hi n)) x)
  let g (n : ℕ) : N.grade n →ₗ[ZMod 2] ZMod 2 :=
    if n % 2 = 0 then L n else (L (n + 1)).comp (N.sq 1 n)
  refine ⟨fun n => g n, ?_⟩
  intro c hc
  cases c with
  | add n x y => exact map_add (g n) x y
  | smul n a x => exact map_smul (g n) a x
  | restrict n x =>
    change g n (i.map n x) = f.map n x
    by_cases h : n % 2 = 0
    · simpa only [g, ite_eq_left h] using ext n x
    have ho : n % 2 = 1 := by omega
    simp only [g, ite_eq_right h, LinearMap.comp_apply, ← i.comm_sq, ext, f.comm_sq]
    suffices ∀ y : ZMod 2, polynomial.sq 1 n y = y from this (f.map n x)
    intro y
    rw [polynomial_sq_one, ho, Nat.cast_one, one_mul]
  | sq k n x =>
    change k ≤ 1 at hc
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
    · change g n (N.sq 0 n x) = polynomial.sq 0 n (g n x)
      rw [N.sq_zero]
      exact (polynomial.sq_zero n (g n x)).symm
    change g (n + 1) (N.sq 1 n x) = polynomial.sq 1 n (g n x)
    rw [polynomial_sq_one]
    by_cases h : n % 2 = 0
    · have ho : (n + 1) % 2 ≠ 0 := by omega
      simp [g, ho, h, N.adem.sq_one_sq_one]
    · have ho : n % 2 = 1 := by omega
      have he : (n + 1) % 2 = 0 := by omega
      simp [g, ho, he]

/-- Every finite subsystem using only the first two squares is solvable. -/
theorem exists_solution_of_sq_at_most_one (t : Finset (Constraint M.toSquareAction N.toSquareAction))
    (ht : ∀ c ∈ t, c.SqAtMostOne) :
    ∃ v : Assignment N.toSquareAction polynomial, ∀ c ∈ t, c.Holds i f v := by
  obtain ⟨v, hv⟩ := exists_sq_one_assignment i hi f
  exact ⟨v, fun c hc => hv c (ht c hc)⟩

end HigherToposTheory.WielandUnstableSquares
