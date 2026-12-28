module

public import HigherToposTheory.Chapter7.WielandPolynomialExtension
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Polynomial extension from finite windows of squares

For the Sullivan approach to [HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
operations into one common degree let us solve a finite system using a single
linear functional in that degree, together with a separate functional in degree zero.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

/-- Natural operations into degree `D` that reproduce the polynomial square
coefficients for inputs and outputs in the positive window through `B`. -/
structure WindowOps (B D : ℕ) where
  op : ∀ (M : UnstableModule) (n : ℕ), M.grade n →ₗ[ZMod 2] M.grade D
  natural : ∀ {M N : UnstableModule} (f : M.Hom N) (n : ℕ) (x : M.grade n),
    op N n (f.map n x) = f.map D (op M n x)
  normalized : ∀ n, 0 < n → n ≤ B → ∀ x : ZMod 2, op polynomialModule n x = x
  compatible : ∀ (M : UnstableModule) (n k : ℕ), 0 < n → n + k ≤ B → ∀ x : M.grade n,
    op M (n + k) (M.sq k n x) = (n.choose k : ZMod 2) • op M n x

/-- A common output degree for each positive window suffices for injectivity.
The operations and the extending functionals need not agree between windows. -/
theorem polynomial_injective_of_windows
    (h : ∀ B : ℕ, 0 < B → Nonempty (WindowOps B (2^B))) :
    ∀ M N : UnstableModule, ∀ i : M.Hom N, (∀ n, Function.Injective (i.map n)) →
      ∀ f : M.Hom polynomialModule,
        ∃ g : N.Hom polynomialModule, ∀ n x, g.map n (i.map n x) = f.map n x := by
  apply polynomialModule_injective_iff_finitelySolvable.mpr
  intro M N i hi f t
  let degree : Constraint M.toSquareAction N.toSquareAction → ℕ
    | .add n _ _ | .smul n _ _ | .restrict n _ => n
    | .sq k n _ => n + k
  let B := max 1 (t.sup degree)
  obtain ⟨w⟩ := h B (le_max_left 1 _)
  let L (n : ℕ) : N.grade n →ₗ[ZMod 2] ZMod 2 :=
    (f.map n).comp (i.map n).leftInverse
  have ext (n : ℕ) (x : M.grade n) : L n (i.map n x) = f.map n x :=
    congrArg (f.map n) (LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (hi n)) x)
  let g (n : ℕ) : N.grade n →ₗ[ZMod 2] ZMod 2 :=
    if 0 < n then (L (2^B)).comp (w.op N n) else L n
  refine ⟨fun n => g n, ?_⟩
  intro c hc
  have bound : degree c ≤ B := (Finset.le_sup hc).trans (le_max_right _ _)
  cases c with
  | add n x y => exact map_add (g n) x y
  | smul n a x => exact map_smul (g n) a x
  | restrict n x =>
    change g n (i.map n x) = f.map n x
    by_cases hn : 0 < n
    · simp only [g, ite_eq_left hn, LinearMap.comp_apply, w.natural i, ext, ← w.natural f]
      exact w.normalized n hn bound (f.map n x)
    · simpa only [g, ite_eq_right hn] using ext n x
  | sq k n x =>
    change g (n + k) (N.sq k n x) = polynomial.sq k n (g n x)
    by_cases hn : 0 < n
    · change g (n + k) (N.sq k n x) = (n.choose k : ZMod 2) • g n x
      simp only [g, ite_eq_left hn, ite_eq_left (Nat.add_pos_left hn k), LinearMap.comp_apply,
        w.compatible N n k hn bound, map_smul]
    · obtain rfl := Nat.eq_zero_of_not_pos hn
      cases k with
      | zero =>
        rw [N.sq_zero]
        exact (polynomial.sq_zero 0 (g 0 x)).symm
      | succ k =>
        rw [N.unstable (Nat.succ_pos k), map_zero]
        exact (polynomial.unstable (Nat.succ_pos k) (g 0 x)).symm

end HigherToposTheory.WielandUnstableSquares
