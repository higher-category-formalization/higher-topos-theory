module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The prime-two square actions in the Wieland example

The rank-one extension problem on the Sullivan route to
[HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754)
requires the Adem relations. We separate the linear version of the weaker
[exploratory hypotheses](https://github.com/windshower/higher-topos-theory/blob/29051becda9a93a5f753cb6021046f37f846d779/verification/WielandHandoff/exploratory/ClassifyingSteenrodAction.lean#L4118-L4130)
from this additional law so that the distinction can be tested on a fixed action.
See `Examples/WielandUnstableSquares.lean` for the obstruction.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

/-- Small graded vector spaces with linear squares, identity and instability. -/
structure SquareAction where
  grade : ℕ → Type
  [group : ∀ n, AddCommGroup (grade n)]
  [vector : ∀ n, Module (ZMod 2) (grade n)]
  sq : ∀ i n : ℕ, grade n →ₗ[ZMod 2] grade (n + i)
  sq_zero : ∀ n x, sq 0 n x = x
  unstable : ∀ {i n}, n < i → ∀ x, sq i n x = 0

attribute [instance] SquareAction.group SquareAction.vector

/-- Degree-preserving linear maps commuting with every square. -/
structure SquareAction.Hom (M N : SquareAction) where
  map : ∀ n, M.grade n →ₗ[ZMod 2] N.grade n
  comm_sq : ∀ i n x, map (n + i) (M.sq i n x) = N.sq i n (map n x)

/-- Evaluate the right square first and transport to the common output degree. -/
def SquareAction.composite (M : SquareAction) (a b n d : ℕ) (h : n + b + a = d)
    (x : M.grade n) : M.grade d :=
  h ▸ M.sq a (n + b) (M.sq b n x)

/-- The mod-two Adem relations for every inadmissible pair.
The bound on `j` gives `j < b` and `2*j ≤ a`, so neither lower index nor
upper index of the binomial coefficient underflows. -/
def SquareAction.Adem (M : SquareAction) : Prop :=
  ∀ a b : ℕ, a < 2 * b → ∀ n (x : M.grade n),
    M.sq a (n + b) (M.sq b n x) =
      ∑ j : Fin (a / 2 + 1),
        ((b - j.val - 1).choose (a - 2 * j.val) : ZMod 2) •
          M.composite (a + b - j.val) j.val n (n + b + a) (by
            omega) x

/-- An unstable module over the mod-two Steenrod algebra. -/
structure UnstableModule extends SquareAction where
  adem : toSquareAction.Adem

/-- The relations impose no additional conditions on morphisms. -/
abbrev UnstableModule.Hom (M N : UnstableModule) :=
  M.toSquareAction.Hom N.toSquareAction

/-- The pair (1,1) has only the term with coefficient `choose 0 1 = 0`. -/
theorem SquareAction.Adem.sq_one_sq_one {M : SquareAction} (h : M.Adem)
    (n : ℕ) (x : M.grade n) : M.sq 1 (n + 1) (M.sq 1 n x) = 0 := by
  simpa [Nat.choose] using h 1 1 (by decide) n x

end HigherToposTheory.WielandUnstableSquares
