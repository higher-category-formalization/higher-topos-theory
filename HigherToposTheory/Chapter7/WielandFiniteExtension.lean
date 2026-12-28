module

public import HigherToposTheory.Chapter7.WielandUnstableSquares

/-!
# Finite extension problems for graded square actions

On the Sullivan route to [HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
the target of interest is the polynomial module over the field of two elements.
The equations also make sense without the Adem relations.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

/-- A candidate value on each homogeneous element, with no laws imposed. -/
abbrev Assignment (N P : SquareAction) := ∀ n, N.grade n → P.grade n

/-- Indices for the individual equations defining an extension from `M` to `N`. -/
inductive Constraint (M N : SquareAction) where
  | add (n : ℕ) (x y : N.grade n)
  | smul (n : ℕ) (a : ZMod 2) (x : N.grade n)
  | sq (k n : ℕ) (x : N.grade n)
  | restrict (n : ℕ) (x : M.grade n)

variable {M N P : SquareAction}

/-- Interpret one equation for an assignment extending `f` along `i`. -/
def Constraint.Holds (c : Constraint M N) (i : M.Hom N) (f : M.Hom P)
    (v : Assignment N P) : Prop :=
  match c with
  | .add n x y => v n (x + y) = v n x + v n y
  | .smul n a x => v n (a • x) = a • v n x
  | .sq k n x => v (n + k) (N.sq k n x) = P.sq k n (v n x)
  | .restrict n x => v n (i.map n x) = f.map n x

/-- Each finite subsystem admits a single assignment satisfying all its equations.
The assignment may depend on the subsystem. -/
def FinitelySolvable (i : M.Hom N) (f : M.Hom P) : Prop :=
  ∀ t : Finset (Constraint M N), ∃ v : Assignment N P, ∀ c ∈ t, c.Holds i f v

end HigherToposTheory.WielandUnstableSquares
