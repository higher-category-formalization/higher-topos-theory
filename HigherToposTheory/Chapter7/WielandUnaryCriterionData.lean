module

public import HigherToposTheory.Chapter7.WielandZeroTestApplication
public import HigherToposTheory.Chapter7.WielandUnaryGenerated

/-!
# Pointed cohomology conditions for the unshifted Wieland comparison

For HTT Warning 7.2.2.31, separate the restriction on pointed cohomology
from the unary generation hypothesis used in the converse.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.UnaryCriterion

variable {X : SSet.{0}}

/-- Pointed mod-two cohomology is supported in at most one degree and has rank at most one. -/
@[expose] def Concentrated (x : X _⦋0⦌) : Prop :=
  (∃ d : ℕ, ∀ k : ℕ, k ≠ d → Subsingleton (PointH x k)) ∧
    ∀ k : ℕ, Module.rank (ZMod 2) (PointH x k) ≤ 1

/-- Require unary generation only in positive input degrees with a nonzero pointed class. -/
@[expose] def SupportedUnary (x : X _⦋0⦌) : Prop :=
  ∀ d : ℕ, 0 < d → Nontrivial (PointH x d) → ∀ k a, UnaryGenerated d k a

end HigherToposTheory.WielandTower.UnaryCriterion
