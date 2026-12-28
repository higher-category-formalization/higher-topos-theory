module

public import HigherToposTheory.Chapter7.WielandUnaryFirstSquare

/-!
# Suspension of the first Steenrod square

For HTT Warning 7.2.2.31, stability lets the degree-one calculation detect
the first square of the fundamental class in every positive degree.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Suspension carries the first square to the first square one degree lower. -/
theorem unary_first_suspends (n : ℕ) :
    unarySuspension n (n+1) (unaryFirstSquare (n+1)) = unaryFirstSquare n := by
  have h := unarySuspension_square (n := n) (k := n)
    (pointRep (zeroVertex (ZMod 2) (n+1)) (𝟙 (EM (n+1))) rfl) 1
  rw [unarySuspension_fundamental] at h
  exact h

/-- The first square is a square word of length one in every generator degree. -/
theorem unary_first_span (n : ℕ) : UnarySquareSpan n (n+1) (unaryFirstSquare n) :=
  .square 1 .fundamental

end HigherToposTheory.WielandTower
