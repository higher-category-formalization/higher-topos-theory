module

public import HigherToposTheory.Chapter7.WielandSuspendedAdditive
public import HigherToposTheory.Chapter7.WielandUnaryDecomposable
import HigherToposTheory.Chapter7.WielandFirstDecomposable
import HigherToposTheory.Chapter7.WielandFundamentalSquare
import HigherToposTheory.Chapter7.WielandPrimitiveLift
import HigherToposTheory.Chapter7.WielandSquareLow

/-!
# Primitive roots in the first product degree

For HTT Warning 7.2.2.31, the classification of decomposables in degree
`2n` supplies a primitive root without any suspension-kernel hypothesis.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "z" => zeroVertex (ZMod 2)

/-- Zero and the fundamental class suffice as primitive roots in degree `n`. -/
theorem first_root {n : ℕ} (hn : 0 < n) (a : PointH (z n) (n+n))
    (ha : UnaryDecomposable n (n+n) a) :
    ∃ b : PointH (z n) n, UnaryPrimitive b ∧ pointSqLinear (z n) n n b = a := by
  rcases (first_decomposable hn a).mp ha with rfl | rfl
  · exact ⟨0, UnarySquareSpan.primitive (.zero n), map_zero _⟩
  · exact ⟨pointRep (z n) (𝟙 (EM n)) rfl, UnarySquareSpan.primitive .fundamental, rfl⟩

/-- Every decomposable in the first product degree is a sum of square words. -/
theorem first_square_span {n : ℕ} (hn : 0 < n) (a : PointH (z n) (n+n))
    (ha : UnaryDecomposable n (n+n) a) : UnarySquareSpan n (n+n) a := by
  obtain ⟨b, _, rfl⟩ := first_root hn a ha
  exact .square n (square_span_low le_rfl b)

end HigherToposTheory.WielandTower
