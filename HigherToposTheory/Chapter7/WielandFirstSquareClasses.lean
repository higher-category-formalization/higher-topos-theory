module

public import HigherToposTheory.Chapter7.WielandBitAlternative
public import HigherToposTheory.Chapter7.WielandFirstSquareNonzero
public import HigherToposTheory.Chapter7.WielandFirstSquareStable
public import HigherToposTheory.Chapter7.WielandPrimitiveLift

/-!
# Classification by the first Steenrod square

For HTT Warning 7.2.2.31, the nonvanishing of the first square identifies
the unique nonzero class allowed by the single-bit bound. This gives the
two cases needed to test suspension in consecutive generator degrees.
-/

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {n : ℕ}

/-- In degree `n + 1`, the only nonzero class is the first square of the generator. -/
theorem unary_first_classes (hn : 0 < n) (a : PointH (zeroVertex (ZMod 2) n) (n + 1)) :
    a = 0 ∨ a = unaryFirstSquare n :=
  bit_alternative a (unaryFirstSquare n) (unary_first_nonzero hn)

/-- Square words span all classes one degree above a positive generator. -/
theorem unary_first_classes_span (hn : 0 < n) (a : PointH (zeroVertex (ZMod 2) n) (n + 1)) :
    UnarySquareSpan n (n + 1) a := by
  rcases unary_first_classes hn a with rfl | rfl
  · exact .zero _
  · exact unary_first_span n

/-- Every class one degree above a positive generator is primitive. -/
theorem unary_first_classes_primitive (hn : 0 < n) (a : PointH (zeroVertex (ZMod 2) n) (n + 1)) :
    UnaryPrimitive a :=
  (unary_first_classes_span hn a).primitive

end HigherToposTheory.WielandTower
