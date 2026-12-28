module

public import HigherToposTheory.Chapter7.WielandSuspendedAdditive

/-!
# Top squares and primitive unary operations

For HTT Warning 7.2.2.31, a top square preserves the primitive equation.
To recover the equation for a root, we need injectivity on the product
where the two universal inputs live.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "z" => zeroVertex (ZMod 2)
variable {n j : ℕ}

private theorem pull_top_square {X : SSet.{0}} {x : X _⦋0⦌}
    (f : PMap x (z n)) (b : PointH (z n) j) :
    pointPullLinear f (j + j) (pointSqLinear (z n) j j b) =
      pointSqLinear x j j (pointPullLinear f j b) :=
  (pointedPullHom f).comm_sq j j b

private theorem top_square_add {X : SSet.{0}} {x : X _⦋0⦌} (a b : PointH x j) :
    pointSqLinear x j j (a + b) = pointSqLinear x j j a + pointSqLinear x j j b :=
  map_add _ a b

/-- The top square of a primitive class is primitive. -/
theorem UnaryPrimitive.top_square {b : PointH (z n) j} (hb : UnaryPrimitive b) :
    UnaryPrimitive (pointSqLinear (z n) j j b) := by
  simp only [UnaryPrimitive]
  erw [pull_top_square, pull_top_square, pull_top_square]
  erw [← top_square_add]
  exact congrArg (pointSqLinear (X := EM n ⊗ EM n) (z n, z n) j j) hb

/-- Injectivity on the product lets us cancel the top square in the primitive equation. -/
theorem primitive_of_top_square
    (hi : Function.Injective (pointSqLinear (X := EM n ⊗ EM n) (z n, z n) j j))
    (b : PointH (z n) j) (hb : UnaryPrimitive (pointSqLinear (z n) j j b)) :
    UnaryPrimitive b := by
  simp only [UnaryPrimitive] at hb
  erw [pull_top_square, pull_top_square, pull_top_square] at hb
  apply hi
  erw [top_square_add]
  exact hb

end HigherToposTheory.WielandTower
