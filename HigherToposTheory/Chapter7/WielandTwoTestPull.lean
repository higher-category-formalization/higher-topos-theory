module

public import HigherToposTheory.Chapter7.WielandSumTestApplication

/-!
# Pointed representatives on the two factors

For HTT Warning 7.2.2.31, these formulas express the factors in
`SumTest.external` by cocycles on the square of the input.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.TwoTest

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SimplicialEilenbergMacLane

variable {X : SSet.{0}} {x : X _⦋0⦌} {n : ℕ}

/-- Pullback along the first projection precomposes the representative with `fst`. -/
theorem pull_left (p : X ⟶ EM n) (hp : p.app _ x = zeroVertex (ZMod 2) n) :
    pointPullLinear (SumTest.left x) n (pointRep x p hp) =
      pointRep (X := X ⊗ X) ⟨x, x⟩ (fst X X ≫ p) hp :=
  pointPull_mk (SumTest.left x) n (RelativeMorphism.ofSimplex₀ p x _ hp)

/-- Pullback along the second projection precomposes the representative with `snd`. -/
theorem pull_right (p : X ⟶ EM n) (hp : p.app _ x = zeroVertex (ZMod 2) n) :
    pointPullLinear (SumTest.right x) n (pointRep x p hp) =
      pointRep (X := X ⊗ X) ⟨x, x⟩ (snd X X ≫ p) hp :=
  pointPull_mk (SumTest.right x) n (RelativeMorphism.ofSimplex₀ p x _ hp)

end HigherToposTheory.WielandTower.TwoTest
