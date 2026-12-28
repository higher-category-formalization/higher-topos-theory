module

public import HigherToposTheory.Chapter7.WielandDoubleValue
public import HigherToposTheory.Chapter7.WielandDoubleCoefficient

/-!
# Testing free operations on double loops

For HTT Warning 7.2.2.31, test the same shifted product map on all double
loop representatives, fixing both interval boundaries and the basepoint.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod WielandUnstableSquares.TensorResolution

variable {ι : Type} (d : ι → ℕ) (t : ℕ)

/-- Assemble the double loops in the shifted product, including truncated factors. -/
def doubleInput (a : DoubleTuple d t) : (B2 ⊗ Δ[1]) ⊗ Δ[1] ⟶ gem (fun i => d i - t) :=
  gemLift _ (fun i => doubleLoopCoordinate (d i - t) (a i))

theorem doubleInput_projection (a : DoubleTuple d t) (i : ι) :
    doubleInput d t a ≫ gemProjection (fun j => d j - t) i =
      doubleLoopCoordinate (d i - t) (a i) :=
  gemLift_projection _ _ i

theorem doubleInput_sides (a : DoubleTuple d t) :
    (relativeSides (loopSides b2)).ι ≫ doubleInput d t a =
      SSet.const (gemPoint (fun i => d i - t)) :=
  (gemHomEquiv _ _).injective (funext fun i => doubleLoopCoordinate_sides (d i - t) (a i))

/-- The chosen map reads the twice-shifted value relative to all sides. -/
def DoubleTest (k : ℕ) (v : (freeOn d).grade k) (q : gem (fun i => d i - t) ⟶ EM (k - t)) :
    Prop :=
  ∀ a : DoubleTuple d t, RelCylinder (relativeSides (loopSides b2)) (doubleInput d t a ≫ q)
    (doubleLoopCoordinate (k - t) (doubleValue d t k v a))

end HigherToposTheory.WielandTower
