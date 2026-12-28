module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Axis retractions for the shuffle cycle

The two retractions onto the coordinate axes commute because either composite
sets both coordinates to the chosen vertices.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridCycle

variable {X Y : SSet.{0}}

/-- Replace the first coordinate by the vertex `x`. -/
@[expose] def U (x : X _⦋0⦌) (Y : SSet.{0}) : X ⊗ Y ⟶ X ⊗ Y :=
  lift (SSet.const x) (snd X Y)

/-- Replace the second coordinate by the vertex `y`. -/
@[expose] def V (X : SSet.{0}) (y : Y _⦋0⦌) : X ⊗ Y ⟶ X ⊗ Y :=
  lift (fst X Y) (SSet.const y)

theorem commute (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    U x Y ≫ V X y = V X y ≫ U x Y := rfl

theorem idemU (x : X _⦋0⦌) (Y : SSet.{0}) : U x Y ≫ U x Y = U x Y := rfl

theorem idemV (X : SSet.{0}) (y : Y _⦋0⦌) : V X y ≫ V X y = V X y := rfl

end HigherToposTheory.WielandTower.GridCycle
