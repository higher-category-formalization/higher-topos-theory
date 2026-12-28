module

public import HigherToposTheory.Chapter7.WielandLoopCoboundary

/-!
# Primitives on the universal cochain space

Pull back a pointed operation along the universal coboundary. A primitive
is relative when it vanishes on the whole cocycle fiber.
-/

@[expose] public section

open CategoryTheory Simplicial SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {n k : ℕ}

/-- A pointed primitive of the pullback along the universal coboundary. -/
structure UniversalPrimitive (f : EM (n+1) ⟶ EM (k+1))
    (u : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k) : Prop where
  zero : coZero (X := cochains (ZMod 2) n) n ≫ u = coZero k
  boundary : u ≫ coboundaryToCocycles (ZMod 2) k = coboundaryToCocycles (ZMod 2) n ≫ f

/-- A primitive that is strictly zero on the cocycle fiber. -/
def HasRelativePrimitive (f : EM (n+1) ⟶ EM (k+1)) : Prop :=
  ∃ u : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k,
    (cocycles (ZMod 2) n).ι ≫ u = coZero k ∧
      u ≫ coboundaryToCocycles (ZMod 2) k = coboundaryToCocycles (ZMod 2) n ≫ f

end HigherToposTheory.WielandTower
