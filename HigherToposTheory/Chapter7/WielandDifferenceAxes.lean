module

public import HigherToposTheory.Chapter7.WielandCochainDifference

/-!
# Vanishing of the cochain difference on the two axes

At the zero cochain, translation by a cocycle stays in the cocycle fiber.
Translation by the zero cocycle leaves every cochain unchanged.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {n k : ℕ}

/-- A relative primitive has zero difference at the zero cochain. -/
theorem UniversalPrimitive.difference_left {f : EM (n + 1) ⟶ EM (k + 1)}
    {u : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k} (hu : UniversalPrimitive f u)
    (hr : (cocycles (ZMod 2) n).ι ≫ u = coZero k) (c : X ⟶ EM n) :
    coDifference u (coZero n) c = coZero k := by
  have hzero : coZero (X := X) n ≫ u = coZero k :=
    congrArg (fun g ↦ coZero (X := X) n ≫ g) hu.zero
  rw [coDifference, coZero_coSum, Category.assoc, hr, hzero, coSum_coZero]
  rfl

/-- Translation by zero gives zero difference for any cochain operation. -/
theorem coDifference_right (u : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k)
    (x : X ⟶ cochains (ZMod 2) n) :
    coDifference u x (emZero n) = coZero k := by
  change coSum (coSum x (coZero n) ≫ u) (x ≫ u) = coZero k
  rw [coSum_coZero, coSum_self]

end HigherToposTheory.WielandTower
