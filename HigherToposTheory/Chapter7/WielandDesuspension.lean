module

public import HigherToposTheory.Chapter7.WielandCyclicLoopCoordinate

/-!
# Desuspending a pointed loop of mod-two cocycles

In positive degrees, choose a cocycle one degree lower whose cochain path
has the prescribed coboundary up to homotopy relative to all three sides.
In degree zero there is no lower factor, and we take the zero map.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} (x : X _⦋0⦌)

/-- The relation between a loop and its desuspended cocycle, including truncation. -/
def Desuspends : (m : ℕ) → (X ⊗ Δ[1] ⟶ EM m) → (X ⟶ EM (m - 1)) → Prop
  | 0, _, c => c = emZero 0
  | _ + 1, H, c => RelCylinder (loopSides x) H (loopCoboundary c)

/-- The chosen lower cocycle is pointed even if its degree is zero. -/
theorem exists_desuspension (m : ℕ) (H : X ⊗ Δ[1] ⟶ EM m)
    (h : IsLoopAt x (zeroVertex (ZMod 2) m) H) :
    ∃ c : X ⟶ EM (m - 1), c.app _ x = zeroVertex (ZMod 2) (m - 1) ∧ Desuspends x m H c := by
  cases m with
  | zero => exact ⟨emZero 0, rfl, rfl⟩
  | succ n => exact exists_loopCoboundary x H h

end HigherToposTheory.WielandTower
