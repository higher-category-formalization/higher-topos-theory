module

public import HigherToposTheory.Chapter7.WielandTowerPointClasses

/-!
# Pointed classes of rigid maps

When every pointed homotopy has equal endpoints, each pointed class has a
unique representative. This requires no fibrancy assumption on the target.
-/

@[expose] public section

open SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

variable {X Y : SSet.{0}} {x : X _⦋0⦌} {y : Y _⦋0⦌}

/-- Recover a pointed map from its class when pointed homotopies force equality. -/
def rigidClassEquiv (h : ∀ {f g : PMap x y}, f.Homotopy g → f = g) :
    PClass x y ≃ PMap x y where
  toFun := Quot.lift id (fun _ _ ⟨H⟩ ↦ h H)
  invFun f := f.homotopyClass
  left_inv c := by
    obtain ⟨f, rfl⟩ := c.eq_homotopyClass
    rfl
  right_inv _ := rfl

/-- The inverse to passage to classes computes on representatives. -/
@[simp] theorem rigidClassEquiv_mk (h : ∀ {f g : PMap x y}, f.Homotopy g → f = g)
    (f : PMap x y) : rigidClassEquiv h f.homotopyClass = f := rfl

end HigherToposTheory.WielandTower
