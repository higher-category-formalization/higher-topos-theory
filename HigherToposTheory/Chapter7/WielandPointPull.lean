module

public import HigherToposTheory.Chapter7.WielandForgetPoint

/-!
# Pullback of pointed cocycle classes in the Wieland tower

Precomposition preserves homotopies relative to the basepoint. Forgetting
the basepoint commutes with this pullback in every degree.
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X Y : SSet.{0}} {x : X _⦋0⦌} {y : Y _⦋0⦌} (f : PMap x y) (n : ℕ)

/-- Pull back a pointed mod-two cocycle class along a pointed simplicial map. -/
noncomputable def pointPull (a : PointH y n) : PointH x n :=
  a.precomp f (by simp)

/-- On representatives, pullback is composition of pointed maps. -/
theorem pointPull_mk (g : PMap y (zeroVertex (ZMod 2) n)) :
    pointPull f n g.homotopyClass = (f.comp g (by simp)).homotopyClass := rfl

/-- Forgetting the basepoint intertwines pointed and ordinary pullback. -/
theorem forgetPoint_pull (a : PointH y n) :
    forgetPoint x n (pointPull f n a) = mod2CohomologyMap f.map n (forgetPoint y n a) :=
  Quot.inductionOn a fun _ ↦ rfl

end HigherToposTheory.WielandTower
