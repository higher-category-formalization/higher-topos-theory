module

public import HigherToposTheory.Chapter7.WielandLoopCoboundary

/-!
# Free nullhomotopy of the loop coboundary

The additivity argument for cohomology suspension in HTT Warning 7.2.2.31
uses two different properties of the loop representatives. A pointed input
gives a loop vanishing on the fixed sides, while the contraction of its
cochain primitive gives a homotopy free to move those sides.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {n : ℕ}

/-- Contract the cochain path freely and apply the coboundary map. -/
theorem free_loop_null (a : X ⟶ EM n) :
    RelCylinder ⊥ (emZero (n + 1)) (loopCoboundary a) := by
  unfold loopCoboundary
  rw [← coZero_comp_coboundary]
  apply RelCylinder.postcomp
  apply relCylinder_coZero
  ext k z
  exact False.elim z.property

/-- A pointed cocycle gives a loop that vanishes on both ends and over the basepoint. -/
theorem loopSides_zero (x : X _⦋0⦌) (a : X ⟶ EM n)
    (ha : a.app _ x = zeroVertex (ZMod 2) n) :
    (loopSides x).ι ≫ loopCoboundary a = emZero (n + 1) :=
  (isLoopAt_iff _ _ _).mp (isLoopAt_loopCoboundary x a ha)

end HigherToposTheory.WielandTower
