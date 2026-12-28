module

public import HigherToposTheory.Chapter7.WielandDesuspension
public import HigherToposTheory.Chapter7.WielandLoopUnitCoordinate

/-!
# Desuspending through the Wieland loop unit

For HTT Warning 7.2.2.31, represent each coordinate of a pointed loop
by pulling back the universal loop, relative to both ends and the basepoint.
-/

public section

open CategoryTheory MonoidalCategory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- A loop in degree zero is constant. In degree one the desuspended cocycle
can take different values on components away from the basepoint. -/
theorem exists_loopUnitCoordinate {X : SSet.{0}} (x : X _⦋0⦌) (m : ℕ)
    (H : X ⊗ Δ[1] ⟶ EM m) (h : IsLoopAt x (zeroVertex (ZMod 2) m) H) :
    ∃ c : X ⟶ EM (m - 1), c.app _ x = zeroVertex (ZMod 2) (m - 1) ∧
      RelCylinder (loopSides x) H (c ▷ Δ[1] ≫ loopUnitCoordinate m) := by
  obtain ⟨c, hc, hd⟩ := exists_desuspension x m H h
  refine ⟨c, hc, ?_⟩
  cases m with
  | zero =>
    rw [cylinder_em_zero H h.1, loopUnitCoordinate, comp_emZero]
    exact RelCylinder.refl _ _
  | succ n =>
    change X ⟶ EM n at c
    rw [loopUnitCoordinate, comp_loopCoboundary, Category.comp_id c]
    exact hd

end HigherToposTheory.WielandTower
