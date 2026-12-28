module

public import HigherToposTheory.Chapter7.WielandCochainNull
public import HigherToposTheory.Chapter7.WielandEMAdd

/-!
# Closed endpoints of cochain paths

A lift through the coboundary fibration ends in the cocycle subcomplex
when the projected path ends at zero.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {m : ℕ}

/-- A closed cochain factors through the cocycle inclusion. -/
theorem exists_endpointCycle (u : X ⟶ cochains (ZMod 2) m)
    (hu : u ≫ coboundaryToCocycles (ZMod 2) m = emZero (m + 1)) :
    ∃ c : X ⟶ EM m, c ≫ (cocycles (ZMod 2) m).ι = u := by
  refine ⟨Subcomplex.lift u ?_, rfl⟩
  rw [← fiber_coboundaryToCocycles]
  exact SimplicialHomotopyGroup.range_le_fiber u hu

/-- The factorization preserves a specified zero value at the basepoint. -/
theorem exists_endpointCycle_pointed (x : X _⦋0⦌) (u : X ⟶ cochains (ZMod 2) m)
    (hu : u ≫ coboundaryToCocycles (ZMod 2) m = emZero (m + 1))
    (hx : u.app _ x = (coZero m).app _ x) :
    ∃ c : X ⟶ EM m, c.app _ x = zeroVertex (ZMod 2) m ∧
      c ≫ (cocycles (ZMod 2) m).ι = u := by
  obtain ⟨c, rfl⟩ := exists_endpointCycle u hu
  exact ⟨c, Subtype.ext hx, rfl⟩

/-- The included cocycle has zero coboundary. -/
theorem cocycles_ι_coboundary (m : ℕ) :
    (cocycles (ZMod 2) m).ι ≫ coboundaryToCocycles (ZMod 2) m = emZero (m + 1) := by
  have h := SimplicialHomotopyGroup.fiber_ι_comp
    (p := coboundaryToCocycles (ZMod 2) m) (b := zeroVertex (ZMod 2) (m + 1))
  rw [fiber_coboundaryToCocycles] at h
  exact h

/-- The zero cochain projects to the zero cocycle in the next degree. -/
theorem coZero_comp_coboundary (m : ℕ) :
    coZero (X := X) m ≫ coboundaryToCocycles (ZMod 2) m = emZero (m + 1) := by
  change (emZero m ≫ (cocycles (ZMod 2) m).ι) ≫ _ = _
  rw [Category.assoc, cocycles_ι_coboundary, comp_emZero]

end HigherToposTheory.WielandTower
