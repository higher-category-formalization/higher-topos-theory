module

public import HigherToposTheory.Chapter7.WielandCochainSum
public import HigherToposTheory.Chapter7.WielandEndpointCycle

/-!
# Comparing cochain lifts in the Wieland tower

Two lifts of the same coboundary sum to a cocycle over ℤ/2. Applied on a
cylinder, this compares a lifted homotopy with the chosen cochain path.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {m : ℕ}

/-- Taking the coboundary of a cochain sum adds the resulting cocycles. -/
theorem coSum_coboundary (a b : X ⟶ cochains (ZMod 2) m) :
    coSum a b ≫ coboundaryToCocycles (ZMod 2) m =
      emAdd (a ≫ coboundaryToCocycles (ZMod 2) m) (b ≫ coboundaryToCocycles (ZMod 2) m) := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (Subtype.ext ?_))
  exact cobdry_add (a.app n x).1 (b.app n x).1

/-- The sum of two mod-two cochains with equal coboundary factors through the cocycles. -/
theorem exists_cycle_of_same_boundary (a b : X ⟶ cochains (ZMod 2) m)
    (h : a ≫ coboundaryToCocycles (ZMod 2) m = b ≫ coboundaryToCocycles (ZMod 2) m) :
    ∃ c : X ⟶ EM m, c ≫ (cocycles (ZMod 2) m).ι = coSum a b := by
  apply exists_endpointCycle
  rw [coSum_coboundary, h, emAdd_self]

end HigherToposTheory.WielandTower
