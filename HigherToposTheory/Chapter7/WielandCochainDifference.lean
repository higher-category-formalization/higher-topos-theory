module

public import HigherToposTheory.Chapter7.WielandUniversalPrimitive
public import HigherToposTheory.Chapter7.WielandCochainSum

/-!
# Differences under translation by a cocycle

For a primitive on the universal cochain space, compare the values on two
inputs differing by a cocycle. Over the field of two elements subtraction
is addition.
-/

@[expose] public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {n k : ℕ}

/-- Difference of the values of a cochain operation under a closed translation. -/
def coDifference (u : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k)
    (x : X ⟶ cochains (ZMod 2) n) (c : X ⟶ EM n) : X ⟶ cochains (ZMod 2) k :=
  coSum (coSum x (c ≫ (cocycles (ZMod 2) n).ι) ≫ u) (x ≫ u)

@[simp]
lemma coZero_coSum (x : X ⟶ cochains (ZMod 2) n) : coSum (coZero n) x = x := by
  ext m a
  apply Subtype.ext
  exact funext fun _ ↦ zero_add _

/-- Restriction commutes with taking the difference under a cocycle translation. -/
lemma comp_coDifference (j : Y ⟶ X) (u : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k)
    (x : X ⟶ cochains (ZMod 2) n) (c : X ⟶ EM n) :
    j ≫ coDifference u x c = coDifference u (j ≫ x) (j ≫ c) := rfl

end HigherToposTheory.WielandTower
