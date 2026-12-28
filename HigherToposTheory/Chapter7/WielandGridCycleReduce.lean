module

public import HigherToposTheory.Chapter7.WielandCochainSum

/-!
# Reducing mod-two cochains along two axes

For the grid cycle, the two endomorphisms collapse the respective factors
to their basepoints. Including the composite makes the four terms cancel
in pairs on either axis.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridCycle

open SimplicialEilenbergMacLane

/-- Normalized mod-two cochains of degree `m` on `Z`. -/
abbrev C (Z : SSet.{0}) (m : ℕ) := Z ⟶ cochains (ZMod 2) m

variable {Z : SSet.{0}} {m : ℕ}

/-- Add the pullbacks along both endomorphisms and their composite. -/
@[expose] def red (A B : Z ⟶ Z) (c : C Z m) : C Z m :=
  coSum (coSum (coSum c (A ≫ c)) (B ≫ c)) ((A ≫ B) ≫ c)

/-- Evaluate the reduction on a simplex, applying `A` before `B` in the last term. -/
theorem red_apply (A B : Z ⟶ Z) (c : C Z m) (w : Z _⦋m⦌) :
    ((red A B c).app _ w).1 (𝟙 _) =
      (c.app _ w).1 (𝟙 _) + (c.app _ (A.app _ w)).1 (𝟙 _) +
      (c.app _ (B.app _ w)).1 (𝟙 _) + (c.app _ (B.app _ (A.app _ w))).1 (𝟙 _) := rfl

end HigherToposTheory.WielandTower.GridCycle
