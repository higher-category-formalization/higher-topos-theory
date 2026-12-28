module

public import HigherToposTheory.Chapter7.WielandCochainDifference

/-!
# Cocycle corrections to a universal primitive

A correction has the same difference as the primitive under every closed
translation. Adding it leaves the coboundary unchanged.
-/

@[expose] public section

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The universal translation difference can be realized by a pointed
cocycle-valued map on the cochain space. -/
def HasTranslationCorrection {n k : ℕ}
    (u : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k) : Prop :=
  ∃ g : cochains (ZMod 2) n ⟶ EM k,
    coZero (X := cochains (ZMod 2) n) n ≫ g = emZero k ∧
    coDifference (g ≫ (cocycles (ZMod 2) k).ι) (fst _ _) (snd _ _) =
      coDifference u (fst _ _) (snd _ _)

end HigherToposTheory.WielandTower
