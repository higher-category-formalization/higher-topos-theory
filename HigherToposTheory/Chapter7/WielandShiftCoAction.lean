module

public import HigherToposTheory.Chapter7.WielandStrictTranslation

/-!
# Cocycle translations on cochains

On each simplex, cocycles act freely on cochains and preserve the fibers
of the universal coboundary.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)
local notation "D" => coboundaryToCocycles (ZMod 2)

variable {n : ℕ} (i : SimplexCategoryᵒᵖ) (x : (C n).obj i)

/-- Successive translations add their cocycles. -/
theorem shiftCo_assoc (c d : (EM n).obj i) :
    (shiftCo n).app i ((shiftCo n).app i (x, c), d) =
      (shiftCo n).app i (x, (emAdd (fst _ _) (snd _ _) : EM n ⊗ EM n ⟶ EM n).app i (c, d)) := by
  apply Subtype.ext
  exact add_assoc x.val c.val.val d.val.val

/-- A translated cochain determines the translating cocycle. -/
theorem shiftCo_injective :
    Function.Injective (fun c : (EM n).obj i => (shiftCo n).app i (x, c)) := by
  intro c d h
  have he : x.val + c.val.val = x.val + d.val.val := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext (add_left_cancel he))

/-- Translation by a cocycle leaves the coboundary unchanged. -/
theorem shiftCo_boundary (c : (EM n).obj i) :
    (D n).app i ((shiftCo n).app i (x, c)) = (D n).app i x := by
  have h : shiftCo n ≫ D n = fst _ _ ≫ D n := by
    rw [shiftCo, coSum_coboundary, Category.assoc, cocycles_ι_coboundary,
      comp_emZero, emAdd_emZero]
  exact congrArg (fun f : C n ⊗ EM n ⟶ EM (n + 1) => f.app i (x, c)) h

end HigherToposTheory.WielandTower
