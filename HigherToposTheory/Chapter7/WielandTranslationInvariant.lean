module

public import HigherToposTheory.Chapter7.WielandCochainDifference
public import HigherToposTheory.Chapter7.WielandCochainSumBoundary

/-!
# Cocycle translations and fibers of the universal coboundary

Two cochains in the same fiber differ by a cocycle. Thus translation invariance
gives the equality needed for descent, and every pullback has zero difference.
-/

public section

open CategoryTheory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {n k : ℕ}

/-- A translation-invariant operation agrees on cochains with equal coboundary. -/
theorem invariant_equal_boundaries (a : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k)
    (ha : ∀ (T : SSet.{0}) (x : T ⟶ cochains (ZMod 2) n) (c : T ⟶ EM n),
      coSum x (c ≫ (cocycles (ZMod 2) n).ι) ≫ a = x ≫ a)
    (T : SSet.{0}) (x y : T ⟶ cochains (ZMod 2) n)
    (h : x ≫ coboundaryToCocycles (ZMod 2) n = y ≫ coboundaryToCocycles (ZMod 2) n) :
    x ≫ a = y ≫ a := by
  obtain ⟨c, hc⟩ := exists_cycle_of_same_boundary x y h
  have cancel : coSum x (coSum x y) = coSum (coSum x x) y := by
    ext i t
    apply Subtype.ext
    exact (add_assoc (x.app i t).val (x.app i t).val (y.app i t).val).symm
  rw [← ha T x c, hc, cancel, coSum_self, coZero_coSum]

/-- Pulling an operation back along the universal coboundary kills its translation difference. -/
theorem diff_pullback (a : EM (n + 1) ⟶ cochains (ZMod 2) k) :
    coDifference (coboundaryToCocycles (ZMod 2) n ≫ a) (fst _ _) (snd _ _) = coZero k := by
  rw [coDifference, ← Category.assoc, coSum_coboundary, Category.assoc,
    cocycles_ι_coboundary, comp_emZero, emAdd_emZero, Category.assoc, coSum_self]

end HigherToposTheory.WielandTower
