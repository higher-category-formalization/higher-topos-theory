module

public import HigherToposTheory.Chapter7.WielandCupFreeNull
public import HigherToposTheory.Chapter7.WielandFreeLoopNull

/-!
# Cup products on the universal coboundary loop

For HTT Warning 7.2.2.31, the first pointed factor vanishes on the loop
sides. It therefore keeps the product fixed there while the second factor
contracts freely.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The pullback of a pointed cup product is null relative to the loop sides. -/
theorem loop_cup_zero {n p q : ℕ} (f : EM (n + 1) ⟶ EM p) (g : EM (n + 1) ⟶ EM q)
    (hf : f.app _ (zeroVertex (ZMod 2) (n + 1)) = zeroVertex (ZMod 2) p)
    (hg : g.app _ (zeroVertex (ZMod 2) (n + 1)) = zeroVertex (ZMod 2) q) :
    RelCylinder (loopSides (zeroVertex (ZMod 2) n)) (emZero (p + q))
      (loopCoboundary (𝟙 (EM n)) ≫ cupKCocycles f g) := by
  rw [precomp_cup]
  apply cup_free_null
  · rw [← Category.assoc, loopSides_zero _ _ rfl, emZero, SSet.const_comp, hf, emZero]
  · have h := (free_loop_null (𝟙 (EM n))).postcomp g
    rw [emZero, SSet.const_comp, hg] at h
    exact h

end HigherToposTheory.WielandTower
