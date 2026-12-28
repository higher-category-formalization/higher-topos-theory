module

public import HigherToposTheory.Chapter7.WielandCyclicLoops
public import HigherToposTheory.Chapter7.WielandGEMKan
public import HigherToposTheory.Chapter7.WielandLoopBridgeConverse
public import HigherToposTheory.Chapter7.WielandLoopNaturality

/-!
# Recovering a coordinate from a cyclic loop class

For the connecting classes in the tower of HTT Warning 7.2.2.31, projection
preserves the homotopy relative to both ends and the basepoint path.
-/

public section

open CategoryTheory MonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod

/-- If a pushed loop class is represented by a cyclic tuple, each evaluated
coordinate is homotopic to its specified representative relative to the loop sides. -/
theorem cyclicLoopClass_coordinate {ι : Type} (d : ι → ℕ) {Y : SSet.{0}} (y : Y _⦋0⦌)
    (g : Y ⟶ gem d) (hg : g.app _ y = gemPoint d) (l : PMap b2 (loopPoint y))
    (a : PositiveTuple (fun i => d i - 1))
    (h : pushClass (loopMap g _ _ hg) (loopMap_point g _ _ hg) l.homotopyClass =
      cyclicLoopClass d a) (i : ι) :
    RelCylinder (loopSides b2) (l.map ▷ Δ[1] ≫ loopEval y ≫ g ≫ gemProjection d i)
      (cyclicLoopCoordinate (d i) (a i)) := by
  have := gem_kanComplex d
  rw [pushClass_mk] at h
  have H := loopSides_of_homotopyClass_eq _ (cyclicLoopMap d a) h
  rw [RelativeMorphism.ofSimplex₀_map, loopMap_loopEval, cyclicLoopMap_eval] at H
  simpa only [Category.assoc, gemLift_projection] using H.postcomp (gemProjection d i)

end HigherToposTheory.WielandTower
