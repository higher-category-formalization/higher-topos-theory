module

public import HigherToposTheory.Chapter7.WielandUnarySuspends
import HigherToposTheory.Chapter7.WielandSuspendCast
import HigherToposTheory.Chapter7.WielandSquareCylinder
import HigherToposTheory.Chapter7.WielandRelativeComposition

/-!
# Suspension commutes with Steenrod squares

For HTT Warning 7.2.2.31, postcompose the suspension homotopy with the
shifted square and compare the result with the loop of the lower square.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Squaring both operations preserves suspension, including in lower degree zero. -/
theorem UnarySuspends.square {n k : ℕ}
    {a : PointH (zeroVertex (ZMod 2) (n + 1)) (k + 1)}
    {b : PointH (zeroVertex (ZMod 2) n) k}
    (h : UnarySuspends a b) (i : ℕ) :
    UnarySuspends (n := n) (k := k + i)
      (cast (congrArg (PointH (zeroVertex (ZMod 2) (n + 1))) (Nat.add_right_comm k 1 i))
        (pointSqLinear _ i (k + 1) a)) (pointSqLinear _ i k b) := by
  obtain ⟨f, g, hf, hg, rfl, rfl, H⟩ := h
  refine ⟨f ≫ shiftedSq i k, g ≫ steenrodSq i k,
    (congrArg ((shiftedSq i k).app _) hf).trans (shiftedSq_point i k),
    (congrArg ((steenrodSq i k).app _) hg).trans (steenrodSq_point i k),
    pointRep_shiftedSq _ f hf i _, rfl, ?_⟩
  rw [← Category.assoc]
  exact (H.postcomp (shiftedSq i k)).trans_kan (loopCoboundary_shiftedSq i _ g hg)

end HigherToposTheory.WielandTower
