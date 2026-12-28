module

public import HigherToposTheory.Chapter7.WielandCyclicLoops
public import HigherToposTheory.Chapter7.WielandCyclicLoopSquare
public import HigherToposTheory.Chapter7.WielandLoopNaturality

/-!
# Pointed loop classes after projection and a Steenrod square
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialEilenbergMacLane SimplicialSteenrod

/-- Realize one shifted coefficient as a pointed map into the corresponding loop fiber. -/
def cyclicEMLoop (n : ℕ) (a : {z : ZMod 2 // n - 1 = 0 → z = 0}) :
    PMap b2 (loopPoint (zeroVertex (ZMod 2) n)) :=
  let h := cyclicLoopCoordinate_loop n a
  RelativeMorphism.ofSimplex₀ (loopOfCylinder _ _ h.1 h.2.1) _ _
    (loopOfCylinder_point _ _ h.1 h.2.1 b2 h.2.2)

theorem cyclicEMLoop_eval (n : ℕ) (a : {z : ZMod 2 // n - 1 = 0 → z = 0}) :
    (cyclicEMLoop n a).map ▷ Δ[1] ≫ loopEval (zeroVertex (ZMod 2) n) =
      cyclicLoopCoordinate n a :=
  let h := cyclicLoopCoordinate_loop n a
  loopOfCylinder_eval _ _ h.1 h.2.1

/-- Projection and the square send the class to the binomial multiple in shifted degree. -/
theorem cyclicLoopClass_projection_sq {ι : Type} (d : ι → ℕ) (j : ι) (i : ℕ)
    (a : PositiveTuple (fun k => d k - 1)) (b : {z : ZMod 2 // d j + i - 1 = 0 → z = 0})
    (h : b.val = (Nat.choose (d j - 1) i : ZMod 2) * (a j).val) :
    let f := gemProjection d j ≫ steenrodSq i (d j)
    let x := gemPoint d
    let y := zeroVertex (ZMod 2) (d j + i)
    let hf : f.app _ x = y := steenrodSq_point i (d j)
    pushClass (loopMap f x y hf) (loopMap_point f x y hf) (cyclicLoopClass d a) =
      (cyclicEMLoop (d j + i) b).homotopyClass := by
  intro f x y hf
  apply pushClass_loopMap_of_loopSides f x y hf (cyclicLoopMap d a) (cyclicEMLoop _ b)
  dsimp only [x, y, f]
  rw [← Category.assoc, cyclicLoopMap_eval, cyclicEMLoop_eval, ← Category.assoc,
    gemLift_projection]
  exact cyclicLoopCoordinate_steenrodSq i (d j) (a j) b h

end HigherToposTheory.WielandTower
