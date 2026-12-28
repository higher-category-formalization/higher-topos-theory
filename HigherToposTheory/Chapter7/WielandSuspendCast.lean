module

public import HigherToposTheory.Chapter7.WielandUnarySuspends
public import HigherToposTheory.Chapter7.WielandSquareShift
import HigherToposTheory.Chapter7.WielandPointTransport

/-!
# Shifted squares on pointed representatives

For HTT Warning 7.2.2.31, the upper class in the suspension comparison
needs the successor last in the target degree of the square.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The shifted square preserves the zero vertex. -/
theorem shiftedSq_point (i k : ℕ) :
    (shiftedSq i k).app _ (zeroVertex (ZMod 2) (k + 1)) = zeroVertex (ZMod 2) (k + i + 1) :=
  pointRep_sq_point (zeroVertex (ZMod 2) (k + 1)) (𝟙 (EM (k + 1))) rfl i _
    (Nat.add_right_comm k 1 i)

/-- Postcomposition with the shifted square represents the pointed square
transported to the degree used by loop coboundaries. -/
theorem pointRep_shiftedSq {X : SSet.{0}} (x : X _⦋0⦌) {k : ℕ}
    (f : X ⟶ EM (k + 1)) (hf : f.app _ x = zeroVertex (ZMod 2) (k + 1)) (i : ℕ)
    (hs : (f ≫ shiftedSq i k).app _ x = zeroVertex (ZMod 2) (k + i + 1)) :
    pointRep x (f ≫ shiftedSq i k) hs =
      cast (congrArg (PointH x) (Nat.add_right_comm k 1 i))
        (pointSqLinear x i (k + 1) (pointRep x f hf)) := by
  refine (pointRep_sq x f hf i _ (Nat.add_right_comm k 1 i) hs).trans ?_
  have transport (m : ℕ) (e : k + 1 + i = m) (a : PointH x (k + 1 + i)) :
      (e ▸ a : PointH x m) = cast (congrArg (PointH x) e) a := by
    subst m
    rfl
  exact transport _ (Nat.add_right_comm k 1 i) _

end HigherToposTheory.WielandTower
