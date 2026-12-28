module

public import HigherToposTheory.Chapter7.WielandPointGroup
public import HigherToposTheory.Chapter7.WielandPointSquare

/-!
# Linear square operations on pointed cocycle classes

The comparison with ordinary cohomology detects equality, including in
degree zero. It transfers additivity and instability to the actual pointed
maps used by the free resolution.
-/

@[expose] public noncomputable section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod WielandUnstableSquares

variable {X : SSet.{0}} (x : X _⦋0⦌)

/-- Pointed postcomposition with the simplicial square, as a linear map. -/
def pointSqLinear (i n : ℕ) : PointH x n →ₗ[ZMod 2] PointH x (n + i) :=
  let f : PointH x n →+ PointH x (n + i) :=
    { toFun := pointSq x i n
      map_zero' := by
        apply forgetPoint_injective x (n + i)
        rw [forgetPoint_sq, show forgetPoint x n 0 = 0 from map_zero (forgetPointLinear x n),
          map_zero]
        exact (map_zero (forgetPointLinear x (n + i))).symm
      map_add' := by
        intro a b
        apply forgetPoint_injective x (n + i)
        rw [forgetPoint_sq, show forgetPoint x n (a + b) = forgetPoint x n a + forgetPoint x n b from
          forgetPoint_add x n a b,
          map_add]
        rw [← forgetPoint_sq, ← forgetPoint_sq]
        exact (map_add (forgetPointLinear x (n + i)) _ _).symm }
  f.toZModLinearMap 2

/-- The square action on pointed homotopy classes before imposing Adem relations. -/
def pointedSquares : SquareAction where
  grade := PointH x
  sq := pointSqLinear x
  sq_zero n a := by
    apply forgetPoint_injective x n
    exact (forgetPoint_sq x 0 n a).trans (mod2CohomologySq_zero X n _)
  unstable := by
    intro i n h a
    apply forgetPoint_injective x (n + i)
    exact (forgetPoint_sq x i n a).trans
      ((mod2CohomologySq_of_gt X h _).trans (map_zero (forgetPointLinear x (n + i))).symm)

/-- Each pointed class is detected by its underlying ordinary cohomology class. -/
def forgetPointHom : (pointedSquares x).Hom (ordinarySquares X) where
  map := forgetPointLinear x
  comm_sq := forgetPoint_sq x

theorem pointedSquares_sq (i n : ℕ) (a : PointH x n) :
    (pointedSquares x).sq i n a = pushClass (steenrodSq i n) (steenrodSq_point i n) a :=
  rfl

end HigherToposTheory.WielandTower
