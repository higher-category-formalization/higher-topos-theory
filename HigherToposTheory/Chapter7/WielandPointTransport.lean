module

public import HigherToposTheory.Chapter7.WielandPointAction
public import HigherToposTheory.Chapter7.WielandPointRepresentative

/-!
# Transporting pointed squares in the Wieland tower

Above the shift, a realized square has target degree `k + i - t`, while
the pointed action lands in degree `k - t + i`. Transporting the target
of the simplicial map transports its pointed class by the same equality.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X : SSet.{0}} (x : X _⦋0⦌) {n : ℕ} (f : X ⟶ EM n)
    (hf : f.app _ x = zeroVertex (ZMod 2) n) (i m : ℕ) (he : n + i = m)

include hf in
/-- The square remains pointed after identifying its target degree. -/
theorem pointRep_sq_point :
    (f ≫ steenrodSq i n ≫ eqToHom (congrArg EM he)).app _ x = zeroVertex (ZMod 2) m := by
  subst m
  exact (congrArg ((steenrodSq i n).app _) hf).trans (steenrodSq_point i n)

/-- The transported composite represents the corresponding pointed square. -/
theorem pointRep_sq
    (hp : (f ≫ steenrodSq i n ≫ eqToHom (congrArg EM he)).app _ x = zeroVertex (ZMod 2) m) :
    pointRep x (f ≫ steenrodSq i n ≫ eqToHom (congrArg EM he)) hp =
      (he ▸ (pointedSquares x).sq i n (pointRep x f hf) : PointH x m) := by
  subst m
  exact (pointedSquares_sq x i n (pointRep x f hf)).symm

end HigherToposTheory.WielandTower
