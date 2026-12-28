module

public import HigherToposTheory.Chapter7.WielandLoopReflection
public import HigherToposTheory.Chapter7.WielandSquareCylinder
import HigherToposTheory.Chapter7.WielandCyclicSquare
import HigherToposTheory.Chapter7.WielandRelativeComposition

/-!
# Desuspending a square in the Wieland tower

For HTT Warning 7.2.2.31, compare two pointed desuspensions by comparing
their coboundary loops relative to both ends and the basepoint path.
-/

@[expose] public noncomputable section

open CategoryTheory Simplicial SSet MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Any pointed desuspension of the shifted square represents the square
of the original desuspension, including when the lower degree is zero. -/
theorem desuspend_square {X : SSet.{0}} (x : X _⦋0⦌) (i n : ℕ)
    (H : X ⊗ Δ[1] ⟶ EM (n + 1)) (J : X ⊗ Δ[1] ⟶ EM (n + i + 1))
    (a : X ⟶ EM n) (b : X ⟶ EM (n + i))
    (ha : a.app _ x = zeroVertex (ZMod 2) n)
    (hb : b.app _ x = zeroVertex (ZMod 2) (n + i))
    (hH : RelCylinder (loopSides x) H (loopCoboundary a))
    (hJ : RelCylinder (loopSides x) J (loopCoboundary b))
    (hs : RelCylinder (loopSides x) (H ≫ shiftedSq i n) J) :
    RelCylinder (.ofSimplex x) b (a ≫ steenrodSq i n) := by
  refine relCylinder_of_loopCoboundary x _ _ hb ?_ ?_
  · exact (congrArg ((steenrodSq i n).app _) ha).trans (steenrodSq_point i n)
  · exact (hs.trans_kan hJ).symm_trans_kan
      ((hH.postcomp (shiftedSq i n)).trans_kan (loopCoboundary_shiftedSq i x a ha))

end HigherToposTheory.WielandTower
