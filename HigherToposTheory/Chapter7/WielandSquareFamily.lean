module

public import HigherToposTheory.Chapter7.WielandLoopReduction
public import HigherToposTheory.Chapter7.WielandSquareCommonBoundary
public import HigherToposTheory.Chapter7.WielandSquareCylinder
import HigherToposTheory.Chapter7.WielandRelativeComposition

/-!
# Simultaneous desuspension of corrected Steenrod squares

For the mapping fiber in the Wieland tower (HTT Warning 7.2.2.31), the two
paths agree on the loop sides. Their sum is therefore a pointed loop even
when the common restriction is nonzero.
-/

public section

open CategoryTheory Simplicial SSet MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- A single pointed desuspension of the sum realizes every sum of shifted
squares by its Steenrod squares, including in lower degree zero. -/
theorem exists_square_desuspensions {X : SSet.{0}} (x : X _⦋0⦌) (n : ℕ)
    (a b : X ⊗ Δ[1] ⟶ EM (n + 1)) (h : (loopSides x).ι ≫ a = (loopSides x).ι ≫ b) :
    ∃ c : X ⟶ EM n, c.app _ x = zeroVertex (ZMod 2) n ∧
      RelCylinder (loopSides x) (emAdd a b) (loopCoboundary c) ∧
      ∀ i : ℕ, RelCylinder (loopSides x) (emAdd (a ≫ shiftedSq i n) (b ≫ shiftedSq i n))
        (loopCoboundary (c ≫ steenrodSq i n)) := by
  have hloop : IsLoopAt x (zeroVertex (ZMod 2) (n + 1)) (emAdd a b) := by
    rw [isLoopAt_iff, comp_emAdd, h]
    exact emAdd_self _
  obtain ⟨c, hc, hrel⟩ := exists_loopCoboundary x (emAdd a b) hloop
  refine ⟨c, hc, hrel, fun i ↦ ?_⟩
  exact (shiftedSq_add_of_eq (loopSides x) i n a b h).symm_trans_kan
    ((hrel.postcomp (shiftedSq i n)).trans_kan (loopCoboundary_shiftedSq i x c hc))

end HigherToposTheory.WielandTower
