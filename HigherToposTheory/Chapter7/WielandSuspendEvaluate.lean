module

public import HigherToposTheory.Chapter7.WielandCylinderAdd
public import HigherToposTheory.Chapter7.WielandLoopPullback
public import HigherToposTheory.Chapter7.WielandRelativeComposition
public import HigherToposTheory.Chapter7.WielandRelativeLoopSum
public import HigherToposTheory.Chapter7.WielandRelativeSidesPoint

/-!
# Evaluating a suspension comparison on pointed cocycles

For HTT Warning 7.2.2.31, pull the universal comparison back to a pointed
source. On a sum we can start with the sum of the two loop representatives
while keeping both ends and the basepoint path fixed.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {n k : ℕ}

/-- Evaluate the suspension comparison on a pointed cocycle. -/
theorem suspend_evaluate (x : X _⦋0⦌) (a : X ⟶ EM n)
    (ha : a.app _ x = zeroVertex (ZMod 2) n)
    (f : EM (n+1) ⟶ EM (k+1)) (g : EM n ⟶ EM k)
    (H : RelCylinder (loopSides (zeroVertex (ZMod 2) n))
      (loopCoboundary (𝟙 (EM n)) ≫ f) (loopCoboundary g)) :
    RelCylinder (loopSides x) (loopCoboundary a ≫ f) (loopCoboundary (a ≫ g)) := by
  have h := H.precomp_loopSides a ha
  rw [← Category.assoc, comp_loopCoboundary, Category.comp_id, comp_loopCoboundary] at h
  exact h

/-- Evaluate on a sum, adding the loops before applying the higher operation. -/
theorem suspend_evaluate_sum (x : X _⦋0⦌) (a b : X ⟶ EM n)
    (ha : a.app _ x = zeroVertex (ZMod 2) n) (hb : b.app _ x = zeroVertex (ZMod 2) n)
    (f : EM (n+1) ⟶ EM (k+1)) (g : EM n ⟶ EM k)
    (H : RelCylinder (loopSides (zeroVertex (ZMod 2) n))
      (loopCoboundary (𝟙 (EM n)) ≫ f) (loopCoboundary g)) :
    RelCylinder (loopSides x) (emAdd (loopCoboundary a) (loopCoboundary b) ≫ f)
      (loopCoboundary (emAdd a b ≫ g)) := by
  have hs := relative_loopCoboundary_add (.ofSimplex x) a b
    (by rw [Subcomplex.ofSimplex_ι, const_comp, ha]; rfl)
    (by rw [Subcomplex.ofSimplex_ι, const_comp, hb]; rfl)
  rw [relativeSides_ofSimplex] at hs
  exact (hs.postcomp f).symm_trans_kan (suspend_evaluate x (emAdd a b) (emAdd_point ha hb) f g H)

end HigherToposTheory.WielandTower
