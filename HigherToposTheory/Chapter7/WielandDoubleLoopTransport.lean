module

public import HigherToposTheory.Chapter7.WielandLoopPullback
public import HigherToposTheory.Chapter7.WielandRelativeSides
import HigherToposTheory.Chapter7.WielandDoubleLoopConverse
import HigherToposTheory.Chapter7.WielandLoopRepresent

/-!
# Transporting coboundary loops along a relative cylinder

For the double-loop comparison in HTT Warning 7.2.2.31, the second loop
must preserve the entire boundary of the first. Represent the universal
coboundary loop once and evaluate the induced homotopy of loop families.
-/

public section

open CategoryTheory Simplicial MonoidalCategory SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {m : ℕ} {A : X.Subcomplex} {a b : X ⟶ EM m}

/-- Looping fixes both ends and the cylinder over the prescribed restriction,
even when that restriction is nonzero. -/
theorem RelCylinder.loopCoboundary_relative (h : RelCylinder A a b) :
    RelCylinder (relativeSides A) (loopCoboundary a) (loopCoboundary b) := by
  have e := isLoopAt_loopCoboundary (zeroVertex (ZMod 2) m) (𝟙 (EM m)) rfl
  have H := (h.postcomp (loopOfCylinder _ _ e.1 e.2.1)).loopEval
  simpa only [comp_whiskerRight, Category.assoc, loopOfCylinder_eval,
    comp_loopCoboundary, Category.comp_id] using H

end HigherToposTheory.WielandTower
