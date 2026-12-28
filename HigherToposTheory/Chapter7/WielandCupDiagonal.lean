module

public import HigherToposTheory.Chapter7.WielandAWTop
public import HigherToposTheory.Chapter7.WielandPointAction
public import HigherToposTheory.Chapter7.WielandPointRepresentative
import HigherToposTheory.Chapter7.WielandTowerClasses

/-!
# The cup square of a pointed representative

For HTT Warning 7.2.2.31, two representatives of the same pointed class
can be joined relative to the vertex. This lets the cup product of two
representatives of the fundamental class reduce to the top square.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X : SSet.{0}} {n : ℕ}

/-- Equal pointed classes admit a cylinder fixed at the chosen vertex. -/
theorem pointRep_rel_of_eq (x : X _⦋0⦌) (f g : X ⟶ EM n)
    (hf : f.app _ x = zeroVertex (ZMod 2) n)
    (hg : g.app _ x = zeroVertex (ZMod 2) n)
    (h : pointRep x f hf = pointRep x g hg) : RelCylinder (.ofSimplex x) f g := by
  let u := RelativeMorphism.ofSimplex₀ f x (zeroVertex (ZMod 2) n) hf
  let v := RelativeMorphism.ofSimplex₀ g x (zeroVertex (ZMod 2) n) hg
  exact (RelCylinder.iff_homotopy u v).mpr (homotopy_of_class_eq u v h)

/-- The cup square represents the top pointed Steenrod square, including in degree zero. -/
theorem cup_diagonal (x : X _⦋0⦌) (f : X ⟶ EM n)
    (hf : f.app _ x = zeroVertex (ZMod 2) n)
    (hc : (cupKCocycles f f).app _ x = zeroVertex (ZMod 2) (n + n)) :
    pointRep x (cupKCocycles f f) hc = pointSqLinear x n n (pointRep x f hf) := by
  revert hc
  rw [← steenrodSq_top_cup]
  intro hc
  exact (pointedSquares_sq x n n (pointRep x f hf)).symm

end HigherToposTheory.WielandTower
