module

public import HigherToposTheory.Chapter7.WielandPointGroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Separating pointed cohomology classes

For the cycle detection argument in HTT Warning 7.2.2.31, the choice of a
functional requires no finiteness assumption on the simplicial set.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.CycleDetect

variable {X : SSet.{0}} {x : X _⦋0⦌} {n : ℕ}

/-- A linear functional detects any nonzero pointed class of positive degree. -/
theorem separate (a : PointH x (n + 1)) (h : a ≠ 0) :
    ∃ L : PointH x (n + 1) →ₗ[ZMod 2] ZMod 2, L a = 1 :=
  Module.Projective.exists_dual_eq_one (ZMod 2) h

end HigherToposTheory.WielandTower.CycleDetect
