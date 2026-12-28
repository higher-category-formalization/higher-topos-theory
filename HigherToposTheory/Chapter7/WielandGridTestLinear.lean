module

public import Mathlib.Algebra.Module.Pi
public import HigherToposTheory.Chapter7.WielandGridTestKills
public import HigherToposTheory.Chapter7.WielandCycleLinear

/-!
# Restriction to spherical simplices in positive degree

For the unshifted test related to HTT Warning 7.2.2.31, each spherical simplex
defines a singleton cycle. As in the degree-two test, the product of the
resulting linear functionals allows an arbitrary family of simplices.
-/

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridTest

open GridCycle SimplicialEilenbergMacLane

variable {X : SSet.{0}} {x : X _⦋0⦌} {n : ℕ}

/-- Positive-dimensional simplices whose boundary is constant at the basepoint. -/
public abbrev Sp (x : X _⦋0⦌) (n : ℕ) := {s : X _⦋n + 1⦌ // Sphere x s}

private theorem exists_eval (s : Sp x n) :
    ∃ L : PointH x (n + 1) →ₗ[ZMod 2] ZMod 2,
      ∀ (p : X ⟶ EM (n + 1)) (hp : p.app _ x = zeroVertex (ZMod 2) (n + 1)),
        L (pointRep x p hp) = emEval p s.val := by
  simpa using exists_cycle_linear (m := n) x (fun _ : Unit ↦ s.val)
    (by simpa using kills s.property)

/-- Evaluate a pointed class on all spherical simplices of its degree. -/
public noncomputable def res (x : X _⦋0⦌) (n : ℕ) :
    PointH x (n + 1) →ₗ[ZMod 2] (Sp x n → ZMod 2) :=
  LinearMap.pi fun s ↦ (exists_eval s).choose

/-- Restriction on a pointed representative is cocycle evaluation. -/
public theorem res_rep (p : X ⟶ EM (n + 1)) (hp : p.app _ x = zeroVertex (ZMod 2) (n + 1))
    (s : Sp x n) : res x n (pointRep x p hp) s = emEval p s.val :=
  (exists_eval s).choose_spec p hp

end HigherToposTheory.WielandTower.GridTest
