module

public import Mathlib.Algebra.Module.Pi
public import HigherToposTheory.Chapter7.WielandTwoRankCycle
public import HigherToposTheory.Chapter7.WielandCycleLinear

/-!
# Restriction to spherical two-simplices

For the degree-two test in HTT Warning 7.2.2.31, each spherical simplex
defines a singleton cycle. Taking the product of its evaluation maps
requires no finiteness assumption on the family of simplices.
-/

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.TwoRank

open SimplicialEilenbergMacLane SquareProbe

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- Two-simplices whose edges are constant at the basepoint. -/
public abbrev Sp (x : X _⦋0⦌) := {s : X _⦋2⦌ // Spherical x s}

private theorem exists_eval (s : Sp x) :
    ∃ L : PointH x 2 →ₗ[ZMod 2] ZMod 2,
      ∀ (p : X ⟶ EM 2) (hp : p.app _ x = zeroVertex (ZMod 2) 2),
        L (pointRep x p hp) = emEval p s.val := by
  simpa using exists_cycle_linear (m := 1) x (fun _ : Unit ↦ s.val)
    (by simpa using kills s.property)

/-- Evaluate a pointed degree-two class on all spherical two-simplices. -/
public noncomputable def res (x : X _⦋0⦌) : PointH x 2 →ₗ[ZMod 2] (Sp x → ZMod 2) :=
  LinearMap.pi fun s ↦ (exists_eval s).choose

/-- Restriction on a pointed representative is cocycle evaluation. -/
public theorem res_rep (p : X ⟶ EM 2) (hp : p.app _ x = zeroVertex (ZMod 2) 2)
    (s : Sp x) : res x (pointRep x p hp) s = emEval p s.val :=
  (exists_eval s).choose_spec p hp

end HigherToposTheory.WielandTower.TwoRank
