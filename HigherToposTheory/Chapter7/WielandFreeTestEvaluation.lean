module

public import Mathlib.Algebra.Module.Pi
public import HigherToposTheory.Chapter7.WielandFreeTestPairing

/-!
# Evaluation on all finite mod-two cycles

For the unshifted comparison in HTT Warning 7.2.2.31, only the individual
cycles need finite support. The simplicial set may have infinitely many simplices.
-/

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.FreeTest

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {x : X _⦋0⦌} {n : ℕ}

/-- Evaluate a positive-degree pointed class on every finite cycle of its degree. -/
public noncomputable def ev (x : X _⦋0⦌) (n : ℕ) :
    PointH x (n + 1) →ₗ[ZMod 2] (Cycles X n → ZMod 2) :=
  LinearMap.pi fun s ↦ (pairing x n s).choose

/-- On a pointed representative, evaluation sums the cocycle over the cycle. -/
public theorem ev_rep (f : X ⟶ EM (n + 1)) (hf : f.app _ x = zeroVertex (ZMod 2) (n + 1))
    (s : Cycles X n) : ev x n (pointRep x f hf) s = ∑ i ∈ s.val, emEval f i :=
  (pairing x n s).choose_spec f hf

end HigherToposTheory.WielandTower.FreeTest
