module

public import HigherToposTheory.Chapter7.WielandCycleProductData
public import HigherToposTheory.Chapter7.WielandCycleLinear
import Mathlib.Data.Fintype.BigOperators

/-! # Pairing pointed cohomology with finite mod-two cycles -/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.FreeTest

open SimplicialEilenbergMacLane

/-- Finite mod-two cycles in degree `n + 1`, with no finiteness assumption on `X`. -/
abbrev Cycles (X : SSet.{0}) (n : ℕ) :=
  {s : Finset (X _⦋n + 1⦌) // CycleProduct.Closed s}

/-- Each finite cycle defines a linear functional by evaluation on representatives. -/
theorem pairing {X : SSet.{0}} (x : X _⦋0⦌) (n : ℕ) (s : Cycles X n) :
    ∃ L : PointH x (n + 1) →ₗ[ZMod 2] ZMod 2,
      ∀ (f : X ⟶ EM (n + 1)) (hf : f.app _ x = zeroVertex (ZMod 2) (n + 1)),
        L (pointRep x f hf) = ∑ i ∈ s.val, emEval f i := by
  simpa only [Finset.sum_coe_sort] using
    exists_cycle_linear (m := n) x (fun i : ↥s.val => i.val)
      (fun c => (s.val.sum_coe_sort _).trans (s.property c))

end HigherToposTheory.WielandTower.FreeTest
