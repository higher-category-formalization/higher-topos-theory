module

public import HigherToposTheory.Chapter7.WielandCycleProductData
public import HigherToposTheory.Chapter7.WielandCycleLinear
import HigherToposTheory.Chapter7.WielandZeroTestSlice
import Mathlib.Data.Fintype.BigOperators

/-! # Evaluating pointed cohomology on a finite cycle paired with a vertex -/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.ZeroTest

open GridPath GridCycle SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} {n : ℕ}

/-- A cycle in `X` paired with a vertex in `Y` defines a linear functional
on pointed cohomology of the product for any choice of basepoint. -/
theorem paired (s : Finset (X _⦋n + 1⦌)) (hs : CycleProduct.Closed s)
    (v : Y _⦋0⦌) (w : (X ⊗ Y) _⦋0⦌) :
    ∃ L : PointH w (n + 1) →ₗ[ZMod 2] ZMod 2,
      ∀ (f : X ⊗ Y ⟶ EM (n + 1)) (hf : f.app _ w = zeroVertex (ZMod 2) (n + 1)),
        L (pointRep w f hf) =
          ∑ u ∈ s, emEval f (shuffle (p := n + 1) (q := 0) u v (first (n + 1) 0)) := by
  obtain ⟨j, hj⟩ := slice X v
  simp only [← Finset.sum_coe_sort s]
  apply exists_cycle_linear (m := n) w (fun u : s =>
    shuffle (p := n + 1) (q := 0) u.val v (first (n + 1) 0))
  intro c
  simpa only [← Finset.sum_coe_sort s, Category.assoc, emEval_comp, hj] using hs (j ≫ c)

end HigherToposTheory.WielandTower.ZeroTest
