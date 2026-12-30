module

import HigherToposTheory.Chapter1.HomotopyGroupLocalSystem

/-! Transport in the source local system preserves and reflects membership
in the kernel of the homomorphism induced by a continuous map. -/

open HigherToposTheory CategoryTheory
open scoped Topology Topology.Homotopy

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}

example (F : C(X, Y)) (j : ℕ) (γ : Path x y) (a : π_ (j + 1) X x) :
    homotopyGroupMap F y j
      ((homotopyGroupLocalSystem X j).map (FundamentalGroupoid.fromPath ⟦γ⟧) a) = 1 ↔
        homotopyGroupMap F x j a = 1 := by
  change homotopyGroupMap F y j (homotopyGroupEquivOfPath γ a) = 1 ↔ _
  rw [homotopyGroupMap_equivOfPath]
  let e := homotopyGroupMulEquivOfPath (γ.map F.continuous) j
  change e _ = 1 ↔ _
  rw [← map_one e]
  exact e.injective.eq_iff
