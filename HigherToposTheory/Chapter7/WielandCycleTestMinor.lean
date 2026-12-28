module

public import HigherToposTheory.Chapter7.WielandGridTestCup
import HigherToposTheory.Chapter7.WielandCycleDetectApplication
import HigherToposTheory.Chapter7.WielandCycleProductApplication
import HigherToposTheory.Chapter7.WielandCycleProductForward
import HigherToposTheory.Chapter7.WielandCycleProductReverse
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Vanishing minors for the unshifted comparison

Represent both functionals by finite cycles and evaluate the external
product identity on their shuffle product.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.CycleTest

open SeedKernel SimplicialEilenbergMacLane

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- In a positive degree with finitely many simplices, the kernel condition
forces every two-by-two minor of the cohomology pairing to vanish. -/
theorem minor (E : Evaluated x) (hk : E.R.Kernel) {n : ℕ} [Finite (X _⦋n + 1⦌)]
    (a b : PointH x (n + 1)) (L M : PointH x (n + 1) →ₗ[ZMod 2] ZMod 2) :
    L a * M b = M a * L b := by
  obtain ⟨s, hs, hL⟩ := CycleDetect.by_cycle L
  obtain ⟨t, ht, hM⟩ := CycleDetect.by_cycle M
  obtain ⟨p, rfl⟩ := a.eq_homotopyClass
  obtain ⟨q, rfl⟩ := b.eq_homotopyClass
  have hp := (pointedMapEquiv x _ p).property
  have hq := (pointedMapEquiv x _ q).property
  let w : (X ⊗ X) _⦋0⦌ := (x, x)
  obtain ⟨D, hD⟩ := CycleProduct.detector s t hs ht w
  have h := congrArg D (GridTest.external_rep E hk p.map q.map hp hq)
  rw [hD, hD, CycleProduct.forward, CycleProduct.reverse] at h
  simpa only [← hL p.map hp, ← hL q.map hq, ← hM p.map hp, ← hM q.map hq] using! h

end HigherToposTheory.WielandTower.CycleTest
