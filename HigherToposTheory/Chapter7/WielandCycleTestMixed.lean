module

public import HigherToposTheory.Chapter7.WielandGridTestCup
import HigherToposTheory.Chapter7.WielandCycleDetectApplication
import HigherToposTheory.Chapter7.WielandCycleProductApplication
import HigherToposTheory.Chapter7.WielandCycleProductForward
import HigherToposTheory.Chapter7.WielandCycleProductUnequal
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Finite cycle tests in unequal degrees

For the unshifted comparison in HTT Warning 7.2.2.31, the swapped external
product vanishes on a product of cycles of unequal dimensions.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.CycleTest

open SeedKernel SimplicialEilenbergMacLane

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- Under the kernel condition, linear evaluations of pointed classes in
distinct positive degrees cannot both be nonzero. -/
theorem mixed (E : Evaluated x) (hk : E.R.Kernel) {n m : ℕ}
    [Finite (X _⦋n + 1⦌)] [Finite (X _⦋m + 1⦌)] (hne : n ≠ m)
    (a : PointH x (n + 1)) (b : PointH x (m + 1))
    (L : PointH x (n + 1) →ₗ[ZMod 2] ZMod 2)
    (M : PointH x (m + 1) →ₗ[ZMod 2] ZMod 2) :
    L a * M b = 0 := by
  obtain ⟨s, hs, hL⟩ := CycleDetect.by_cycle L
  obtain ⟨t, ht, hM⟩ := CycleDetect.by_cycle M
  obtain ⟨f, rfl⟩ := a.eq_homotopyClass
  obtain ⟨g, rfl⟩ := b.eq_homotopyClass
  have hf := (pointedMapEquiv x _ f).property
  have hg := (pointedMapEquiv x _ g).property
  let w : (X ⊗ X) _⦋0⦌ := (x, x)
  obtain ⟨D, hD⟩ := CycleProduct.detector s t hs ht w
  have h := congrArg D (GridTest.external_rep E hk f.map g.map hf hg)
  rw [hD, hD, CycleProduct.forward, CycleProduct.unequal s t (Nat.succ_ne_succ_iff.mpr hne),
    ← hL f.map hf, ← hM g.map hg] at h
  exact h

end HigherToposTheory.WielandTower.CycleTest
