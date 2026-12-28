module

public import HigherToposTheory.Chapter7.WielandCyclicCoefficient
public import HigherToposTheory.Chapter7.WielandCyclicRealization
public import HigherToposTheory.Chapter7.WielandLoopDiscrete
public import HigherToposTheory.Chapter7.WielandLoopReduction

/-!
# One loop coordinate on the cyclic nerve

A lifted loop in degree `m + 1` ends at a pointed cocycle of degree `m`.
Its alternating-simplex coefficient suffices to recover the loop up to a
homotopy fixed along both ends and at the basepoint.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialEilenbergMacLane

/-- The loop represented by a coefficient in the preceding positive degree.
In degree zero the target is discrete, so we use the constant loop. -/
def cyclicLoopCoordinate : (m : ℕ) → {a : ZMod 2 // m - 1 = 0 → a = 0} →
    (B2 ⊗ Δ[1] ⟶ EM m)
  | 0, _ => emZero 0
  | m + 1, a => loopCoboundary (realizeCoefficient m a)

theorem cyclicLoopCoordinate_loop (m : ℕ) (a : {a : ZMod 2 // m - 1 = 0 → a = 0}) :
    IsLoopAt b2 (zeroVertex (ZMod 2) m) (cyclicLoopCoordinate m a) := by
  cases m with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n => exact isLoopAt_loopCoboundary b2 _ (realizeCoefficient_point n a)

theorem cyclicLoopCoordinate_zero (m : ℕ) :
    cyclicLoopCoordinate m ⟨0, fun _ => rfl⟩ = emZero m := by
  cases m with
  | zero => rfl
  | succ n =>
    have h : realizeCoefficient n ⟨0, fun _ => rfl⟩ = emZero n := by
      change smulCocycle 0 (barCocycle2 n) = _
      rw [smulCocycle_zero]
      rfl
    rw [cyclicLoopCoordinate, h, loopCoboundary_emZero]

theorem exists_cyclicLoopCoordinate {m : ℕ} (H : B2 ⊗ Δ[1] ⟶ EM m)
    (h : IsLoopAt b2 (zeroVertex (ZMod 2) m) H) :
    ∃ a, RelCylinder (loopSides b2) H (cyclicLoopCoordinate m a) := by
  cases m with
  | zero =>
    refine ⟨⟨0, fun _ => rfl⟩, ?_⟩
    rw [cyclicLoopCoordinate_zero, cylinder_em_zero H h.1]
    exact RelCylinder.refl _ _
  | succ n =>
    obtain ⟨c, hc, hrel⟩ := exists_loopCoboundary b2 H h
    refine ⟨cyclicCoefficient c hc, ?_⟩
    have he : realizeCoefficient n (cyclicCoefficient c hc) = c :=
      (cocycle_eq_smul_barCocycle2 c).symm
    change RelCylinder _ H (loopCoboundary (realizeCoefficient n (cyclicCoefficient c hc)))
    rwa [he]

end HigherToposTheory.WielandTower
