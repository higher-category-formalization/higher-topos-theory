module

public import HigherToposTheory.Chapter7.WielandLiftLimitData
import HigherToposTheory.Chapter7.WielandLiftBridge

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.LiftLimit

open WielandUnstableSquares ActualRange LiftedStage

/-- A simultaneous lift realizes the tested upper map with the same lower differential. -/
theorem realized_of_tested {ι : Type} (d : ι → ℕ) (M : UnstableModule) (t : ℕ)
    {X : SSet.{0}} (x : X _⦋0⦌) {D : ι → ℕ} {E : (Σ k, M.grade k) → ℕ}
    {D' : ι → ℕ} {E' : (Σ k, M.grade k) → ℕ}
    (f : X ⟶ gem D) (hf : f.app _ x = gemPoint _)
    {g : gem D ⟶ gem E} {r : gem D' ⟶ gem E'}
    (hd : UnitDescentPair d (fun j : Σ k, M.grade k => j.1) t g r)
    (ht : Tested f x _ hf t M g) (h : CanLift f x _ hf t M) :
    RealizedPair d M t x f hf g r := by
  cases hd with
  | mk hd =>
    cases ht with
    | mk hp hi hc hr he =>
      obtain ⟨G, hG⟩ := he.mpr (h _ _ _ _ hp hi hc hr)
      exact .mk (Realized.of_corrected f x _ hf M t _ G _ hp hG) hd

end HigherToposTheory.WielandTower.LiftLimit
