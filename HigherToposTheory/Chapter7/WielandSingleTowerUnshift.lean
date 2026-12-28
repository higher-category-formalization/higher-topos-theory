module

public import HigherToposTheory.Chapter7.WielandStartTowerSeed

/-!
# A single class in the unshifted Wieland tower

For HTT Warning 7.2.2.31, transfer the unique nonzero pointed class to
the index of the first free cover without changing its degree.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleTower

open StartTower WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- At shift zero, evaluation at the automatic degree bound recovers the
pointed class, and proof irrelevance makes its extension unique. -/
theorem input_single {Z : SSet.{0}} (z : Z _⦋0⦌) (i : Σ k, PointH z k)
    (hi : i.2 ≠ 0) (hu : ∀ j : Σ k, PointH z k, j.2 ≠ 0 → j = i) :
    ∃ a : Σ k, (input z 0).grade k, a.1 = i.1 ∧ a.2 ≠ 0 ∧
      ∀ j : Σ k, (input z 0).grade k, j.2 ≠ 0 → j = a := by
  let lift : (Σ k, PointH z k) → Σ k, (input z 0).grade k := fun j => ⟨j.1, fun _ => j.2⟩
  refine ⟨lift i, rfl, fun h => hi (congrArg (shiftedEval (pointedSquares z) 0 i.1
    (Nat.zero_le _)) h), ?_⟩
  intro j hj
  have h : j.2 (Nat.zero_le _) ≠ 0 := by
    intro hz
    apply hj
    funext
    exact hz
  exact congrArg lift (hu ⟨j.1, j.2 (Nat.zero_le _)⟩ h)

end HigherToposTheory.WielandTower.SingleTower
