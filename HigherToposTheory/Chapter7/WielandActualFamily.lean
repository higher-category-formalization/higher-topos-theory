module

public import HigherToposTheory.Chapter7.WielandActualData

/-!
# Relation tests for an upper map on the mapping fiber

Both tests use the same linear family of corrected classes. The individual
preimages of relations need not assemble into a simultaneous lift.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.ActualRange

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (t : ℕ) (M : UnstableModule)

local notation "D" => (fun j : Σ k, M.grade k => Sigma.fst j - t)

/-- An upper map together with the two tests on a family correcting its projections. -/
inductive Tested : {E : (Σ k, M.grade k) → ℕ} → (Y ⟶ gem E) → Prop where
  | mk {g : Y ⟶ gem D} {p L V} (hp : Projects t M p g) (hi : Inputs f x y t M p L)
      (hc : Corrects f x y hf t M p V) (hr : InRange f x y hf t M V)
      (he : Solves f x y hf t M p ↔ Lifts f x y hf t M V) : Tested g

end HigherToposTheory.WielandTower.ActualRange
