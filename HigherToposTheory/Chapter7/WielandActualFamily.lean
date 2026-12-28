module

public import HigherToposTheory.Chapter7.WielandActualInputs
public import HigherToposTheory.Chapter7.WielandActualAdd
public import HigherToposTheory.Chapter7.WielandActualRange

/-!
# Relation tests for an upper map on the mapping fiber

Both tests use the same linear family of corrected classes. The individual
preimages of relations need not assemble into a simultaneous lift.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.ActualRange

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (t : ℕ) (M : UnstableModule)

local notation "C" => shiftedModule (pointedSquares y) t (pointedSquares_adem y)
local notation "D" => (fun j : Σ k, M.grade k => Sigma.fst j - t)

/-- An upper map together with the two tests on a family correcting its projections. -/
inductive Tested : {E : (Σ k, M.grade k) → ℕ} → (Y ⟶ gem E) → Prop where
  | mk {g : Y ⟶ gem D} {p L V} (hp : Projects t M p g) (hi : Inputs f x y t M p L)
      (hc : Corrects f x y hf t M p V) (hr : InRange f x y hf t M V)
      (he : Solves f x y hf t M p ↔ Lifts f x y hf t M V) : Tested g

/-- A pointed upper map reading the shifted morphism and null after precomposition
admits a corrected family satisfying both relation tests, including at the cutoff. -/
theorem tested_of_reads (g : Y ⟶ gem D) (hg : g.app _ y = gemPoint D)
    (hn : RelCylinder (.ofSimplex x) (f ≫ g) (SSet.const (gemPoint D)))
    (L : M.Hom C)
    (hl : ∀ j : Σ k, M.grade k, ∀ h : t ≤ j.1,
      pointRep y (g ≫ gemProjection D j) (congrArg ((gemProjection D j).app _) hg) =
        (L.map j.1 j.2) h) :
    Tested f x y hf t M g := by
  obtain ⟨p, hp, hi⟩ := exists_inputs f x y t M g hg hn L hl
  obtain ⟨V, hc⟩ := exists_corrects f x y hf t M p L hi
  obtain ⟨hr, he⟩ := relations f x y hf t M p L V hi hc
  exact .mk hp hi hc hr he

end HigherToposTheory.WielandTower.ActualRange
