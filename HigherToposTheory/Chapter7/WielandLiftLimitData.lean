module

public import HigherToposTheory.Chapter7.WielandActualApplication
public import HigherToposTheory.Chapter7.WielandCompatibleLimit
public import HigherToposTheory.Chapter7.WielandCorrectedObstruction

/-!
# Local simultaneous lifts on the tested stages

Keep the prescribed projections, the pointed null composites and the
individual preimages as hypotheses on the family to be lifted.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.LiftLimit

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open ActualRange

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (t : ℕ) (M : UnstableModule)

local notation "v" => fiberPoint f x y hf
local notation "B" => shiftedModule (pointedSquares v) (t + 1) (pointedSquares_adem v)
local notation "C" => shiftedModule (pointedSquares y) t (pointedSquares_adem y)
local notation "D" => (fun j : Σ k, M.grade k => Sigma.fst j - t)

/-- The only additional requirement on a tested family is one common lift. -/
def CanLift : Prop :=
  ∀ (g : Y ⟶ gem D) (p : ∀ k, M.grade k → (Y ⟶ EM (k - (t + 1) + 1)))
    (L : M.Hom C) (V : ∀ k, M.grade k →ₗ[ZMod 2] (B).grade k),
    Projects t M p g → Inputs f x y t M p L → Corrects f x y hf t M p V →
      InRange f x y hf t M V → Lifts f x y hf t M V

/-- Require simultaneous lifting only at compatible stages of the resolution. -/
def LocalLifts (N : UnstableModule) (u : ℕ) : Prop :=
  ∀ s (A : GeometricStage N u s), StageCompatible N s u A.x A.f A.point →
    CanLift A.f A.x (gemPoint _) A.point (s + u) (syzygy N (s + 2))

end HigherToposTheory.WielandTower.LiftLimit
