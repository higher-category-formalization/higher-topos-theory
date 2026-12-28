module

public import HigherToposTheory.Chapter7.WielandActualRange

/-!
# Independence of simultaneous lifting from the corrected family

For the stage test in HTT Warning 7.2.2.31, only the visible projections
of the upper map enter the correction problem.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.LiftLimit

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ActualRange

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (t : ℕ) (M : UnstableModule)

local notation "v" => fiberPoint f x y hf
local notation "B" => shiftedModule (pointedSquares v) (t + 1) (pointedSquares_adem v)
local notation "C" => shiftedModule (pointedSquares y) t (pointedSquares_adem y)
local notation "D" => (fun j : Σ k, M.grade k => Sigma.fst j - t)

/-- Two corrected families over the same visible projections admit simultaneous
lifts together, even if their input morphisms differ. -/
theorem lifts_iff_of_projects (g : Y ⟶ gem D)
    {p p' : ∀ k, M.grade k → (Y ⟶ EM (k - (t + 1) + 1))}
    {L L' : M.Hom C} {V V' : ∀ k, M.grade k →ₗ[ZMod 2] (B).grade k}
    (hp : Projects t M p g) (hp' : Projects t M p' g)
    (hi : Inputs f x y t M p L) (hi' : Inputs f x y t M p' L')
    (hc : Corrects f x y hf t M p V) (hc' : Corrects f x y hf t M p' V') :
    Lifts f x y hf t M V ↔ Lifts f x y hf t M V' := by
  rw [← (relations f x y hf t M p L V hi hc).2,
    ← (relations f x y hf t M p' L' V' hi' hc').2]
  unfold Solves
  apply exists_congr
  intro G
  refine forall_congr' fun k => forall_congr' fun a => forall_congr' fun e => ?_
  simp only [(hp k a e).trans (hp' k a e).symm]

end HigherToposTheory.WielandTower.LiftLimit
