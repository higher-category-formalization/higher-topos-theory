module

import HigherToposTheory.Chapter7.WielandActualRange

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.LiftLimit

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open ActualRange AdditiveAttachment

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (t : ℕ) (M : UnstableModule)

local notation "v" => fiberPoint f x y hf
local notation "B" => shiftedModule (pointedSquares v) (t + 1) (pointedSquares_adem v)
local notation "C" => shiftedModule (pointedSquares y) t (pointedSquares_adem y)
local notation "D" => (fun j : Σ k, M.grade k => Sigma.fst j - t)

-- The zero upper map admits a zero solution even if the initial corrections
-- are nonzero. The resulting simultaneous lift is for the original family V.
example (p : ∀ k, M.grade k → (Y ⟶ EM (k - (t + 1) + 1))) (L : M.Hom C)
    (V : ∀ k, M.grade k →ₗ[ZMod 2] (B).grade k)
    (hp : Projects t M p (SSet.const (gemPoint D)))
    (hi : Inputs f x y t M p L) (hc : Corrects f x y hf t M p V) :
    Lifts f x y hf t M V := by
  apply (ActualRange.relations f x y hf t M p L V hi hc).2.mp
  refine ⟨⟨fun _ => 0, fun _ _ _ => (map_zero _).symm⟩, ?_⟩
  intro k a e
  have transport (n m : ℕ) (h : n = m) :
      (emZero n : Y ⟶ EM n) ≫ eqToHom (congrArg EM h) = emZero m := by
    subst m
    rw [eqToHom_refl, Category.comp_id]
  have hz : p k a = emZero (k - (t + 1) + 1) := by
    rw [hp k a e]
    exact transport (k - t) _ (by omega)
  have h := correction_zero f x y hf (emZero (k - (t + 1))) rfl
  rw [comp_emZero, ← hz] at h
  exact ⟨_, h, h.relative f x y hf (hi.choose k a), pointRep_zero v _⟩

end HigherToposTheory.WielandTower.LiftLimit
