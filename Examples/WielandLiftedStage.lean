module

import HigherToposTheory.Chapter7.WielandLiftProduct

namespace HigherToposTheory.WielandTower.LiftedStage

open CategoryTheory SSet Simplicial
open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (M : UnstableModule) (s t : ℕ)

local notation "N" => syzygy M (s + 2)
local notation "u" => (s + t)
local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)
local notation "v" => fiberPoint f x y hf
local notation "D" => (fun i : Σ k, (N).grade k => Sigma.fst i - u)
local notation "E" => (fun i : Σ k, (N).grade k => Sigma.fst i - (u + 1))

private def zeroLift (A B : UnstableModule) : A.Hom B where
  map _ := 0
  comm_sq _ _ _ := (map_zero _).symm

private theorem zeroRealized :
    Realized f x y hf N u (SSet.const (gemPoint D)) (zeroLift _ _) := by
  intro k a _
  refine ⟨emZero _, rfl, ?_, pointRep_zero v _⟩
  change RelativeAction f x y hf (k - u) (emZero _) _
  have transport (n m : ℕ) (e : n = m) :
      (emZero n : F ⟶ _) ≫ eqToHom (congrArg EM e) = emZero m := by
    subst m
    rw [eqToHom_refl, Category.comp_id]
  rw [transport _ _ (Nat.sub_sub k u 1).symm]
  apply relativeAction_of_desuspends f x y hf _ _ rfl (emZero _)
  · cases k - u with
    | zero => rfl
    | succ m =>
      change RelCylinder _ _ (loopCoboundary (emZero m))
      rw [loopCoboundary_emZero]
      exact .refl _ _
  · rw [comp_emZero, comp_emZero]

-- The action includes the low grade u. At u + 1 the lower degree is still
-- zero, but now the zero label must read as zero by linearity.
example :
    ∃ q : F ⟶ gem E, ∃ hq : q.app _ v = gemPoint _,
      (∀ k (a : (N).grade k), RelativeAction f x y hf (k - u) (emZero _)
        ((q ≫ gemProjection E ⟨k, a⟩) ≫ eqToHom (congrArg EM (Nat.sub_sub k u 1).symm))) ∧
      pointRep v (q ≫ gemProjection E ⟨u + 1, 0⟩) (congrFun hq ⟨u + 1, 0⟩) = 0 ∧
      pointRep v (q ≫ gemProjection E ⟨u + 2, 0⟩) (congrFun hq ⟨u + 2, 0⟩) = 0 := by
  obtain ⟨q, hq, ⟨G, read⟩, action⟩ :=
    Realized.product f x y hf N u (zeroRealized f x y hf M s t)
  have hz (k : ℕ) (hk : u + 1 ≤ k) :
      pointRep v (q ≫ gemProjection E ⟨k, 0⟩) (congrFun hq ⟨k, 0⟩) = 0 := by
    rw [read k 0 hk, map_zero]
    rfl
  exact ⟨q, hq, fun k a => action ⟨k, a⟩, hz _ le_rfl, hz _ (Nat.le_succ _)⟩

end HigherToposTheory.WielandTower.LiftedStage
