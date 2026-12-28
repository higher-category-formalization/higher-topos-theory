module

public import HigherToposTheory.Chapter7.WielandLiftProduct
public import HigherToposTheory.Chapter7.WielandAdditiveComparison
public import HigherToposTheory.Chapter7.WielandUnitDescent

/-!
# Comparing a realized lift on the loop unit

For HTT Warning 7.2.2.31, restrict the product realizing the module map
to the loop unit and compare it with the chosen lower differential.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.LiftedStage

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open AdditiveAttachment

variable {ι : Type} (d : ι → ℕ) (M : UnstableModule) (u : ℕ)
    {X : SSet.{0}} {x : X _⦋0⦌} {f : X ⟶ gem (fun i => d i - u)}
    (hf : f.app _ x = gemPoint _)

local notation "D" => (fun i : Σ k, M.grade k => Sigma.fst i - u)
local notation "E" => (fun i : Σ k, M.grade k => Sigma.fst i - (u + 1))
local notation "v" => fiberPoint f x _ hf
local notation "B" => shiftedModule (pointedSquares v) (u + 1) (pointedSquares_adem v)

/-- The same pointed map reads the lift and agrees with the prescribed
lower representative on the loop unit up to homotopy relative to the point. -/
theorem Realized.unit {g : gem (fun i => d i - u) ⟶ gem D} {G : M.Hom B}
    (H : Realized f x _ hf M u g G)
    (r : gem (fun i => d i - (u + 1)) ⟶ gem E)
    (hr : r.app _ (gemPoint _) = gemPoint _)
    (hd : ∀ i : Σ k, M.grade k, UnitDescent d u i.1 (g ≫ gemProjection D i)
      (r ≫ gemProjection E i)) :
    ∃ q : fiberOf f (gemPoint _) (pathStart _) (pathEnd _) ⟶ gem E,
      ∃ hq : q.app _ v = gemPoint _, Reads M u v q hq ∧
        RelCylinder (.ofSimplex (gemPoint (fun i => d i - (u + 1))))
          ((unitFamily d u ≫ loopInclusion f x _ hf) ≫ q) r := by
  obtain ⟨q, hq, reads, action⟩ := Realized.product f x _ hf M u H
  exact ⟨q, hq, reads, compare_family f x _ hf D E
    (unitShiftDegrees (fun i : Σ k, M.grade k => i.1) u) g q action _
    (unitFamily d u) (unitFamily_point d u) r hr hd⟩

end HigherToposTheory.WielandTower.LiftedStage
