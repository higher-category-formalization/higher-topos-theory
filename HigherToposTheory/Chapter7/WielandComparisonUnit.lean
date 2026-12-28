module

public import HigherToposTheory.Chapter7.WielandComparisonApplication

/-!
# Comparing the next fiber on the loop unit

For HTT Warning 7.2.2.31, use the same attachment for the loop comparison
and the strict lift of the original pointed map.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.NextComparison

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open LiftedStage AdditiveAttachment

variable {ι : Type} (d : ι → ℕ) (M : UnstableModule) (u : ℕ)
    {X Z : SSet.{0}} {x : X _⦋0⦌} {f : X ⟶ gem (fun i => d i - u)}
    (hf : f.app _ x = gemPoint _)

local notation "D" => (fun i : Σ k, M.grade k => Sigma.fst i - u)
local notation "E" => (fun i : Σ k, M.grade k => Sigma.fst i - (u + 1))
local notation "v" => fiberPoint f x _ hf
local notation "B" => shiftedModule (pointedSquares v) (u + 1) (pointedSquares_adem v)

/-- The attachment agrees with the prescribed lower map on the loop unit and admits a
strict lift of `j` that preserves surjectivity on pointed classes in each degree. -/
theorem exists_unit_comparison {g : gem (fun i => d i - u) ⟶ gem D} {G : M.Hom B}
    (H : Realized f x _ hf M u g G)
    (r : gem (fun i => d i - (u + 1)) ⟶ gem E)
    (hr : r.app _ (gemPoint _) = gemPoint _)
    (hd : ∀ i : Σ k, M.grade k, UnitDescent d u i.1 (g ≫ gemProjection D i)
      (r ≫ gemProjection E i))
    (z : Z _⦋0⦌) (j : PMap z v) (hv : Vanishes f x _ hf M u z j G) :
    ∃ q : fiberOf f (gemPoint _) (pathStart _) (pathEnd _) ⟶ gem E,
      ∃ hq : q.app _ v = gemPoint _, LiftedStage.Reads M u v q hq ∧
        RelCylinder (.ofSimplex (gemPoint (fun i => d i - (u + 1))))
          ((unitFamily d u ≫ loopInclusion f x _ hf) ≫ q) r ∧
        ∃ b : PMap z (fiberPoint q v _ hq),
          b.map ≫ fiberProj q (gemPoint _) (pathStart _) (pathEnd _) = j.map ∧
          ∀ n, Function.Surjective (pointPullLinear j n) →
            Function.Surjective (pointPullLinear b n) := by
  obtain ⟨q, hq, tracks, action, lift⟩ := exists_next_comparison f x _ hf M u H z j hv
  exact ⟨q, hq, ⟨G, tracks.1⟩, compare_family f x _ hf D E
    (unitShiftDegrees (fun i : Σ k, M.grade k => i.1) u) g q action _
    (unitFamily d u) (unitFamily_point d u) r hr hd, lift⟩

end HigherToposTheory.WielandTower.NextComparison
