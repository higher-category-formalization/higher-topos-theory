module

public import HigherToposTheory.Chapter7.WielandComparisonProduct
public import HigherToposTheory.Chapter7.WielandComparisonNull
public import HigherToposTheory.Chapter7.WielandComparisonStrict

/-!
# Lifting a comparison through the next Wieland attachment

For HTT Warning 7.2.2.31, vanishing along the comparison makes the
tracked attachment pointed null on the source of the comparison.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.NextComparison

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open LiftedStage AdditiveAttachment

variable {X Y Z : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (M : UnstableModule) (u : ℕ)
local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)
local notation "v" => fiberPoint f x y hf
local notation "D" => (fun i : Σ k, M.grade k => Sigma.fst i - u)
local notation "E" => (fun i : Σ k, M.grade k => Sigma.fst i - (u + 1))
local notation "B" => shiftedModule (pointedSquares v) (u + 1) (pointedSquares_adem v)

/-- The same attachment realizes the prescribed morphism and relative action
and admits a strict lift of the comparison. In each degree where the original
comparison induces a surjection on pointed classes, so does the lift. -/
theorem exists_next_comparison
    {g : Y ⟶ gem D} {G : M.Hom B} (H : Realized f x y hf M u g G)
    (z : Z _⦋0⦌) (j : PMap z v) (hv : Vanishes f x y hf M u z j G) :
    ∃ q : F ⟶ gem E, ∃ hq : q.app _ v = gemPoint _,
      Tracks f x y hf M u G q hq ∧
      (∀ i, RelativeAction f x y hf (D i) (g ≫ gemProjection D i)
        ((q ≫ gemProjection E i) ≫ eqToHom (congrArg EM (Nat.sub_sub i.1 u 1).symm))) ∧
      ∃ b : PMap z (fiberPoint q v _ hq),
        b.map ≫ fiberProj q (gemPoint _) (pathStart _) (pathEnd _) = j.map ∧
        ∀ n, Function.Surjective (pointPullLinear j n) →
          Function.Surjective (pointPullLinear b n) := by
  obtain ⟨q, hq, tracks, action⟩ := tracked_product f x y hf M u H
  have hnull := null_on_target f x y hf M u tracks z j hv
  exact ⟨q, hq, tracks, action, lift_target q v _ hq z j hnull⟩

end HigherToposTheory.WielandTower.NextComparison
