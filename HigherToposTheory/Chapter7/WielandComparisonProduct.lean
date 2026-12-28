module

public import HigherToposTheory.Chapter7.WielandComparisonData
import all HigherToposTheory.Chapter7.WielandLiftProduct

/-!
# Tracking a specified lift on the product

For HTT Warning 7.2.2.31, the comparison needs the values of the given
morphism on visible grades and literal zero maps below the shift.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.NextComparison

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open LiftedStage SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (M : UnstableModule) (u : ℕ)
local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)
local notation "v" => fiberPoint f x y hf
local notation "D" => (fun i : Σ k, M.grade k => Sigma.fst i - u)
local notation "E" => (fun i : Σ k, M.grade k => Sigma.fst i - (u + 1))
local notation "B" => shiftedModule (pointedSquares v) (u + 1) (pointedSquares_adem v)

/-- Assemble the relative action while retaining the specified lift and the cutoff. -/
theorem tracked_product {g : Y ⟶ gem D} {G : M.Hom B}
    (H : Realized f x y hf M u g G) :
    ∃ q : F ⟶ gem E, ∃ hq : q.app _ v = gemPoint _,
      Tracks f x y hf M u G q hq ∧ ∀ i, RelativeAction f x y hf (D i) (g ≫ gemProjection D i)
        ((q ≫ gemProjection E i) ≫ eqToHom (congrArg EM (Nat.sub_sub i.1 u 1).symm)) := by
  have coord (i : Σ k, M.grade k) : ∃ c : F ⟶ EM (E i),
      ∃ hc : c.app _ v = zeroVertex (ZMod 2) _,
        RelativeAction f x y hf (D i) (g ≫ gemProjection D i)
          (c ≫ eqToHom (congrArg EM (Nat.sub_sub i.1 u 1).symm)) ∧
        (∀ h : u + 1 ≤ i.1, pointRep v c hc = G.map i.1 i.2 h) ∧
        (i.1 < u + 1 → c = emZero _) := by
    by_cases h : u + 1 ≤ i.1
    · obtain ⟨c, hc, ha, hr⟩ := H i.1 i.2 h
      exact ⟨c, hc, ha, fun _ => hr, fun lt => (not_lt_of_ge h lt).elim⟩
    · exact ⟨emZero _, rfl, truncated_action f x y hf (Nat.sub_eq_zero_of_le (by omega))
        (Nat.sub_sub i.1 u 1).symm _, fun h' => (h h').elim, fun _ => rfl⟩
  choose c hc ha hr hz using coord
  exact ⟨gemLift E c, funext hc, ⟨fun k a => hr ⟨k, a⟩, fun k a => hz ⟨k, a⟩⟩, ha⟩

end HigherToposTheory.WielandTower.NextComparison
