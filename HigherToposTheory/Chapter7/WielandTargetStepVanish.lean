module

public import HigherToposTheory.Chapter7.WielandActualFamily
public import HigherToposTheory.Chapter7.WielandComparisonBridge
import HigherToposTheory.Chapter7.WielandTargetComparison

/-!
# A vanishing realization for a tested stage

For the tower in HTT Warning 7.2.2.31, comparison with the original target
lets us choose a single realization of the tested map whose classes vanish
after pullback along the comparison.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.TargetStep

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open LiftedStage ActualRange NextComparison

variable {X Y Z : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (M : UnstableModule) (u : ℕ)

local notation "v" => fiberPoint f x y hf
local notation "π" => RelativeMorphism.ofSimplex₀
  (fiberProj f y (pathStart Y) (pathEnd Y)) v x (fiberProj_fiberPoint f x y hf)

/-- A tested map admits a realization vanishing along the comparison when the
composite pullback is surjective with the same kernel as projection pullback. -/
theorem exists_vanishing (z : Z _⦋0⦌) (j : PMap z v)
    (hsur : ∀ n, Function.Surjective (pointPullLinear (j.comp π (by simp)) n))
    (hker : ∀ n, LinearMap.ker (pointPullLinear (j.comp π (by simp)) n) =
      LinearMap.ker (pointPullLinear π n))
    (g : Y ⟶ gem (fun i : Σ k, M.grade k => i.1 - u)) (ht : Tested f x y hf u M g) :
    ∃ G, Realized f x y hf M u g G ∧ Vanishes f x y hf M u z j G := by
  cases ht with
  | @mk _ p L V hp hi hc _ _ =>
    obtain ⟨hy, hL⟩ := hi
    obtain ⟨G, hG⟩ := target_comparison f x y hf u M (pointedSquares_adem y)
      (pointedSquares_adem v) (pointedSquares_adem x) z (pointedSquares_adem z)
      j hsur hker L V p hy (fun k a e => (hL k a e).2) hc
    exact ⟨G, realized_vanishes f x y hf M u z j g G p hp hG⟩

end HigherToposTheory.WielandTower.TargetStep
