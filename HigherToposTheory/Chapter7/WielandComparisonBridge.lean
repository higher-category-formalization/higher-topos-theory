module

public import HigherToposTheory.Chapter7.WielandComparisonData

/-!
# Corrected coordinates along a comparison

For the tower in HTT Warning 7.2.2.31, the same corrected representatives
witness realization and vanishing after restriction to the original source.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.NextComparison

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open LiftedStage AdditiveAttachment SimplicialEilenbergMacLane

variable {X Y Z : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (M : UnstableModule) (u : ℕ)
local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)
local notation "v" => fiberPoint f x y hf
local notation "D" => (fun i : Σ k, M.grade k => Sigma.fst i - u)
local notation "B" => shiftedModule (pointedSquares v) (u + 1) (pointedSquares_adem v)

/-- A corrected family whose classes restrict to zero realizes a lift that
vanishes along the comparison, including at the degree-zero cutoff. -/
theorem realized_vanishes (z : Z _⦋0⦌) (j : PMap z v) (g : Y ⟶ gem D) (G : M.Hom B)
    (p : ∀ k, M.grade k → (Y ⟶ EM (k - (u + 1) + 1)))
    (hp : ∀ k (a : M.grade k) (_ : u + 1 ≤ k),
      p k a = (g ≫ gemProjection D ⟨k, a⟩) ≫
        eqToHom (congrArg EM (show k - u = k - (u + 1) + 1 by omega)))
    (H : ∀ k a, ∀ e : u + 1 ≤ k, ∃ b : F ⟶ EM (k - (u + 1)),
      ∃ hb : Corrected f x y hf (p k a) b,
        RelativeAction f x y hf (k - (u + 1) + 1) (p k a) b ∧
        pointRep v b hb.1 = G.map k a e ∧
        pointPullLinear j (k - (u + 1)) (pointRep v b hb.1) = 0) :
    Realized f x y hf M u g G ∧ Vanishes f x y hf M u z j G := by
  constructor
  · apply Realized.of_corrected f x y hf M u g G p hp
    intro k a e
    obtain ⟨b, hb, hact, hclass, _⟩ := H k a e
    exact ⟨b, hb, hact, hclass⟩
  · intro k a e
    obtain ⟨b, hb, _, hclass, hzero⟩ := H k a e
    rw [← hclass]
    exact hzero

end HigherToposTheory.WielandTower.NextComparison
