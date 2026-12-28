module

public import HigherToposTheory.Chapter7.WielandLiftLink
public import HigherToposTheory.Chapter7.WielandLiftBridge
public import HigherToposTheory.Chapter7.WielandFiberKernel
public import HigherToposTheory.Chapter7.WielandPointNatural

/-!
# Comparison through the next mapping fiber

Retain the morphism whose values vanish after restriction to the original
source. The attaching map must represent this very morphism in visible
degrees and be zero in the truncated coordinates.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.NextComparison

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {X Y Z : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (M : UnstableModule) (u : ℕ)
local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)
local notation "v" => fiberPoint f x y hf
local notation "D" => (fun i : Σ k, M.grade k => Sigma.fst i - u)
local notation "E" => (fun i : Σ k, M.grade k => Sigma.fst i - (u + 1))
local notation "B" => shiftedModule (pointedSquares v) (u + 1) (pointedSquares_adem v)

/-- The attaching coordinates represent this specified lift, with zero below the shift. -/
def Tracks (G : M.Hom B) (q : F ⟶ gem E) (hq : q.app _ v = gemPoint _) : Prop :=
  (∀ k (a : M.grade k) (h : u + 1 ≤ k),
    pointRep v (q ≫ gemProjection E ⟨k,a⟩) (congrFun hq ⟨k,a⟩) = G.map k a h) ∧
  ∀ k (a : M.grade k), k < u + 1 → q ≫ gemProjection E ⟨k,a⟩ = emZero _

/-- Restriction of the lift along the comparison vanishes in each visible grade. -/
def Vanishes (z : Z _⦋0⦌) (j : PMap z v) (G : M.Hom B) : Prop :=
  ∀ k a (h : u + 1 ≤ k), pointPullLinear j (k - (u + 1)) (G.map k a h) = 0

end HigherToposTheory.WielandTower.NextComparison
