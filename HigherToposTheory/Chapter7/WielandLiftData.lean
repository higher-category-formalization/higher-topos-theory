module

public import HigherToposTheory.Chapter7.WielandAdditiveTransfer
public import HigherToposTheory.Chapter7.WielandStageLink
public import HigherToposTheory.Chapter7.WielandStageRead

/-!
# Realizing a lift on the mapping fiber

At shift `u + 1` we need representatives only for visible grades. We
record them before assembling the new map to the product of generators.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.LiftedStage

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open AdditiveAttachment SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (M : UnstableModule) (u : ℕ)
local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)
local notation "v" => fiberPoint f x y hf
local notation "D" => (fun i : Σ k, M.grade k => Sigma.fst i - u)
local notation "E" => (fun i : Σ k, M.grade k => Sigma.fst i - (u + 1))
local notation "B" => shiftedModule (pointedSquares v) (u + 1) (pointedSquares_adem v)

/-- Each visible value has a pointed representative with the specified relative action. -/
def Realized (g : Y ⟶ gem D) (G : M.Hom B) : Prop :=
  ∀ k (a : M.grade k) (h : u + 1 ≤ k), ∃ c : F ⟶ EM (k - (u + 1)),
    ∃ hc : c.app _ v = zeroVertex (ZMod 2) _,
      RelativeAction f x y hf (k - u) (g ≫ gemProjection D ⟨k,a⟩)
        (c ≫ eqToHom (congrArg EM (Nat.sub_sub k u 1).symm)) ∧
      pointRep v c hc = G.map k a h

/-- All visible coordinates of the product map read a single unstable module map. -/
def Reads {V : SSet.{0}} (z : V _⦋0⦌) (q : V ⟶ gem E) (hq : q.app _ z = gemPoint _) : Prop :=
  ∃ G : M.Hom (shiftedModule (pointedSquares z) (u + 1) (pointedSquares_adem z)),
    ∀ k (a : M.grade k) (h : u + 1 ≤ k),
      pointRep z (q ≫ gemProjection E ⟨k,a⟩) (congrFun hq ⟨k,a⟩) = G.map k a h

end HigherToposTheory.WielandTower.LiftedStage
