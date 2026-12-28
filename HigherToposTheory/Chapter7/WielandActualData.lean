module

public import HigherToposTheory.Chapter7.WielandCorrectionRealization
public import HigherToposTheory.Chapter7.WielandCorrectionApplication
public import HigherToposTheory.Chapter7.WielandShiftedRelations
public import HigherToposTheory.Chapter7.WielandUniformApplication
public import HigherToposTheory.Chapter7.WielandStageLink

/-!
# The relation test on the actual mapping fiber

The linear family below retains the upper maps. Individual preimages of
relations and simultaneous realization on the free cover are distinct tests.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.ActualRange

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SimplicialEilenbergMacLane AdditiveAttachment

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (t : ℕ) (M : UnstableModule)

local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)
local notation "v" => fiberPoint f x y hf
local notation "B" => shiftedModule (pointedSquares v) (t + 1) (pointedSquares_adem v)
local notation "A" => shiftedModule (pointedSquares x) (t + 1) (pointedSquares_adem x)
local notation "C" => shiftedModule (pointedSquares y) t (pointedSquares_adem y)
local notation "d" => (fun j : Σ k, M.grade k => Sigma.fst j)
local notation "D" => (fun j : Σ k, M.grade k => Sigma.fst j - t)
local notation "π" => RelativeMorphism.ofSimplex₀ (fiberProj f y (pathStart Y) (pathEnd Y))
  (fiberPoint f x y hf) x (fiberProj_fiberPoint f x y hf)

variable (p : ∀ k, M.grade k → (Y ⟶ EM (k - (t + 1) + 1)))

/-- At visible grades use exactly the upper projections, transported by arithmetic. -/
def Projects (g : Y ⟶ gem D) : Prop :=
  ∀ k (a : M.grade k) (_ : t + 1 ≤ k),
    p k a = (g ≫ gemProjection D ⟨k,a⟩) ≫
      eqToHom (congrArg EM (show k - t = k - (t + 1) + 1 by omega))

/-- These upper representatives read the given morphism and have null composites. -/
def Inputs (L : M.Hom C) : Prop :=
  ∃ hp : ∀ k a, (p k a).app _ y = zeroVertex (ZMod 2) _,
    ∀ k a, ∀ e : t + 1 ≤ k,
      RelCylinder (.ofSimplex x) (f ≫ p k a) (emZero _) ∧
      pointRep y (p k a) (hp k a) =
        cast (congrArg (PointH y) (show k - t = k - (t + 1) + 1 by omega))
          (L.map k a (by omega))

/-- The visible entries of the linear family are actual corrected classes. -/
def Corrects (V : ∀ k, M.grade k →ₗ[ZMod 2] (B).grade k) : Prop :=
  ∀ k a, ∀ e : t + 1 ≤ k, ∃ c : F ⟶ EM (k - (t + 1)),
    ∃ hc : Corrected f x y hf (p k a) c, pointRep v c hc.1 = V k a e

/-- Every individual relation has a preimage on the base. -/
def InRange (V : ∀ k, M.grade k →ₗ[ZMod 2] (B).grade k) : Prop :=
  ∀ k z, ∀ e : t + 1 ≤ k,
    (freeLift d B (fun j => V j.1 j.2)).map k ((kerIn (coverMap M)).map k z) e ∈
      LinearMap.range (basePull f x y hf (k - (t + 1)))

/-- A single morphism on the free cover supplies all the preimages. -/
def Lifts (V : ∀ k, M.grade k →ₗ[ZMod 2] (B).grade k) : Prop :=
  ∃ E : (freeCover M).Hom A, ∀ k z,
    (shiftedPullback π (t + 1) (pointedSquares_adem _) (pointedSquares_adem _)).map k
      (E.map k ((kerIn (coverMap M)).map k z)) =
    (freeLift d B (fun j => V j.1 j.2)).map k ((kerIn (coverMap M)).map k z)

/-- The corrected choices preserve all shifted squares and the relative actions. -/
def Solves : Prop :=
  ∃ G : M.Hom B, ∀ k a, ∀ e : t + 1 ≤ k, ∃ b : F ⟶ EM (k - (t + 1)),
    ∃ hb : Corrected f x y hf (p k a) b,
      RelativeAction f x y hf (k - (t + 1) + 1) (p k a) b ∧ pointRep v b hb.1 = G.map k a e

end HigherToposTheory.WielandTower.ActualRange
