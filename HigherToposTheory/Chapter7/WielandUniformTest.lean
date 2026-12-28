module

public import HigherToposTheory.Chapter7.WielandStagePull
public import HigherToposTheory.Chapter7.WielandStageRead
public import HigherToposTheory.Chapter7.WielandPairedEvaluation

/-!
# A uniform test on pointed stages

Keep the evaluation at the identity on the product of generators. The
representatives can then be tested by precomposition from any pointed source.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.UniformStage

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable (M : UnstableModule) (s t : ℕ)
local notation "d" => coverDegrees M (s + 1)
local notation "D" => (fun i => coverDegrees M (s + 1) i - (s + t))
local notation "E" => (fun i => coverDegrees M (s + 2) i - (s + t))
local notation "z" => gemPoint D

/-- A realization of the kernel inclusion tested at the universal input. -/
def Represents (q : gem D ⟶ gem E) : Prop :=
  ∃ A : PointEvaluation z d (s + t), ReadsPoint z d (s + t) (𝟙 _) rfl A ∧
    ∀ j : Σ k, (syzygy M (s + 2)).grade k,
      RealizesAt z d (s + t) (𝟙 _) rfl A j.1 (kernelVectors M (s + 1) j)
      (q ≫ gemProjection E j)

/-- The differential is fixed before choosing the pointed source and its map. -/
def Tests
    (q : gem (generatorDegree M (s + 1) (s + t)) ⟶ gem (generatorDegree M (s + 2) (s + t))) : Prop :=
  ∀ {X : SSet.{0}} (x : X _⦋0⦌) (p : X ⟶ gem (generatorDegree M (s + 1) (s + t)))
      (hp : p.app _ x = gemPoint _),
    RelCylinder (.ofSimplex x) (p ≫ q) (SSet.const (gemPoint _)) ↔
      StageCompatible M s t x p hp

/-- The whole family of kernel coordinates comes from an unstable module map. -/
def Compatible (q : gem D ⟶ gem E) : Prop :=
  ∃ hq : q.app _ z = gemPoint E,
    ∃ L : (syzygy M (s + 2)).Hom
        (shiftedModule (pointedSquares z) (s + t) (pointedSquares_adem z)),
      ∀ j : Σ k, (syzygy M (s + 2)).grade k, ∀ h : s + t ≤ j.1,
        pointRep z (q ≫ gemProjection E j) (congrArg ((gemProjection E j).app _) hq) =
          (L.map j.1 j.2) h

/-- Carry the explicit degree presentation across the abstract generator degrees. -/
inductive Presented :
    {D₁ : (Σ k, (syzygy M (s + 1)).grade k) → ℕ} →
    {E₁ : (Σ k, (syzygy M (s + 2)).grade k) → ℕ} →
    (gem D₁ ⟶ gem E₁) → Prop where
  | mk {q : gem D ⟶ gem E} (rep : Represents M s t q) (compat : Compatible M s t q) :
      Presented q

end HigherToposTheory.WielandTower.UniformStage
