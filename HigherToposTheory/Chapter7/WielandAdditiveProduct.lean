module

public import HigherToposTheory.Chapter7.WielandAdditiveGrade
public import HigherToposTheory.Chapter7.WielandAdditiveRead
import HigherToposTheory.Chapter7.WielandGEMCylinder

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.AdditiveAttachment

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)

local notation "v" => fiberPoint f x y hf
local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)

/-- Assemble the corrected grades into a single pointed attachment for the
Wieland tower of Warning 7.2.2.31. Its classes are additive even in degrees
that truncate to zero, and every coordinate retains its relative action. -/
theorem exists_product {I : ℕ → Type} [∀ k, AddCommGroup (I k)] (m : ℕ → ℕ)
    (g : Y ⟶ gem (fun i : Σ k, I k => m i.1)) (hg : g.app _ y = gemPoint _)
    (hn : RelCylinder (.ofSimplex x) (f ≫ g) (SSet.const (gemPoint _)))
    (ha : GradeAdditive m y g hg) :
    ∃ q : F ⟶ gem (fun i : Σ k, I k => m i.1 - 1), ∃ hq : q.app _ v = gemPoint _,
      AllAdditive (fun k => m k - 1) v q hq ∧
      ∀ i : Σ k, I k, RelativeAction f x y hf (m i.1)
        (g ≫ gemProjection _ i) (q ≫ gemProjection _ i) := by
  have null := (relCylinder_gem_iff _ _ _ _).mp hn
  choose c hc action add using fun (k : ℕ) =>
    exists_grade f x y hf (m k)
      (fun i : I k => g ≫ gemProjection (fun a : Σ k, I k => m a.1) ⟨k, i⟩)
      (fun i => congrFun hg ⟨k, i⟩) (fun i => null ⟨k, i⟩) (ha k)
  exact ⟨gemLift _ (fun i => c i.1 i.2), funext (fun i => hc i.1 i.2),
    add, fun i => action i.1 i.2⟩

end HigherToposTheory.WielandTower.AdditiveAttachment
