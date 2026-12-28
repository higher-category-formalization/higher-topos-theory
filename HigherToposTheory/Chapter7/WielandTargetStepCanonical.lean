module

public import HigherToposTheory.Chapter7.WielandActualApplication
public import HigherToposTheory.Chapter7.WielandTargetStepUnit

/-!
# A canonical attachment with a comparison lift

For the tower in HTT Warning 7.2.2.31, the stage test selects a pair of
differentials. Reindexing the lower differential keeps the lift over the
original mapping fiber, before any change of fiber model.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.TargetStep

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open LiftedStage ActualRange NextComparison

variable {M : UnstableModule} {s t : ℕ} (A : GeometricStage M t s)

local notation "v" => fiberPoint A.f A.x _ A.point
local notation "π" => RelativeMorphism.ofSimplex₀
  (fiberProj A.f (gemPoint _) (pathStart _) (pathEnd _)) v A.x
  (fiberProj_fiberPoint A.f A.x _ A.point)

/-- At a compatible stage, choose the attachment and its lower matrix together with
a strict lift of the original comparison through that same attachment. -/
theorem exists_canonical (ha : StageCompatible M s t A.x A.f A.point)
    {Z : SSet.{0}} (z : Z _⦋0⦌) (j : PMap z v)
    (hsur : ∀ n, Function.Surjective (pointPullLinear (j.comp π (by simp)) n))
    (hker : ∀ n, LinearMap.ker (pointPullLinear (j.comp π (by simp)) n) =
      LinearMap.ker (pointPullLinear π n)) :
    ∃ q : fiberOf A.f (gemPoint _) (pathStart _) (pathEnd _) ⟶
      gem (generatorDegree M (s + 2) (s + 1 + t)),
      ∃ hq : q.app _ v = gemPoint _, StageReads M s t v q hq ∧
        ∃ r' : gem (generatorDegree M (s + 1) (s + 1 + t)) ⟶
          gem (generatorDegree M (s + 2) (s + 1 + t)),
          MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + 1 + t)
            (kernelVectors M (s + 1)) r' ∧
          RelCylinder (.ofSimplex (gemPoint _))
            (geometricConnecting M s t (canonicalFiberStep A.f A.x _ A.point) ≫ q) r' ∧
          ∃ b : PMap z (fiberPoint q v _ hq),
            b.map ≫ fiberProj q (gemPoint _) (pathStart _) (pathEnd _) = j.map ∧
            ∀ n, Function.Surjective (pointPullLinear b n) := by
  obtain ⟨g, r, _, hr, hd, _, _, _, _, ht⟩ := exists_tested_stage A ha
  -- Reindex the loop unit together with both products of the lower matrix.
  unfold geometricConnecting
  generalize loopUnit_degrees M s t = hdeg
  revert hdeg
  rw [Nat.succ_add s t]
  intro hdeg
  obtain ⟨q, hq, reads, cmp, lift⟩ := attachment M s t hd ht hr.point hdeg z j hsur hker
  refine ⟨q, hq, reads, r, hr, ?_, lift⟩
  simpa only [FiberStep.connectMap, canonicalFiberStep, Iso.refl_inv, Category.comp_id] using cmp

end HigherToposTheory.WielandTower.TargetStep
