module

public import HigherToposTheory.Chapter7.WielandUniformPair
public import HigherToposTheory.Chapter7.WielandUniformCriterion
import all HigherToposTheory.Chapter7.WielandResolutionTower
import all HigherToposTheory.Chapter7.WielandStageCoordinates

/-!
# Uniform pointed tests for the Wieland tower

Choose the two representatives together before specifying either pointed input.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.UniformStage

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- One pair with unit descent detects compatibility on every pointed source
at both shifts, retaining the kernel presentations of both maps. -/
theorem exists_uniform_pair (M : UnstableModule) (s t : ℕ) :
    ∃ (q : gem (generatorDegree M (s + 1) (s + t)) ⟶ gem (generatorDegree M (s + 2) (s + t)))
      (r : gem (generatorDegree M (s + 1) (s + t + 1)) ⟶ gem (generatorDegree M (s + 2) (s + t + 1))),
      MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t)
        (kernelVectors M (s + 1)) q ∧
      MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t + 1)
        (kernelVectors M (s + 1)) r ∧
      UnitDescentPair (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t) q r ∧
      Presented M s t q ∧ Presented M s (t + 1) r ∧
      Tests M s t q ∧ Tests M s (t + 1) r := by
  obtain ⟨q, r, hq, hr, hd, pq, pr⟩ := exists_pair M s t
  exact ⟨q, r, hq, hr, hd, pq, pr, pq.tests M s t, pr.tests M s (t + 1)⟩

variable (M : UnstableModule) (s t : ℕ)

local notation "D" u => generatorDegree M (s + 1) u
local notation "E" u => generatorDegree M (s + 2) u

/-- At the successor shift the lower representative is itself a compatible input. -/
theorem Presented.successor
    {r : gem (D (s + (t + 1))) ⟶ gem (E (s + (t + 1)))}
    (hr : Presented M s (t + 1) r) :
    let r' : gem (D (s + 1 + t)) ⟶ gem (E (s + 1 + t)) :=
      (show s + (t + 1) = s + 1 + t from (Nat.succ_add s t).symm) ▸ r
    ∃ hp : r'.app _ (gemPoint _) = gemPoint _,
      StageCompatible M (s + 1) t (gemPoint _) r' hp := by
  cases hr with
  | mk rep hc =>
    clear rep
    unfold Compatible at hc
    -- Transport the degree families together with their point and Adem proofs.
    revert r
    generalize_proofs adem hp h
    revert adem hp h
    rw [show s + (t + 1) = s + 1 + t from (Nat.succ_add s t).symm]
    intro adem _ h r hc
    obtain ⟨hp, L, hL⟩ := hc
    refine ⟨hp, ?_⟩
    have he (k) (a : (syzygy M (s + 2)).grade k) :
        stageCoord M (s + 1) t (gemPoint _) r hp k a = L.map k a :=
      funext (hL ⟨k, a⟩)
    exact ⟨fun k a b => by rw [he, he, he]; exact map_add _ a b,
      fun i k a => by rw [he, he]; exact L.comm_sq i k a⟩

/-- The same lower map passes every test at the next stage. The shift changes
by one, and the next differential starts at the target of the lower map. -/
theorem Presented.null_successor
    {r : gem (D (s + (t + 1))) ⟶ gem (E (s + (t + 1)))}
    (hr : Presented M s (t + 1) r)
    {w : gem (E (s + 1 + t)) ⟶ gem (generatorDegree M (s + 3) (s + 1 + t))}
    (hw : Tests M (s + 1) t w) :
    let r' : gem (D (s + 1 + t)) ⟶ gem (E (s + 1 + t)) :=
      (show s + (t + 1) = s + 1 + t from (Nat.succ_add s t).symm) ▸ r
    RelCylinder (.ofSimplex (gemPoint _)) (r' ≫ w) (SSet.const (gemPoint _)) := by
  obtain ⟨hp, hc⟩ := hr.successor M s t
  exact (hw _ _ hp).mpr hc

end HigherToposTheory.WielandTower.UniformStage
