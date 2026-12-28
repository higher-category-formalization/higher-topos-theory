module

public import HigherToposTheory.Chapter7.WielandLiftData
import all HigherToposTheory.Chapter7.WielandResolutionTower
import all HigherToposTheory.Chapter7.WielandStageCoordinates

/-!
# Reading the successor of a Wieland stage

The product of representatives uses the shift `(s + t) + 1`, while the
successor stage uses `(s + 1) + t`. Keep the degree family indexed so
that the map and its basepoint equation can be reindexed together.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.LiftedStage

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- A reading of the successor product in its explicit shifted degrees. -/
inductive StageReads (M : UnstableModule) (s t : ℕ) {V : SSet.{0}} (z : V _⦋0⦌) :
    {E₁ : (Σ k, (syzygy M (s + 2)).grade k) → ℕ} →
      (q : V ⟶ gem E₁) → q.app _ z = gemPoint _ → Prop where
  | mk {q : V ⟶ gem (fun i : Σ k, (syzygy M (s + 2)).grade k => i.1 - (s + t + 1))}
      {hq : q.app _ z = gemPoint _} (h : Reads (syzygy M (s + 2)) (s + t) z q hq) :
      StageReads M s t z q hq

/-- A single lift reading all visible coordinates gives compatibility on the entire successor. -/
theorem Reads.stage (M : UnstableModule) (s t : ℕ) {V : SSet.{0}} (z : V _⦋0⦌)
    (q : V ⟶ gem (generatorDegree M (s + 2) (s + 1 + t))) (hq : q.app _ z = gemPoint _)
    (h : StageReads M s t z q hq) : StageCompatible M (s + 1) t z q hq := by
  apply (stageCompatible_iff_lift M (s + 1) t z q hq).2
  change ∃ G : (syzygy M (s + 2)).Hom
      (shiftedModule (pointedSquares z) (s + 1 + t) (pointedSquares_adem z)),
    ∀ k (a : (syzygy M (s + 2)).grade k) (hk : s + 1 + t ≤ k),
      pointRep z (q ≫ gemProjection (generatorDegree M (s + 2) (s + 1 + t)) ⟨k, a⟩)
        (congrFun hq ⟨k, a⟩) = G.map k a hk
  revert q
  rw [Nat.succ_add s t]
  rintro q hq ⟨h⟩
  exact h

end HigherToposTheory.WielandTower.LiftedStage
