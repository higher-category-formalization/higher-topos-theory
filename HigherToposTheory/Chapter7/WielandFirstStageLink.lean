module

public import HigherToposTheory.Chapter7.WielandGeometricStage
public import HigherToposTheory.Chapter7.WielandGeometricAttachment
import HigherToposTheory.Chapter7.WielandInitialPair

/-!
# The first link of the geometric tower

The initial pointed Adem condition supplies the first differential and an
attachment on its mapping fiber. This fixes stage one before imposing any
admissibility condition for extending the tower.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- Choose the first two stages and realize the shifted differential on the
whole connecting product of the canonical mapping fiber. -/
theorem exists_first_stage_link (M : UnstableModule) (t : ℕ)
    (h : (pointedSquares (gemPoint (generatorDegree M 0 (0 + t)))).Adem) :
    ∃ (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
      (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
      (B : GeometricStage M t 1), Nonempty (StageLink (initialStage M t q hq) B) := by
  obtain ⟨q, hq, attach⟩ := exists_geometric_attachment M 0 t h
  let e := canonicalFiberStep q _ _ hq.point
  obtain ⟨a, ha, comparison⟩ := attach (𝟙 _) rfl q (Category.id_comp q) e
  exact ⟨q, hq, ⟨_, _, a, ha⟩, ⟨⟨_, e, comparison⟩⟩⟩

end HigherToposTheory.WielandTower
