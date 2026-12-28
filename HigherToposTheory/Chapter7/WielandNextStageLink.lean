module

public import HigherToposTheory.Chapter7.WielandGeometricStage
public import HigherToposTheory.Chapter7.WielandInitialPair
public import HigherToposTheory.Chapter7.WielandUnitDescentResolution

/-!
# Extending a geometric stage on its mapping fiber
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

/-- A pointed null composite and coordinate descent give a successor on the
canonical mapping fiber, with the comparison on the whole shifted product. -/
theorem exists_next_stage_link {M : UnstableModule} {t s : ℕ} (A : GeometricStage M t s)
    {g : gem (generatorDegree M (s + 1) (s + t)) ⟶ gem (generatorDegree M (s + 2) (s + t))}
    {r : gem (generatorDegree M (s + 1) (s + t + 1)) ⟶
      gem (generatorDegree M (s + 2) (s + t + 1))}
    (hg : g.app _ (gemPoint _) = gemPoint _)
    (hr : MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t + 1)
      (kernelVectors M (s + 1)) r)
    (h : RelCylinder (.ofSimplex A.x) (A.f ≫ g) (SSet.const (gemPoint _)))
    (hd : UnitDescentPair (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t) g r) :
    ∃ B : GeometricStage M t (s + 1), Nonempty (StageLink A B) := by
  let E := canonicalFiberStep A.f A.x _ A.point
  obtain ⟨a, ha, comparison⟩ := exists_resolution_unit_step M s t E hg hr h hd
  let B : GeometricStage M t (s + 1) := ⟨_, fiberPoint A.f A.x _ A.point, a, ha⟩
  exact ⟨B, ⟨⟨_, E, comparison⟩⟩⟩

end HigherToposTheory.WielandTower
