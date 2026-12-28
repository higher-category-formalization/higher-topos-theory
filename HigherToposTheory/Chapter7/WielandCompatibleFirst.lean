module

public import HigherToposTheory.Chapter7.WielandCompatibleInitial
public import HigherToposTheory.Chapter7.WielandStageLink
public import HigherToposTheory.Chapter7.WielandStagePull

/-!
# The first link of the compatible Wieland tower

For HTT Warning 7.2.2.31, the initial matrix works on the whole product.
Each pointed precomposition can use its own pair of test differentials.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.CompatibleTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- The initial attachment admits a first link. After any pointed precomposition
it remains compatible and the corresponding test composite is pointed null. -/
theorem exists_first (M : UnstableModule) (t : ℕ) :
    ∃ (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
      (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q),
      StageCompatible M 0 t (gemPoint _) q hq.point ∧
      (∃ B : GeometricStage M t 1, Nonempty (StageLink (initialStage M t q hq) B)) ∧
      ∀ {X : SSet.{0}} (x : X _⦋0⦌) (f : PMap x (gemPoint (generatorDegree M 0 (0 + t)))),
        StageCompatible M 0 t x (f.map ≫ q) (stagePull_point f hq.point) ∧
        ∃ (d : gem (generatorDegree M 1 (0 + t)) ⟶ gem (generatorDegree M 2 (0 + t)))
          (r : gem (generatorDegree M 1 (0 + t + 1)) ⟶ gem (generatorDegree M 2 (0 + t + 1))),
          MatrixAction (coverDegrees M 1) (coverDegrees M 2) (0 + t) (kernelVectors M 1) d ∧
          MatrixAction (coverDegrees M 1) (coverDegrees M 2) (0 + t + 1) (kernelVectors M 1) r ∧
          UnitDescentPair (coverDegrees M 1) (coverDegrees M 2) (0 + t) d r ∧
          RelCylinder (.ofSimplex x) ((f.map ≫ q) ≫ d) (SSet.const (gemPoint _)) := by
  obtain ⟨q, hq, compatible⟩ := exists_start M t
  refine ⟨q, hq, compatible, (initialStage M t q hq).exists_link_of_compatible compatible, ?_⟩
  intro X x f
  have pull := compatible.pull f
  obtain ⟨d, r, hd, hr, pair, test⟩ :=
    exists_stage_test M 0 t x (f.map ≫ q) (stagePull_point f hq.point)
  exact ⟨pull, d, r, hd, hr, pair, test.mpr pull⟩

end HigherToposTheory.WielandTower.CompatibleTower
