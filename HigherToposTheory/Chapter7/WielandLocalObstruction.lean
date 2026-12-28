module

public import HigherToposTheory.Chapter7.WielandNextStageLink
public import HigherToposTheory.Chapter7.WielandProductNull
import HigherToposTheory.Chapter7.WielandUnitDescentFree

/-!
# A coordinate obstruction to extending a geometric stage

For the tower in HTT Warning 7.2.2.31, choose the outgoing differential and
its shifted representative once for each index. Only the pointed classes on
the actual stage remain to be tested.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

private theorem exists_differential_pair (M : UnstableModule) (s u : ℕ) :
    ∃ (g : gem (generatorDegree M s u) ⟶ gem (generatorDegree M (s + 1) u))
      (r : gem (generatorDegree M s (u + 1)) ⟶ gem (generatorDegree M (s + 1) (u + 1))),
      MatrixAction (coverDegrees M s) (coverDegrees M (s + 1)) u (kernelVectors M s) g ∧
      MatrixAction (coverDegrees M s) (coverDegrees M (s + 1)) (u + 1) (kernelVectors M s) r ∧
      UnitDescentPair (coverDegrees M s) (coverDegrees M (s + 1)) u g r := by
  rw [generatorDegree_eq, generatorDegree_eq, generatorDegree_eq, generatorDegree_eq]
  let d := coverDegrees M s
  let x := gemPoint (fun i => d i - u)
  -- The free construction only needs one evaluation. The constant family
  -- admits the zero evaluation without any relations on the test object.
  let Z : PointEvaluation x d u :=
    ⟨fun _ => 0, fun i n _ => (map_zero ((shiftedAction (pointedSquares x) u).sq i n)).symm⟩
  have hz : ReadsPoint x d u (SSet.const x) rfl Z := by
    intro i _
    exact pointRep_zero x (d i - u)
  obtain ⟨q, r, _, hg, hr, hd⟩ :=
    hz.unitCoordinates (coverDegrees M (s + 1)) (kernelVectors M s)
  refine ⟨_, _, hg, hr, .mk ?_⟩
  intro j
  rw [gemLift_projection, gemLift_projection]
  exact hd j

/-- The same realization works for every stage at index `s`. Vanishing is
tested on every projected composite, including coordinates of degree zero. -/
theorem exists_stage_link_of_vanishing (M : UnstableModule) (s t : ℕ) :
    ∃ (g : gem (generatorDegree M (s + 1) (s + t)) ⟶ gem (generatorDegree M (s + 2) (s + t)))
      (hg : MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t)
        (kernelVectors M (s + 1)) g),
      ∀ A : GeometricStage M t s,
        (∀ j, pointRep A.x ((A.f ≫ g) ≫ gemProjection (generatorDegree M (s + 2) (s + t)) j)
          (congrArg ((gemProjection (generatorDegree M (s + 2) (s + t)) j).app _)
            ((congrArg (g.app _) A.point).trans hg.point)) = 0) →
        ∃ B : GeometricStage M t (s + 1), Nonempty (StageLink A B) := by
  obtain ⟨g, r, hg, hr, hd⟩ := exists_differential_pair M (s + 1) (s + t)
  refine ⟨g, hg, ?_⟩
  intro A h
  exact exists_next_stage_link A hg.point hr
    ((relCylinder_gem_zero_iff_pointRep A.x _ (A.f ≫ g)
      ((congrArg (g.app _) A.point).trans hg.point)).2 h) hd

end HigherToposTheory.WielandTower
