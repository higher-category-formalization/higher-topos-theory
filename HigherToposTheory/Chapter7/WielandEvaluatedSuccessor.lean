module

public import HigherToposTheory.Chapter7.WielandEvaluationPrecomp
public import HigherToposTheory.Chapter7.WielandUnitDescentResolution
import HigherToposTheory.Chapter7.WielandEvaluatedZero
import HigherToposTheory.Chapter7.WielandUnitDescentFree

/-!
# A successor differential for a prescribed pointed evaluation

For HTT Warning 7.2.2.31, the incoming representative on the shifted
product is already fixed by the preceding attachment. Its evaluation
kills the next kernel vectors, so we can choose a null composite while
retaining the descent data for the next attachment.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- Choose compatible representatives at two shifts, with a pointed
nullhomotopy after precomposition by the given map at the first shift. -/
theorem exists_evaluated_successor (M : UnstableModule) (s u : ℕ)
    (r : gem (fun i => coverDegrees M (s + 1) i - u) ⟶
      gem (fun j => coverDegrees M (s + 2) j - u))
    (hr : r.app _ (gemPoint _) = gemPoint _)
    (A : PointEvaluation (gemPoint (fun i => coverDegrees M (s + 1) i - u))
      (coverDegrees M (s + 1)) u)
    (hread : ReadsPoint (gemPoint _) (coverDegrees M (s + 2)) u r hr
      (evalPrecomp ((projectiveResolution M).d (s + 1)) A)) :
    ∃ (g : gem (fun i => coverDegrees M (s + 2) i - u) ⟶
        gem (fun j => coverDegrees M (s + 3) j - u))
      (b : gem (fun i => coverDegrees M (s + 2) i - (u + 1)) ⟶
        gem (fun j => coverDegrees M (s + 3) j - (u + 1))),
      MatrixAction (coverDegrees M (s + 2)) (coverDegrees M (s + 3)) u
        (kernelVectors M (s + 2)) g ∧
      MatrixAction (coverDegrees M (s + 2)) (coverDegrees M (s + 3)) (u + 1)
        (kernelVectors M (s + 2)) b ∧
      RelCylinder (.ofSimplex (gemPoint _)) (r ≫ g) (SSet.const (gemPoint _)) ∧
      UnitDescentPair (coverDegrees M (s + 2)) (coverDegrees M (s + 3)) u g b := by
  obtain ⟨q, b, hq, hg, hb, hd⟩ :=
    hread.unitCoordinates (coverDegrees M (s + 3)) (kernelVectors M (s + 2))
  refine ⟨_, _, hg, hb, ?_, .mk ?_⟩
  · exact relCylinder_of_eval_zero _ (coverDegrees M (s + 2)) (coverDegrees M (s + 3))
      u r hr _ (kernelVectors M (s + 2)) q hq (evalPrecomp_boundary M (s + 1) A)
  · intro j
    rw [gemLift_projection, gemLift_projection]
    exact hd j

end HigherToposTheory.WielandTower
