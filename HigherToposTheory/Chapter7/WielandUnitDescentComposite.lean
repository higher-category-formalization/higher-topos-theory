module

public import HigherToposTheory.Chapter7.WielandUnitDescentFree
public import HigherToposTheory.Chapter7.WielandMatrixDifferential
public import HigherToposTheory.Chapter7.WielandNullComposite

/-!
# Compatible differential representatives at consecutive shifts

The incoming map controls the pointed null composite. The upper outgoing
map is chosen jointly with its lower representative, so the latter can
also be used for the entire family on the shifted product.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- Choose a null composite and the compatible lower differential together. -/
theorem exists_consecutive_unit (M : UnstableModule) (s t : ℕ)
    (h : (pointedSquares (gemPoint (generatorDegree M s t))).Adem) :
    ∃ (f : gem (generatorDegree M s t) ⟶ gem (fun i => coverDegrees M (s + 1) i - t))
      (g : gem (fun i => coverDegrees M (s + 1) i - t) ⟶
        gem (fun j => coverDegrees M (s + 2) j - t))
      (r : gem (fun i => coverDegrees M (s + 1) i - (t + 1)) ⟶
        gem (fun j => coverDegrees M (s + 2) j - (t + 1))),
      MatrixAction (coverDegrees M s) (coverDegrees M (s + 1)) t (kernelVectors M s) f ∧
      MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) t (kernelVectors M (s + 1)) g ∧
      MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (t + 1)
        (kernelVectors M (s + 1)) r ∧
      RelCylinder (.ofSimplex (gemPoint _)) (f ≫ g) (SSet.const (gemPoint _)) ∧
      ∀ j, UnitDescent (coverDegrees M (s + 1)) t (coverDegrees M (s + 2) j)
        (g ≫ gemProjection _ j) (r ≫ gemProjection _ j) := by
  rw [generatorDegree_eq] at h
  rw [generatorDegree_eq M s]
  let d := coverDegrees M s
  let e := coverDegrees M (s + 1)
  let u := coverDegrees M (s + 2)
  let L := (projectiveResolution M).d s
  obtain ⟨A, hA⟩ := exists_identity_evaluation d t h
  obtain ⟨q, hq, hf⟩ := hA.coordinates e (fun i => L.map (e i) (freeGen e i))
  have hr := readsPoint_first d e t A L q hq hf.point
  obtain ⟨r, b, hv, hg, hb, ht⟩ := hr.unitCoordinates u (kernelVectors M (s + 1))
  have he : (fun i => L.map (e i) (freeGen e i)) = kernelVectors M s :=
    funext (projectiveResolution_d_gen M s)
  rw [← he]
  refine ⟨_, _, _, hf, hg, hb, relCylinder_of_eval_zero _ e u t _ hf.point _ _ r hv ?_,
    ?_⟩
  · intro j
    exact (congrArg (A.map (u j)) (kernelVectors_boundary M s j)).trans (map_zero _)
  · intro j
    rw [gemLift_projection, gemLift_projection]
    exact ht j

end HigherToposTheory.WielandTower
