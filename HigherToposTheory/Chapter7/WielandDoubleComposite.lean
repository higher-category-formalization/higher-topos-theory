module

public import HigherToposTheory.Chapter7.WielandDoubleFree
public import HigherToposTheory.Chapter7.WielandDoubleMatrix
public import HigherToposTheory.Chapter7.WielandNullComposite

/-!
# Consecutive differentials with a prescribed double-loop action

Only the outgoing matrix needs the new comparison. Choose its coordinates
using the preceding differential as the extra pointed input. This keeps
the null composite and the double-loop action on the same map.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- Choose the two actual resolution maps before any loop tuple is given. -/
theorem exists_consecutive_double (M : UnstableModule) (s t : ℕ)
    (h : (pointedSquares (gemPoint (generatorDegree M s t))).Adem) :
    ∃ (f : gem (generatorDegree M s t) ⟶ gem (generatorDegree M (s + 1) t))
      (g : gem (generatorDegree M (s + 1) t) ⟶ gem (generatorDegree M (s + 2) t)),
      MatrixAction (coverDegrees M s) (coverDegrees M (s + 1)) t (kernelVectors M s) f ∧
      MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) t (kernelVectors M (s + 1)) g ∧
      RelCylinder (.ofSimplex (gemPoint _)) (f ≫ g) (SSet.const (gemPoint _)) ∧
      ReadsDoubleMatrix (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) t
        (kernelVectors M (s + 1)) g := by
  rw [generatorDegree_eq] at h
  rw [generatorDegree_eq M s, generatorDegree_eq M (s + 1), generatorDegree_eq M (s + 2)]
  let d := coverDegrees M s
  let e := coverDegrees M (s + 1)
  let u := coverDegrees M (s + 2)
  let L := (projectiveResolution M).d s
  obtain ⟨A, hA⟩ := exists_identity_evaluation d t h
  obtain ⟨q, hq, hf⟩ := hA.coordinates e (fun i => L.map (e i) (freeGen e i))
  have hr := readsPoint_first d e t A L q hq hf.point
  obtain ⟨r, hv, hg, ht⟩ := hr.doubleCoordinates u (kernelVectors M (s + 1))
  have he : (fun i => L.map (e i) (freeGen e i)) = kernelVectors M s :=
    funext (projectiveResolution_d_gen M s)
  rw [← he]
  refine ⟨_, _, hf, hg, relCylinder_of_eval_zero _ e u t _ hf.point _ _ r hv ?_,
    DoubleMatrix.reads e u t _ ?_⟩
  · intro j
    exact (congrArg (A.map (u j)) (kernelVectors_boundary M s j)).trans (map_zero _)
  · intro j
    rw [gemLift_projection]
    exact ht j

end HigherToposTheory.WielandTower
