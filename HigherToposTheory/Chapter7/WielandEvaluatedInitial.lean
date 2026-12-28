module

public import HigherToposTheory.Chapter7.WielandPairedEvaluation
public import HigherToposTheory.Chapter7.WielandNullComposite

/-!
# Pointed evaluation of the shifted differential

For HTT Warning 7.2.2.31, the representative used in the connecting comparison
must also supply the pointed input for the next differential.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- Choose the consecutive maps with a pointed evaluation of the same lower representative. -/
theorem exists_evaluated_initial (M : UnstableModule) (s t : ℕ)
    (h : (pointedSquares (gemPoint (generatorDegree M s t))).Adem)
    (h' : (pointedSquares (gemPoint (fun i => coverDegrees M (s + 1) i - (t + 1)))).Adem) :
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
      (∀ j, UnitDescent (coverDegrees M (s + 1)) t (coverDegrees M (s + 2) j)
        (g ≫ gemProjection _ j) (r ≫ gemProjection _ j)) ∧
      ∃ A : PointEvaluation (gemPoint (fun i => coverDegrees M (s + 1) i - (t + 1)))
          (coverDegrees M (s + 1)) (t + 1),
        ReadsPoint (gemPoint (fun i => coverDegrees M (s + 1) i - (t + 1)))
          (coverDegrees M (s + 1)) (t + 1) (𝟙 _) rfl A ∧
        ∃ hp : r.app _ (gemPoint _) = gemPoint _,
          ReadsPoint (gemPoint (fun i => coverDegrees M (s + 1) i - (t + 1)))
            (coverDegrees M (s + 2)) (t + 1) r hp
            (evalPrecomp ((projectiveResolution M).d (s + 1)) A) := by
  rw [generatorDegree_eq] at h
  rw [generatorDegree_eq M s]
  let d := coverDegrees M s
  let e := coverDegrees M (s + 1)
  let u := coverDegrees M (s + 2)
  let L := (projectiveResolution M).d s
  let K := (projectiveResolution M).d (s + 1)
  obtain ⟨A, hA⟩ := exists_identity_evaluation d t h
  obtain ⟨B, hB⟩ := exists_identity_evaluation e (t + 1) h'
  obtain ⟨q, hq, hf⟩ := hA.coordinates e (fun i => L.map (e i) (freeGen e i))
  have hr := readsPoint_first d e t A L q hq hf.point
  obtain ⟨g, r, hv, hg, hb, ht, hread⟩ := hr.pairedFamily hB u K
  have he : (fun i => L.map (e i) (freeGen e i)) = kernelVectors M s :=
    funext (projectiveResolution_d_gen M s)
  have hu : (fun j => K.map (u j) (freeGen u j)) = kernelVectors M (s + 1) :=
    funext (projectiveResolution_d_gen M (s + 1))
  rw [← he, ← hu]
  refine ⟨_, _, _, hf, hg, hb, relCylinder_of_eval_zero _ e u t _ hf.point _ _ g hv ?_,
    ?_, B, hB, hb.point, hread⟩
  · intro j
    exact (congrArg ((evalPrecomp (d := d) (e := e) L A).map (u j)) (congrFun hu j)).trans
      (evalPrecomp_boundary M s A j)
  · intro j
    rw [gemLift_projection, gemLift_projection]
    exact ht j

end HigherToposTheory.WielandTower
