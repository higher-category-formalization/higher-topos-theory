module

public import HigherToposTheory.Chapter7.WielandEvaluatedFree
public import HigherToposTheory.Chapter7.WielandEvaluatedFamily
public import HigherToposTheory.Chapter7.WielandEvaluatedZero
public import HigherToposTheory.Chapter7.WielandIdentityEvaluation
public import HigherToposTheory.Chapter7.WielandConsecutiveKernels

/-!
# Simultaneous realization of a zero composite

The first map is chosen using the identity family on the source. Evaluate
the second on that very map. The second family then represents zero on
the source by linearity, giving one homotopy relative to the vertex for
the whole product.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {ι κ μ : Type}

/-- A relation on the images of generators gives a pointed nullhomotopy,
without dropping the two actions on the cyclic nerve. -/
theorem realizes_zero_composite (d : ι → ℕ) (e : κ → ℕ) (u : μ → ℕ) (t : ℕ)
    (L : (freeOn e).Hom (freeOn d)) (v : ∀ j, (freeOn e).grade (u j))
    (hz : ∀ j, L.map (u j) (v j) = 0)
    (h : (pointedSquares (gemPoint (fun i => d i - t))).Adem) :
    ∃ (f : gem (fun i => d i - t) ⟶ gem (fun i => e i - t))
      (g : gem (fun i => e i - t) ⟶ gem (fun i => u i - t)),
      MatrixAction d e t (fun i => L.map (e i) (freeGen e i)) f ∧
      MatrixAction e u t v g ∧
      RelCylinder (.ofSimplex (gemPoint _)) (f ≫ g) (SSet.const (gemPoint _)) := by
  obtain ⟨A, hA⟩ := exists_identity_evaluation d t h
  obtain ⟨q, hq, hf⟩ := hA.coordinates e (fun i => L.map (e i) (freeGen e i))
  have hr := readsPoint_first d e t A L q hq hf.point
  obtain ⟨r, hr', hg⟩ := hr.coordinates u v
  refine ⟨_, _, hf, hg, relCylinder_of_eval_zero _ e u t _ hf.point _ v r hr' ?_⟩
  intro j
  exact (congrArg (A.map (u j)) (hz j)).trans (map_zero _)

/-- Consecutive differentials at a common shift, before desuspending the
second map on the fiber of the first. -/
theorem exists_consecutive_maps (M : UnstableModule) (s t : ℕ)
    (h : (pointedSquares (gemPoint (generatorDegree M s t))).Adem) :
    ∃ (f : gem (generatorDegree M s t) ⟶ gem (generatorDegree M (s + 1) t))
      (g : gem (generatorDegree M (s + 1) t) ⟶ gem (generatorDegree M (s + 2) t)),
      MatrixAction (coverDegrees M s) (coverDegrees M (s + 1)) t (kernelVectors M s) f ∧
      MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) t (kernelVectors M (s + 1)) g ∧
      RelCylinder (.ofSimplex (gemPoint _)) (f ≫ g) (SSet.const (gemPoint _)) := by
  rw [generatorDegree_eq] at h
  rw [generatorDegree_eq M s, generatorDegree_eq M (s + 1), generatorDegree_eq M (s + 2)]
  have he : (fun i => ((projectiveResolution M).d s).map (coverDegrees M (s + 1) i)
      (freeGen (coverDegrees M (s + 1)) i)) = kernelVectors M s :=
    funext (projectiveResolution_d_gen M s)
  have hfg := realizes_zero_composite (coverDegrees M s) (coverDegrees M (s + 1))
    (coverDegrees M (s + 2)) t ((projectiveResolution M).d s) (kernelVectors M (s + 1))
    (kernelVectors_boundary M s) h
  rw [← he]
  exact hfg

end HigherToposTheory.WielandTower
