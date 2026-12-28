module

public import HigherToposTheory.Chapter7.WielandComparisonStrict
public import HigherToposTheory.Chapter7.WielandMatrixDifferential
public import HigherToposTheory.Chapter7.WielandIdentityEvaluation
import HigherToposTheory.Chapter7.WielandEvaluatedFree
import HigherToposTheory.Chapter7.WielandEvaluatedZero
import HigherToposTheory.Chapter7.WielandReadComparison
import HigherToposTheory.Chapter7.WielandComparisonOnto
import HigherToposTheory.Chapter7.WielandEvaluationRestriction
import HigherToposTheory.Chapter7.WielandRealizationRestriction

/-!
# Starting the tower under the original target

For HTT Warning 7.2.2.31, a module map onto shifted pointed cohomology
supplies the comparison into the zeroth product. The first differential
reads the kernel inclusion on the whole product. On the target it reads
the composite with the augmentation, hence is pointed null.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {Z : SSet.{0}} (z : Z _⦋0⦌) (M : UnstableModule) (t : ℕ)

local notation "d" => coverDegrees M 0
local notation "e" => coverDegrees M 1
local notation "D" => (fun i => d i - t)
local notation "F" => (fun i => e i - t)
local notation "y" => gemPoint D

/-- Choose a first matrix and a comparison lifting strictly through its fiber.
Retain the universal evaluation whose restriction reads the first matrix. -/
theorem exists_initial_evaluation (hz : (pointedSquares z).Adem) (hy : (pointedSquares y).Adem)
    (L : M.Hom (shiftedModule (pointedSquares z) t hz))
    (hL : ∀ k, Function.Surjective (L.map k)) :
    ∃ (q : gem D ⟶ gem F) (hq : MatrixAction d e t (kernelVectors M 0) q)
      (j : PMap z y) (b : PMap z (fiberPoint q y (gemPoint F) hq.point)),
      ReadsPoint z d t j.map (by simpa using j.map_eq_of_mem z (Subcomplex.mem_ofSimplex_obj z))
        (BrownGitler.precomp (coverMap M) L) ∧
      (∃ A : PointEvaluation y d t, ReadsPoint y d t (𝟙 _) rfl A ∧
        ∀ i : Σ k, (syzygy M 1).grade k, ∀ h : t ≤ i.1,
          pointRep y (q ≫ gemProjection F i) (congrArg ((gemProjection F i).app _) hq.point) =
            A.map i.1 (kernelVectors M 0 i) h) ∧
      RelCylinder (.ofSimplex z) (j.map ≫ q) (SSet.const (gemPoint F)) ∧
      b.map ≫ fiberProj q (gemPoint F) (pathStart _) (pathEnd _) = j.map ∧
      (∀ n, Function.Surjective (pointPullLinear j n)) ∧
      ∀ n, Function.Surjective (pointPullLinear b n) := by
  let E := BrownGitler.precomp (coverMap M) L
  obtain ⟨j, hj, he⟩ := exists_read_comparison z d t E
  let J := RelativeMorphism.ofSimplex₀ j z y hj
  have hs := comparison_onto z M t j hj E he (by
    intro k a
    obtain ⟨b, hb⟩ := hL k a
    refine ⟨b, ?_⟩
    change L.map k ((coverMap M).map k (freeGen d ⟨k, b⟩)) = a
    exact (congrArg (L.map k) (freeLift_gen d M (fun i => i.2) ⟨k, b⟩)).trans hb)
  obtain ⟨A, ha⟩ := exists_identity_evaluation d t hy
  have hr := evaluation_restriction z d t hz hy j hj A E ha he
  obtain ⟨q, hq, action⟩ := ha.coordinates e (kernelVectors M 0)
  have hn := relCylinder_of_eval_zero z d e t j hj E (kernelVectors M 0) q
    (fun i => realization_restriction z d t hz hy j hj A E hr (hq i)) (by
      intro i
      exact (congrArg (L.map i.1)
        ((kerIn_exact (coverMap M) i.1).apply_apply_eq_zero i.2)).trans (map_zero _))
  obtain ⟨b, hb, hsur⟩ := NextComparison.lift_target (gemLift F q) y (gemPoint F)
    action.point z J hn
  refine ⟨_, action, J, b, he, ?_, hn, hb, hs, fun n => hsur n (hs n)⟩
  exact ⟨A, ha, fun i h => (hq i).value h⟩

/-- Choose a first matrix and a comparison lifting strictly through its fiber.
The comparison and lift are both surjective on pointed cohomology. -/
theorem exists_initial_comparison (hz : (pointedSquares z).Adem) (hy : (pointedSquares y).Adem)
    (L : M.Hom (shiftedModule (pointedSquares z) t hz))
    (hL : ∀ k, Function.Surjective (L.map k)) :
    ∃ (q : gem D ⟶ gem F) (hq : MatrixAction d e t (kernelVectors M 0) q)
      (j : PMap z y) (b : PMap z (fiberPoint q y (gemPoint F) hq.point)),
      ReadsPoint z d t j.map (by simpa using j.map_eq_of_mem z (Subcomplex.mem_ofSimplex_obj z))
        (BrownGitler.precomp (coverMap M) L) ∧
      (∃ G : (syzygy M 1).Hom (shiftedModule (pointedSquares y) t hy),
        ∀ i : Σ k, (syzygy M 1).grade k, ∀ h : t ≤ i.1,
          pointRep y (q ≫ gemProjection F i) (congrArg ((gemProjection F i).app _) hq.point) =
            G.map i.1 i.2 h) ∧
      RelCylinder (.ofSimplex z) (j.map ≫ q) (SSet.const (gemPoint F)) ∧
      b.map ≫ fiberProj q (gemPoint F) (pathStart _) (pathEnd _) = j.map ∧
      (∀ n, Function.Surjective (pointPullLinear j n)) ∧
      ∀ n, Function.Surjective (pointPullLinear b n) := by
  obtain ⟨q, hq, j, b, hj, ⟨A, _, hA⟩, hn, hb, hs, ht⟩ :=
    exists_initial_evaluation z M t hz hy L hL
  exact ⟨q, hq, j, b, hj, ⟨BrownGitler.precomp (kerIn (coverMap M)) A, hA⟩, hn, hb, hs, ht⟩

end HigherToposTheory.WielandTower
