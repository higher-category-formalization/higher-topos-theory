module

public import HigherToposTheory.Chapter7.WielandGeneratorDifferential
public import HigherToposTheory.Chapter7.WielandMatrixDifferential

/-!
# The next resolution differential on loop classes

For the connecting classes in the tower for HTT Warning 7.2.2.31, the product
shift stays fixed as the resolution advances. Looping raises the cochain
shift by one at both ends of the matrix.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- The loop of the next matrix sends a cochain to the tuple obtained by
evaluating it on the kernel vectors above the loop shift. -/
theorem exists_loop_differential (M : UnstableModule) (s t : ℕ)
    {g : gem (generatorDegree M (s + 1) (s + t)) ⟶ gem (generatorDegree M (s + 2) (s + t))}
    (hg : MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t)
      (kernelVectors M (s + 1)) g)
    (b : ((projectiveResolution M).P (s + 1)).Hom (positivePolynomialTensor (single (s + 1 + t)))) :
    ∃ a : PositiveTuple (fun i => generatorDegree M (s + 2) (s + t) i - 1),
      pushClass (loopMap g _ _ hg.point) (loopMap_point g _ _ hg.point)
        (loopCochain M s t b) = cyclicLoopClass _ a ∧
      ReadsOn (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + 1 + t)
        (kernelVectors M (s + 1)) a b := by
  let c := BrownGitler.precomp ((projectiveResolution M).d (s + 1)) b
  let u := (resolutionTupleEquiv M (s + 2) (s + 1 + t)).symm c
  have shift : s + 1 + t = s + t + 1 := by omega
  let a : PositiveTuple (fun i => generatorDegree M (s + 2) (s + t) i - 1) :=
    fun i => ⟨(u i).val, fun h => (u i).property (by
      rw [shift, generatorDegree_succ_shift]
      exact h)⟩
  have ha : ReadsOn (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + 1 + t)
      (kernelVectors M (s + 1)) a b := by
    intro i hi
    have h := resolutionTupleEquiv_gen M (s + 2) (s + 1 + t) u i hi
    rw [show resolutionTupleEquiv M (s + 2) (s + 1 + t) u = c from
      Equiv.apply_symm_apply _ _] at h
    exact (congrArg (fun v => shiftedPolynomialEquiv (s + 1 + t) i.1 hi (b.map i.1 v))
      (projectiveResolution_d_gen M (s + 1) i).symm).trans h
  have hl := hg.loops
  rw [← shift] at hl
  exact ⟨a, hl _ b a (reads_loopCoefficientEquiv M s t b) ha, ha⟩

end HigherToposTheory.WielandTower
