module

public import HigherToposTheory.Chapter7.WielandResolutionRead

/-!
# The action of the free resolution differential

Use the kernel inclusion on each generator of the next free cover.
The loop action involves the very same matrix, evaluated one degree lower.
-/

@[expose] public noncomputable section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

variable (M : UnstableModule) (s t : ℕ)

/-- Original generator degrees, before shifting the product. -/
abbrev coverDegrees (i : Σ k, (syzygy M s).grade k) : ℕ := i.1

/-- Images of the generators under the resolution differential. -/
def kernelVectors (i : Σ k, (syzygy M (s + 1)).grade k) :
    (freeOn (coverDegrees M s)).grade i.1 :=
  (kerIn (coverMap (syzygy M s))).map i.1 i.2

/-- A cochain on the source of the geometric map gives a tuple of loop coefficients. -/
def sourceLoopTuple
    (b : ((projectiveResolution M).P s).Hom (positivePolynomialTensor (single (s + 1 + t)))) :
    PositiveTuple (fun i => generatorDegree M s (s + t) i - 1) :=
  fun i => let x := (resolutionTupleEquiv M s (s + 1 + t)).symm b i
           ⟨x.val, fun h => x.property (by
             rw [show s + 1 + t = s + t + 1 by omega, generatorDegree_succ_shift]
             exact h)⟩

theorem reads_sourceLoopTuple
    (b : ((projectiveResolution M).P s).Hom (positivePolynomialTensor (single (s + 1 + t)))) :
    Reads (coverDegrees M s) (s + 1 + t) (sourceLoopTuple M s t b) b := by
  intro i hi
  have h := resolutionTupleEquiv_gen M s (s + 1 + t)
    ((resolutionTupleEquiv M s (s + 1 + t)).symm b) i hi
  rw [Equiv.apply_symm_apply] at h
  exact h

variable {q : gem (generatorDegree M s (s + t)) ⟶ gem (generatorDegree M (s + 1) (s + t))}
    (h : MatrixAction (coverDegrees M s) (coverDegrees M (s + 1)) (s + t) (kernelVectors M s) q)

/-- The detected map is precomposition by the resolution differential on positive generators. -/
theorem differential_coeff
    (a : ((projectiveResolution M).P s).Hom (positivePolynomialTensor (single (s + t))))
    (i : Σ k, (syzygy M (s + 1)).grade k) (hi : s + t < i.1) :
    a.map i.1 ((kerIn (coverMap (syzygy M s))).map i.1 i.2) =
    (cyclicDetection M (s + 1) (s + t)
      (pushClass q h.point ((cyclicDetection M s (s + t)).symm a))).map i.1
        (freeGen (coverDegrees M (s + 1)) i) := by
  have ha := reads_cyclicDetection M s (s + t) ((cyclicDetection M s (s + t)).symm a)
  rw [Equiv.apply_symm_apply] at ha
  apply (shiftedPolynomialEquiv (s + t) i.1 hi).injective
  exact (h.coeff _ a ha i hi).trans (reads_cyclicDetection M (s + 1) (s + t) _ i hi).symm

/-- A coboundary has the explicit loop representative coming from its primitive. -/
theorem differential_loop
    (b : ((projectiveResolution M).P s).Hom (positivePolynomialTensor (single (s + 1 + t))))
    (a : ((projectiveResolution M).P (s + 1)).Hom (positivePolynomialTensor (single (s + 1 + t))))
    (ha : ∀ i : Σ k, (syzygy M (s + 1)).grade k,
      s + 1 + t < i.1 → b.map i.1 ((kerIn (coverMap (syzygy M s))).map i.1 i.2) =
        a.map i.1 (freeGen (coverDegrees M (s + 1)) i)) :
    pushClass (loopMap q _ _ h.point) (loopMap_point q _ _ h.point)
      (cyclicLoopClass _ (sourceLoopTuple M s t b)) = loopCochain M s t a := by
  have hl := h.loops
  rw [show s + t + 1 = s + 1 + t by omega] at hl
  refine hl _ b (loopCoefficientEquiv M s t a) (reads_sourceLoopTuple M s t b) ?_
  intro i hi
  exact (congrArg (shiftedPolynomialEquiv (s + 1 + t) i.1 hi) (ha i hi)).trans
    (reads_loopCoefficientEquiv M s t a i hi)

end HigherToposTheory.WielandTower
