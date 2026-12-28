module

public import HigherToposTheory.Chapter7.WielandFirstAttachment

/-!
# Pullback along the next free differential

A tuple reading the kernel vectors for a cochain reads the generators
of its pullback. The shifted degree in this assertion is arbitrary.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable (M : UnstableModule) (s t : ℕ)

/-- The loop coefficients on the images of the generators give precisely
the cochain obtained by precomposing with the resolution differential. -/
theorem reads_differential {D : (Σ k, (syzygy M (s + 1)).grade k) → ℕ} {a : PositiveTuple D}
    {b : ((projectiveResolution M).P s).Hom (positivePolynomialTensor (single t))}
    (h : ReadsOn (coverDegrees M s) (coverDegrees M (s + 1)) t (kernelVectors M s) a b) :
    Reads (coverDegrees M (s + 1)) t a (BrownGitler.precomp ((projectiveResolution M).d s) b) := by
  intro i hi
  exact (congrArg (shiftedPolynomialEquiv t i.1 hi)
    (congrArg (b.map i.1) (projectiveResolution_d_gen M s i))).trans (h i hi)

/-- The outgoing map for an attachment at stage `s` uses the next differential
but retains the shift of the current stage until after looping. -/
theorem exists_outgoing_map :
    ∃ g : gem (generatorDegree M (s + 1) (s + t)) ⟶ gem (generatorDegree M (s + 2) (s + t)),
      MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t)
        (kernelVectors M (s + 1)) g :=
  realizes_matrix _ _ _ _ (generatorDegree_eq M (s + 1) (s + t))
    (generatorDegree_eq M (s + 2) (s + t))

/-- Lowering the outgoing degrees once gives the product for the next stage. -/
theorem outgoing_degrees :
    generatorDegree M (s + 2) (s + 1 + t) =
      fun i => generatorDegree M (s + 2) (s + t) i - 1 := by
  rw [show s + 1 + t = s + t + 1 by omega]
  exact funext (generatorDegree_succ_shift M (s + 2) (s + t))

end HigherToposTheory.WielandTower
