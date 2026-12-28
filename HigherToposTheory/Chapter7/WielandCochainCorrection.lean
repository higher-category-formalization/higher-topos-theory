module

public import HigherToposTheory.Chapter7.WielandCochain
public import HigherToposTheory.Chapter7.WielandMapDifference

/-!
# Correcting a cochain in a projective resolution

In the dimension shift for Strom's Theorem 19, a primitive in the middle
module must take values in the kernel of the quotient map. Subtracting a
lifted coboundary achieves this without changing its coboundary.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

open BrownGitler

/-- If the image of a cochain is a boundary, correct it to land in the kernel
while preserving its values on the incoming differential. -/
theorem Resolution.correct {M I Q : UnstableModule} (R : Resolution M) (s : ℕ)
    (v : I.Hom Q) (hv : ∀ k, Function.Surjective (v.map k))
    (g : (R.P s).Hom I) (hg : R.Boundary s (precomp g v)) :
    ∃ g0 : (R.P s).Hom I, (∀ k x, v.map k (g0.map k x) = 0) ∧
      ∀ k x, g0.map k ((R.d s).map k x) = g.map k ((R.d s).map k x) := by
  cases s with
  | zero => exact ⟨g, hg, fun _ _ => rfl⟩
  | succ s =>
    obtain ⟨f, hf⟩ := hg
    obtain ⟨l, hl⟩ := R.projective s I Q v hv f
    refine ⟨difference g (precomp (R.d s) l), ?_, ?_⟩
    · intro k x
      rw [difference_apply, map_sub]
      change v.map k (g.map k x) - v.map k (l.map k ((R.d s).map k x)) = 0
      rw [hl, hf]
      exact sub_self _
    · intro k x
      simp only [difference_apply, precomp, LinearMap.comp_apply,
        (R.exact s k).apply_apply_eq_zero, map_zero, sub_zero]

end HigherToposTheory.WielandUnstableSquares.TensorResolution
