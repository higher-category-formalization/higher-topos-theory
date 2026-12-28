module

public import HigherToposTheory.Chapter7.WielandCochain
public import HigherToposTheory.Chapter7.WielandMapDifference

/-!
# The relation cocycle for HTT Warning 7.2.2.31

When a cochain takes relations into the image of base pullback, its restriction
to relations defines a cocycle with coefficients in that image. Only the
inclusion of the image needs to be injective.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

variable {M B I : UnstableModule} (R : Resolution M) (s : ℕ)

/-- A factorization of the restriction of `D` along the differential through
a degreewise injection is a cocycle. -/
theorem relation_cycle (D : (R.P s).Hom B) (i : I.Hom B)
    (hi : ∀ k, Function.Injective (i.map k)) (f : (R.P (s + 1)).Hom I)
    (hf : ∀ k x, i.map k (f.map k x) = D.map k ((R.d s).map k x)) :
    R.Cycle (s + 1) f := by
  intro k x
  apply hi k
  rw [hf, (R.exact s k).apply_apply_eq_zero, map_zero, map_zero]

/-- An image-valued correction of the cochain changes the relation cocycle
by the coboundary of that correction. -/
theorem relation_difference_boundary (D D2 : (R.P s).Hom B) (i : I.Hom B)
    (hi : ∀ k, Function.Injective (i.map k)) (f f2 : (R.P (s + 1)).Hom I)
    (hf : ∀ k x, i.map k (f.map k x) = D.map k ((R.d s).map k x))
    (hf2 : ∀ k x, i.map k (f2.map k x) = D2.map k ((R.d s).map k x))
    (H : (R.P s).Hom I) (hH : ∀ k x, i.map k (H.map k x) = D.map k x - D2.map k x) :
    R.Boundary (s + 1) (difference f f2) := by
  refine ⟨H, ?_⟩
  intro k x
  apply hi k
  rw [hH, difference_apply, map_sub, hf, hf2]

end HigherToposTheory.WielandUnstableSquares.TensorResolution
