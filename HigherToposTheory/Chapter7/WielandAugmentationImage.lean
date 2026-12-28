module

public import HigherToposTheory.Chapter7.WielandFreeCover

/-!
# The image of the first projection

For HTT Warning 7.2.2.31, the initial comparison reads the augmentation on
evaluated free classes. Full kernel equality therefore reduces to representing
each class in the projection image by an evaluated free class.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- Once `p ∘ A` has the augmentation kernel, `r` detects zero on the image of
`p` exactly when that image is already attained on the free cover. -/
theorem augmentation_image {M B F Z : UnstableModule}
    (A : (freeCover M).Hom B) (p : B.Hom F) (r : F.Hom Z) (L : M.Hom Z)
    (hL : ∀ k, Function.Bijective (L.map k))
    (hr : ∀ k a, r.map k (p.map k (A.map k a)) = L.map k ((coverMap M).map k a))
    (hk : ∀ k a, p.map k (A.map k a) = 0 ↔ (coverMap M).map k a = 0) :
    (∀ k b, r.map k (p.map k b) = 0 → p.map k b = 0) ↔
      ∀ k b, ∃ a, p.map k (A.map k a) = p.map k b := by
  constructor
  · intro detect k b
    obtain ⟨x, hx⟩ := (hL k).surjective (r.map k (p.map k b))
    obtain ⟨a, ha⟩ := coverMap_onto M k x
    refine ⟨a, ?_⟩
    rw [← sub_eq_zero, ← map_sub]
    apply detect
    rw [map_sub, map_sub, hr, ha, hx, sub_self]
  · intro generate k b hb
    obtain ⟨a, ha⟩ := generate k b
    rw [← ha, hk]
    apply (hL k).injective
    rw [← hr, ha, hb, map_zero]

end HigherToposTheory.WielandTower
