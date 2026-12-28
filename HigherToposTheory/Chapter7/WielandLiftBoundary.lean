module

public import HigherToposTheory.Chapter7.WielandLiftBase

/-!
# The shuffle differential in normalized permutation chains
-/

public section
open CategoryTheory CategoryTheory.Limits SSet

namespace HigherToposTheory.WielandTower.ShuffleLift
open ShuffleBasis Exchange

/-- The two directions act on the embedded shuffle by left multiplication by
`a` and `b`. There is no horizontal contribution when `p = 0`. -/
theorem image_boundary (n p : ℕ) :
    image (n+1) p ≫ C.d (n+1) n =
      (if p = 0 then 0 else image n (p-1) ≫ (N (L a)).f n + image n (p-1)) +
      (image n p ≫ (N (L b)).f n + image n p) := by
  let F := normalizedChainComplexMap inclusion R
  rw [Exchange.image, Category.assoc, F.comm, ← Category.assoc, Walk.shuffle_boundary]
  have ha : embed (1, 0) = a := by simp [embed]
  have hb : embed (0, 1) = b := by simp [embed]
  split <;> simp only [F, Preadditive.add_comp, zero_add, image_translate _ _ (1, 0),
    image_translate _ _ (0, 1), ha, hb] <;> rfl

end HigherToposTheory.WielandTower.ShuffleLift
