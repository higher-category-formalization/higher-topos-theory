module

public import HigherToposTheory.Chapter7.WielandExchangeTranslation
public import HigherToposTheory.Chapter7.WielandWalkDifferential

/-!
# Alternating shuffles modulo left translation
-/

public section
open CategoryTheory SSet

namespace HigherToposTheory.WielandTower.Exchange

/-- Every translation-invariant linear map kills the boundary of the embedded shuffle. -/
theorem image_cycle (n p : ℕ) :
    orbitEq (image (n+1) p ≫ C.d (n+1) n) 0 := by
  intro V q hq
  let F := normalizedChainComplexMap inclusion R
  rw [image, Category.assoc (Walk.shuffle _ _ _), F.comm,
    ← Category.assoc (Walk.shuffle _ _ _), Category.assoc, Limits.zero_comp]
  refine Walk.shuffle_cycle n p 0 (Preadditive.rightComp R (F.f n ≫ q)) ?_
  intro k w
  change Walk.shuffle n k w ≫ F.f n ≫ q = Walk.shuffle n k 0 ≫ F.f n ≫ q
  rw [← Category.assoc, image_translate, Category.assoc, hq]
  exact Category.assoc _ _ _

end HigherToposTheory.WielandTower.Exchange
