module
public import HigherToposTheory.Chapter7.WielandFourCutInnerMap
public import HigherToposTheory.Chapter7.WielandFourCutJoin
public import HigherToposTheory.Chapter7.WielandFourCutMap

public section
open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis

/-- Postcomposition carries the nested cut to the cut of the image simplex,
for either order of the outer faces and both orientations of each inner cut. -/
theorem four_map {N n : ℕ} {m l : SimplexCategory} (k s t : ℕ)
    (hn : k+(s+t) = n) (z x y : ZMod 2) (β : ⦋N⦌ ⟶ m) (f : m ⟶ l) :
    (Tmap f).f (n+N) (fourCut k s t hn z x y β) = fourCut k s t hn z x y (β ≫ f) := by
  unfold fourCut
  refine allCuts_map k β f _ _ ((Tmap f).f (n+N)).hom.toAddMonoidHom ?_
  intro p q h u v
  simp only [LinearMap.toAddMonoidHom_coe, Tmap]
  split <;> rw [join_map, inner_map, inner_map]

end HigherToposTheory.WielandTower.FourOp.Specialize
