module
public import HigherToposTheory.Chapter7.WielandFourCutJoin
public import HigherToposTheory.Chapter7.WielandFourCutLeaf
public import HigherToposTheory.Chapter7.WielandFourCutMap

public section
open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis

/-- The binary cut commutes with simplex maps in either order of the two faces. -/
theorem inner_map {N : ℕ} {m l : SimplexCategory} (s : ℕ) (x : ZMod 2)
    (β : ⦋N⦌ ⟶ m) (f : m ⟶ l) :
    (K.map f ⊗ₘ K.map f).f (N+s) (innerCut s x β) = innerCut s x (β ≫ f) := by
  unfold innerCut
  refine allCuts_map s β f _ _ ((K.map f ⊗ₘ K.map f).f (N+s)).hom.toAddMonoidHom ?_
  intro p q h u v
  split <;> simp only [LinearMap.toAddMonoidHom_coe, join_map, leaf_map]

end HigherToposTheory.WielandTower.FourOp.Specialize
