module
public import HigherToposTheory.Chapter7.WielandFourCutVanish
public import HigherToposTheory.Chapter7.WielandFourCutLeaf
public import HigherToposTheory.Chapter7.WielandFourCutJoin

public section
open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis

/-- Both orientations of the inner diagonal vanish on degenerate simplices. -/
theorem inner_zero {N : ℕ} {m : SimplexCategory} (s : ℕ) (x : ZMod 2)
    (β : ⦋N⦌ ⟶ m) (hb : ¬ Mono β) : innerCut s x β = 0 := by
  unfold innerCut
  refine allCuts_zero s β _ ?_ hb
  intro p q h l r hy
  rcases hy with hl | hr
  · simp only [leaf_zero l hl, join_zero_left, join_zero_right, ite_self]
  · simp only [leaf_zero r hr, join_zero_left, join_zero_right, ite_self]

end HigherToposTheory.WielandTower.FourOp.Specialize
