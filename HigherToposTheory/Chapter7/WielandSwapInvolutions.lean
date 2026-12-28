module

public import HigherToposTheory.Chapter7.WielandSwapPairs
public import HigherToposTheory.Chapter7.WielandSwapSquare

/-!
# Involutions on the four outputs of a simplex operation
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet

namespace HigherToposTheory.WielandTower.FourOp.Swap

/-- Swapping the outputs within both pairs twice restores the original order. -/
theorem inner_square (m : SimplexCategory) : inner m ≫ inner m = 𝟙 (T m) := by
  rw [inner, tensorHom_comp_tensorHom, square, id_tensorHom_id]

/-- Swapping the two pairs twice restores the original order. -/
theorem outer_square (m : SimplexCategory) : outer m ≫ outer m = 𝟙 (T m) :=
  square (K.obj m ⊗ K.obj m) (K.obj m ⊗ K.obj m)

end HigherToposTheory.WielandTower.FourOp.Swap
