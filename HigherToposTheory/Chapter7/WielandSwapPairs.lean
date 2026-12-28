module

public import HigherToposTheory.Chapter7.WielandSwapNatural

/-!
# Interchanges of the four outputs of a simplex operation
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet

namespace HigherToposTheory.WielandTower.FourOp.Swap

noncomputable section

/-- Exchange the two pairs of outputs. -/
def outer (m : SimplexCategory) : T m ⟶ T m :=
  braid (K.obj m ⊗ K.obj m) (K.obj m ⊗ K.obj m)

/-- Exchange the two outputs within each pair simultaneously. -/
def inner (m : SimplexCategory) : T m ⟶ T m :=
  braid (K.obj m) (K.obj m) ⊗ₘ braid (K.obj m) (K.obj m)

/-- The same interchange in both pairs commutes with exchanging the pairs. -/
theorem commute (m : SimplexCategory) : inner m ≫ outer m = outer m ≫ inner m :=
  natural (braid (K.obj m) (K.obj m)) (braid (K.obj m) (K.obj m))

end

end HigherToposTheory.WielandTower.FourOp.Swap
