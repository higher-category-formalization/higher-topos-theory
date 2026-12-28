module

public import HigherToposTheory.Chapter7.WielandSwapPairs

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet

namespace HigherToposTheory.WielandTower.FourOp.Swap

/-- Interchange the two factors within each pair of outputs. -/
noncomputable def innerMap : outputs ⟶ outputs where
  app := inner
  naturality _ _ f := by
    simp only [outputs, Tmap, inner, tensorHom_comp_tensorHom, natural (K.map f) (K.map f)]

@[simp] theorem innerMap_app (m : SimplexCategory) : innerMap.app m = inner m := rfl

/-- Interchange the two pairs of outputs. -/
noncomputable def outerMap : outputs ⟶ outputs where
  app := outer
  naturality _ _ f := natural (K.map f ⊗ₘ K.map f) (K.map f ⊗ₘ K.map f)

@[simp] theorem outerMap_app (m : SimplexCategory) : outerMap.app m = outer m := rfl

end HigherToposTheory.WielandTower.FourOp.Swap
