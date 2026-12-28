module

public import HigherToposTheory.Chapter7.WielandModelPrism

@[expose] public section
open CategoryTheory SSet

namespace HigherToposTheory.WielandTower.FourOp

/-- Contract the normalized chains of a standard simplex to its first vertex.
The prism starts at the vertex, so we reverse the homotopy after normalization. -/
noncomputable def contraction (m : SimplexCategory) :
    _root_.Homotopy (𝟙 (K.obj m)) (K.map (collapse m)) := by
  have hid : normalizedChainComplexMap (𝟙 (stdSimplex.obj m)) Exchange.R = 𝟙 (K.obj m) :=
    (normalizedChainComplexFunctorObj Exchange.R).map_id _
  rw [← hid]
  exact (Exchange.norm (simplexPrism m)).symm

end HigherToposTheory.WielandTower.FourOp
