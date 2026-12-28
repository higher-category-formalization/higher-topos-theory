module

public import HigherToposTheory.Chapter7.WielandModelNormalize
public import HigherToposTheory.Chapter7.WielandModelPair
public import HigherToposTheory.Chapter7.WielandModelSupport
public import HigherToposTheory.Chapter7.WielandModelTensor

/-!
# Contraction of the four outputs on a standard simplex

Contract each pair of normalized chain complexes, then tensor the two
homotopies in the order used by `T`. The choice of first vertex is pointwise.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory

namespace HigherToposTheory.WielandTower.FourOp

/-- Contract the four outputs to the first vertex in every factor. -/
noncomputable def outputContraction (m : SimplexCategory) :
    _root_.Homotopy (𝟙 (T m)) (Tmap (collapse m)) := by
  let h := pairHomotopy (contraction m) (contraction m)
  simpa only [id_tensorHom_id] using pairHomotopy h h

/-- The endpoint of the contraction vanishes in every positive total degree. -/
theorem output_supported (m : SimplexCategory) : Supported (Tmap (collapse m)) := by
  have h := tensor_supported (collapse_supported m) (collapse_supported m)
  exact tensor_supported h h

end HigherToposTheory.WielandTower.FourOp
