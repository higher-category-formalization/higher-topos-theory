module

public import HigherToposTheory.Chapter7.WielandModelSupport
public import HigherToposTheory.Chapter7.WielandModelTensor

/-!
# Contraction of the four outputs on a standard simplex

The fourfold collapse is supported in degree zero.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory

namespace HigherToposTheory.WielandTower.FourOp

/-- The endpoint of the contraction vanishes in every positive total degree. -/
theorem output_supported (m : SimplexCategory) : Supported (Tmap (collapse m)) := by
  have h := tensor_supported (collapse_supported m) (collapse_supported m)
  exact tensor_supported h h

end HigherToposTheory.WielandTower.FourOp
