module

public import HigherToposTheory.Chapter7.WielandModelBase

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp

/-- Collapse factors through the point, whose normalized chains vanish in positive degrees. -/
public theorem collapse_supported (m : SimplexCategory) : Supported (K.map (collapse m)) := by
  intro n
  let p := SimplexCategory.const m ⦋0⦌ 0
  let v := SimplexCategory.const ⦋0⦌ m 0
  have h : IsZero ((K.obj ⦋0⦌).X (n+1)) :=
    (Δ[0]).isZero_normalizedChainComplex_X_of_hasDimensionLT Exchange.R (n+1) 1
  change (K.map (p ≫ v)).f (n+1) = 0
  rw [K.map_comp, HomologicalComplex.comp_f, h.eq_zero_of_tgt ((K.map p).f (n+1)), zero_comp]

end HigherToposTheory.WielandTower.FourOp
