module

public import HigherToposTheory.Chapter7.WielandPathEndpoints
public import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration

/-!
# The path fibration for the Wieland tower

The mapping path fiber for HTT Warning 7.2.2.31 uses the categorical product
of the two endpoint targets. The shared endpoint fibration uses the Cartesian
tensor, so we identify the two products by their projections.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (arrowEndpoints fibration_arrowEndpoints)
open scoped SSet.modelCategoryQuillen

namespace HigherToposTheory.WielandTower

/-- Simultaneous evaluation at the start and end of a path is a Kan fibration. -/
theorem pathPair_fibration (Y : SSet.{0}) [Y.KanComplex] :
    Fibration (prod.lift (pathStart Y) (pathEnd Y)) := by
  let e : Y ⊗ Y ≅ Y ⨯ Y :=
    { hom := prod.lift (fst Y Y) (snd Y Y)
      inv := lift prod.fst prod.snd
      hom_inv_id := by apply CartesianMonoidalCategory.hom_ext <;> simp
      inv_hom_id := by apply prod.hom_ext <;> simp }
  have h : prod.lift (pathStart Y) (pathEnd Y) = arrowEndpoints Y ≫ e.hom := by
    apply prod.hom_ext <;> simp [e, arrowEndpoints] <;> rfl
  rw [h]
  have : Fibration (arrowEndpoints Y) := fibration_arrowEndpoints Y
  have : IsIso e.hom := ⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩
  infer_instance

end HigherToposTheory.WielandTower
