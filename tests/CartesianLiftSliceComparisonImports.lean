module
import HigherToposTheory.Chapter2.CartesianLiftSliceComparison

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.CartesianLiftSliceComparisonTests

open CartesianLiftSliceComparison

noncomputable section

/-- Nondegenerate base-edge witness for the actual nested-overcategory comparison. -/
example :
    simplicialOvercategory (cartesianLiftSlicePoint (𝟙 (Δ[1] : SSet.{0}))) ≅
      simplicialOvercategory (𝟙 (Δ[1] : SSet.{0})) :=
  cartesianLiftNestedSliceIso (𝟙 (Δ[1] : SSet.{0}))

/-- At the nondegenerate edge the chosen image repeats its source, not target. -/
example :
    (simplicialOvercategoryHomEquiv (𝟙 (Δ[1] : SSet.{0})) Δ[0]
      (cartesianLiftDoubleSlicePoint (𝟙 (Δ[1] : SSet.{0})) ≫
        (cartesianLiftNestedSliceIso (𝟙 (Δ[1] : SSet.{0}))).hom)).val =
      (simplicialJoinStdIso 0 1).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ 0) := by
  simpa only [Category.comp_id] using cartesianLiftNestedSliceIso_constant (𝟙 (Δ[1] : SSet.{0}))

/-- The other degeneracy repeats the target, so the orientation is observable. -/
example : SimplexCategory.σ (0 : Fin 2) ≠ SimplexCategory.σ (1 : Fin 2) := by
  intro h
  have hh := congrArg (fun f : (⦋2⦌ ⟶ ⦋1⦌) => f.toOrderHom (1 : Fin 3)) h
  exact (by decide : (0 : Fin 2) ≠ 1) hh

#print axioms cartesianLiftNestedSliceIso
#print axioms cartesianLiftNestedSliceHomEquiv_naturality
#print axioms cartesianLiftNestedSliceHomEquiv_target
#print axioms cartesianLiftNestedSliceIso_constant

end
end HigherToposTheory.CartesianLiftSliceComparisonTests
