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

/-- Ambient postcomposition through the collapse of the first edge of Δ². -/
example :
    let e : (Δ[1] : SSet.{0}) ⟶ Δ[2] := SSet.stdSimplex.δ (2 : Fin 3)
    let p : (Δ[2] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.σ 0)
    cartesianLiftNestedSliceChange e p ≫ (cartesianLiftNestedSliceIso (e ≫ p)).hom =
      (cartesianLiftNestedSliceIso e).hom ≫ simplicialOvercategoryPostcomp e p :=
  cartesianLiftNestedSliceIso_ambient _ _

/-- Check the actual strict-fiber pullback over a nonconstant lifted edge. -/
example :
    let e : (Δ[1] : SSet.{0}) ⟶ Δ[2] := SSet.stdSimplex.δ (2 : Fin 3)
    let p : (Δ[2] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.σ 0)
    IsPullback (cartesianLiftStrictSliceComparison e p)
      (simplicialOvercategoryProjection (cartesianLiftStrictPoint e p))
      (simplicialOvercategoryRelativeComparison targetFace e p) (cartesianLiftStrictFiberToRelative e p) :=
  cartesianLiftStrictFiber_isPullback _ _


/-- The same nonconstant lifted edge uses the actual strict projection in the lifting theorem. -/
example {U V : SSet.{0}} (j : U ⟶ V) :
    let e : (Δ[1] : SSet.{0}) ⟶ Δ[2] := SSet.stdSimplex.δ (2 : Fin 3)
    let p : (Δ[2] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.σ 0)
    HasLiftingProperty j (simplicialOvercategoryRelativeComparison targetFace e p) →
      HasLiftingProperty j (simplicialOvercategoryProjection (cartesianLiftStrictPoint e p)) :=
  cartesianLiftStrictProjection_hasLiftingProperty _ _ j


/-- The strict comparison also specializes over the genuinely nondegenerate identity base edge. -/
example :
    let e : (Δ[1] : SSet.{0}) ⟶ Δ[2] := SSet.stdSimplex.δ (1 : Fin 3)
    let p : (Δ[2] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.σ 0)
    e ≫ p = 𝟙 (Δ[1] : SSet.{0}) ∧
      IsPullback (cartesianLiftStrictSliceComparison e p)
        (simplicialOvercategoryProjection (cartesianLiftStrictPoint e p))
        (simplicialOvercategoryRelativeComparison targetFace e p) (cartesianLiftStrictFiberToRelative e p) := by
  refine ⟨?_, cartesianLiftStrictFiber_isPullback _ _⟩
  change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
      SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = _
  rw [← SSet.stdSimplex.map_comp, SimplexCategory.δ_comp_σ_succ' (by decide)]
  exact CategoryTheory.Functor.map_id SSet.stdSimplex _

#print axioms cartesianLiftStrictProjection_hasLiftingProperty

#print axioms cartesianLiftStrictFiber_isPullback
#print axioms cartesianLiftSlicePoint_postcomp
#print axioms cartesianLiftNestedSliceIso_ambient
#print axioms cartesianLiftNestedSliceIso
#print axioms cartesianLiftNestedSliceHomEquiv_naturality
#print axioms cartesianLiftNestedSliceHomEquiv_target
#print axioms cartesianLiftNestedSliceIso_constant

end
end HigherToposTheory.CartesianLiftSliceComparisonTests
