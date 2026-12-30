module

public import Examples.SpacesSliceSphereTransport
public import HigherToposTheory.Chapter6.SpacesSliceSphereBridge
import all Examples.SpacesSliceRestrictionTest

/-!
# The sphere leg for the moving realization of the transposition

The last leg is evaluated on the moving pair from the cylinder example.
Over each vertex it gives the transposed graph, not the diagonal.
-/

public section

noncomputable section

open CategoryTheory HomotopicalAlgebra MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories HigherToposTheory.BisimplicialDiagonal
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.SpacesSliceMapping.VertexExample

attribute [local instance] kanQuillenModelCategory coherentIso_kanComplex cylinderKan
  cylinder_fibration cotensor_kan cotensor_fibration swapGraph_mono verticesKan

/-- The actual last leg, including its source, projected simplex, and truncation. -/
theorem swap_final_leg :
    ∃ ev : Edge (overcategoryVertex (spacesEdge
            (leftFibrationCotensorProjection cylinder.{u} ∂Δ[1])))
          (overcategoryVertex (spacesEdge cylinder)),
      SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge 0 ≫ strictSphereCone cylinder 0 ≫
        strictSliceComparison coherentIso ∧
      (ev.map (simplicialOvercategoryProjection _)).edge = (spacesEdge (sphereEval cylinder 0)).edge ∧
      HasFinalRelativeTruncation 0 ev :=
  (strictSphereCone_final_leg cylinder 1 swap swapGraph swapGraph_weak
    (CartesianMonoidalCategory.lift_fst _ _) (swap_final 1) 0 (by decide)).2

/-- Moving evaluation of the last leg recovers the replacement graph over `swap`. -/
theorem swap_pair_eval : movingPair.{u} ≫ sphereEval cylinder 0 = swap ≫ swapGraph := by
  rw [sphereEval_eq, swapGraph, CartesianMonoidalCategory.comp_lift, swap_involutive,
    Category.comp_id]
  exact movingPair_last

theorem swap_pair_off_diagonal (v : coherentIso.{u} _⦋0⦌) :
    (movingPair ≫ sphereEval cylinder 0).app _ v ≠ (lift (𝟙 coherentIso.{u}) (𝟙 _)).app _ v := by
  rw [sphereEval_eq]
  have h := movingPair_distinct v
  rw [movingPair_first] at h
  exact Ne.symm h

/-- For this moving realization only recognition for the cylinder itself is required. -/
theorem swap_connective_of_cylinder_limits (n : ℕ)
    (hl : ∀ k : ℕ, k < n → IsLimitDiagram (strictSphereCone cylinder.{u} k)) :
    IsNConnective (((n : WithTop ℕ) : WithBot (WithTop ℕ))) (spacesEdge swap.{u}) :=
  isNConnective_of_replacement_limits swap swapGraph cylinder swapGraph_weak
    (CartesianMonoidalCategory.lift_fst _ _) n (swap_final n) hl

/-- At degree zero no limit recognition is needed, even for the realization
which is not a weak equivalence (`not_weak_realizationMap`). -/
theorem inclusion_connective_via_bridge :
    IsNConnective ((((0 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)))
      (spacesEdge (inclusion coherentIso.{u})) := by
  refine isNConnective_spacesEdge_of_replacement_of_strictSphereCone_limits
    (X := vertices coherentIso) (Y := coherentIso) (diagramMap coherentIso) 0 ?_
    (realizationIso (rows (vertices coherentIso))).hom (realizationIso (rows coherentIso)).hom _
    (simplicialGeometricWeakEquivalences.of_isIso (realizationIso (rows (vertices coherentIso))).hom)
    (simplicialGeometricWeakEquivalences.of_isIso (realizationIso (rows coherentIso)).hom)
    (realization_square coherentIso) ?_
  · intro d hd
    rw [Nat.eq_zero_of_le_zero hd, diagramMap_zero]
    exact simplicialGeometricWeakEquivalences.of_isIso (𝟙 _)
  · intro Z _ q _ k hk
    exact False.elim (Nat.not_lt_zero k hk)

end HigherToposTheory.SpacesSliceMapping.VertexExample
