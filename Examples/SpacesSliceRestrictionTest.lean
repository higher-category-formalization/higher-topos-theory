module

public import Examples.SpacesSliceCoskeleton
import all Examples.SpacesSliceCoskeleton
public import HigherToposTheory.Chapter6.SpacesSliceRestrictionTest

/-!
# Moving evaluation over the walking isomorphism

The two points of a relative zero-sphere are the diagonal and the graph of
transposition. Evaluation at the last vertex sees the latter, not the former.
-/

public section

noncomputable section

open CategoryTheory Limits HomotopicalAlgebra MonoidalClosed MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories HigherToposTheory.RealizationConnectivity
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.SpacesSliceMapping.VertexExample

attribute [local instance] kanQuillenModelCategory coherentIso_kanComplex cylinder_fibration

local instance cylinderKan : (coherentIso.{u} ⊗ coherentIso.{u}).KanComplex :=
  isFibrant_of_fibration cylinder

abbrev sphere (k : ℕ) : SSet.{u} := ∂Δ[k + 1]

local instance powerKan (k : ℕ) : (leftFibrationCotensor cylinder.{u} (sphere k)).KanComplex := by
  let : Fibration (leftFibrationCotensorProjection cylinder.{u} (sphere k)) :=
    (fibration_iff _).2 <| (fibrations SSet.{u}).of_isPullback
      (IsPullback.of_hasPullback ((ihom (sphere.{u} k)).map cylinder.{u}) (curry (snd _ _)))
      (mem_fibrations ((ihom (sphere.{u} k)).map cylinder.{u}))
  exact isFibrant_of_fibration (leftFibrationCotensorProjection cylinder (sphere k))

/-- The literal evaluation on the pullback defining the relative power. -/
def atVertex {k : ℕ} (v : (sphere.{u} k) _⦋0⦌) :
    leftFibrationCotensor cylinder (sphere k) ⟶ coherentIso ⊗ coherentIso :=
  lift (SSet.const v) (𝟙 _) ≫ uncurry (pullback.fst ((ihom (sphere.{u} k)).map cylinder.{u})
    (curry (snd (sphere.{u} k) coherentIso)))

theorem cylinder_final (n : ℕ) :
    HasFinalRelativeTruncation ((n : ℤ) - 1) (spacesEdge cylinder.{u}) :=
  (hasFinalRelativeTruncation_iff_boundary cylinder n cylinder (𝟙 _)
    (simplicialGeometricWeakEquivalences.of_isIso _) (Category.id_comp _)).2
      fun m _ ↦ cylinder_boundary_lifts m

theorem cylinder_evaluation_final (k : ℕ) :
    HasFinalRelativeTruncation 0 (spacesEdge (atVertex (k := k) (boundaryLastVertex.{u} k))) :=
  sphereEvaluation_hasFinalRelativeTruncation cylinder (k + 1) cylinder (𝟙 _)
    (simplicialGeometricWeakEquivalences.of_isIso _) (Category.id_comp _) (cylinder_final _)
    k (Nat.lt_succ_self _) _ rfl

private def coordinate : sphere.{u} 0 ⊗ coherentIso ⟶ coherentIso := by
  classical
  exact (coherentIso.homEquivVertices _).symm fun v ↦
    if v.1 = boundaryLastVertex 0 then (coherentIso.homEquivVertices _ swap) v.2
    else v.2.obj 0

/-- A sphere over every base point, varying in both coordinates. -/
def movingPair : coherentIso.{u} ⟶ leftFibrationCotensor cylinder (sphere 0) :=
  pullback.lift (curry (lift (snd _ _) coordinate)) (𝟙 _) (by
    rw [← curry_natural_right, cylinder, CartesianMonoidalCategory.lift_fst, Category.id_comp])

private theorem movingPair_at (v : (sphere.{u} 0) _⦋0⦌) :
    movingPair ≫ atVertex v = lift (𝟙 _) (lift (SSet.const v) (𝟙 _) ≫ coordinate) := by
  rw [atVertex, ← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const,
    Category.comp_id]
  have h : lift (SSet.const v) movingPair =
      lift (SSet.const v) (𝟙 _) ≫ (sphere 0 ◁ movingPair) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h, Category.assoc, ← uncurry_natural_left, movingPair, pullback.lift_fst,
    uncurry_curry, CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_snd]

theorem movingPair_last : movingPair.{u} ≫ atVertex (k := 0) (boundaryLastVertex 0) =
    lift (𝟙 _) swap := by
  rw [movingPair_at]
  congr 1

theorem movingPair_first : movingPair.{u} ≫ atVertex (k := 0)
    (SSet.yonedaEquiv (boundary.ι (1 : Fin 2))) = lift (𝟙 _) (𝟙 _) := by
  rw [movingPair_at]
  congr 1

/-- The two evaluations separate every vertex, even though the evaluation
map has final relative zero-truncation. -/
theorem movingPair_distinct (v : coherentIso.{u} _⦋0⦌) :
    (movingPair ≫ atVertex (k := 0) (SSet.yonedaEquiv (boundary.ι (1 : Fin 2)))).app _ v ≠
      (movingPair ≫ atVertex (k := 0) (boundaryLastVertex 0)).app _ v := by
  rw [movingPair_first, movingPair_last]
  intro h
  exact graphSection_ne 0 v (congrArg ((relativeCoskUnit cylinder 0).app _) h)

end HigherToposTheory.SpacesSliceMapping.VertexExample
