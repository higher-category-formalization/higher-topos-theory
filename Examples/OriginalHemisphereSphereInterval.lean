module

import all Examples.OriginalHemisphereCartesianComparison
import all HigherToposTheory.Chapter6.OriginalHemisphereSphereInterval

/-!
# The transport class in the degree-one model

In the cyclic group model of `Examples.OriginalHemisphereCartesianComparison`,
every fat source point has the fixed sphere transport from some evaluation of
the native product. For the admissible record of the counterexample, the
transport class differs from the selected product class.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory KanSliceBaseChange SplitUniverseQuillen
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OriginalHemisphereCartesianComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

private instance : Fibration (𝟙 BG) :=
  (fibration_iff _).2 ((fibrations SSet.{0}).id_mem BG)

variable {x y z : spaces.{0} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h)
  {τ : SphereTruncation (overcategoryVertex g) 1}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) 0}
  {F : pointSlice spaces.{0} y ⟶ pointSlice spaces.{0} x}
  (CX : nerve BG ⟶ pointSlice spaces.{0} x) (CY : nerve BG ⟶ pointSlice spaces.{0} y)
  (J' : nerve BG ⟶ boundarySlice (triangleEdgeInSlice σ))
  (hJ' : J' ≫ triangleBoundaryProjection σ = CX)
  (mate : AreHomotopic (nervePullback (𝟙 BG) ≫ CX) (CY ≫ F))
  (sphere : HomotopyCategory.mk (strictChartVertex CY L) ≅
    HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation)))

set_option maxHeartbeats 1800000 in
/-- In the degree-one model the source point has a fixed sphere transport
from an evaluation of the native product, while the counterexample record
selects a different class. The transport class is then the only class
compatible with the interval. -/
theorem degreeOne_fixedSphereTransport_class
    (equator : HomotopyCategory.mk (strictChartVertex CX (strictEvaluatedEquator (𝟙 BG) 0)) ≅
      HomotopyCategory.mk ((triangleBoundaryProjection σ).app _ (overcategoryVertex υ.evaluation)))
    (hCX : categoricalEquivalences CX)
    (B : OriginalTriangleBoundary σ τ P υ F)
    (M : OriginalStrictHemisphereDiagram σ (𝟙 BG) q 0 J')
    (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶
      fatHemisphereSourceInSlice (triangleEdgeInSlice σ) 0) :
    ∃ (B' : OriginalTriangleBoundary σ τ P υ F)
      (m : pointRepresentable (strictChartVertex J' P₀) ⟶ pointRepresentable (overcategoryVertex P.evaluation)),
      HasFixedSphereTransport σ (𝟙 BG) q 0 J' M.product m s ∧
      projectedRepresentedClass (triangleBoundaryProjection σ) m ≠
        (strictProductProjectionIso σ (𝟙 BG) q B' CX CY J' hJ' mate sphere).hom := by
  have := strictSourceProductEdge_isIso (𝟙 BG) q 0
  have hProduct : categoricalEquivalences M.product.left := by
    apply representedEdge_categorical_of_isIso
    rw [M.product_edge, ← mapHomotopyCategory_map_homMk]
    infer_instance
  obtain ⟨B', productEval, -, -, -, hClass, -, hfail⟩ :=
    degreeOneCartesianComparison_counterexample σ CX CY J' hJ' mate sphere equator hCX B M s
  obtain ⟨m, hm⟩ := exists_hasFixedSphereTransport σ (𝟙 BG) q 0 J' (P := P) M.product hProduct s
  exact ⟨B', m, hm, fun h ↦ hfail m (h.trans hClass.symm) hm⟩

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
