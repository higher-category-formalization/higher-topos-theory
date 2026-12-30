module

import all Examples.OriginalHemisphereSphereInterval
import all HigherToposTheory.Chapter6.OriginalHemisphereRetainedTransport

/-!
# The selected mate component in the degree-one model

In the cyclic group model of `Examples.OriginalHemisphereCartesianComparison`,
the admissible record of the counterexample has a source point with the fixed
sphere transport, but no product class read from the component of the given
mate homotopy carries that transport. So the component used by the old
selection is not the transport mate component.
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

/-- In the degree-one model, for the admissible record of the counterexample,
a product class with the fixed sphere transport of `s` is never read from the
component of the given mate homotopy at the strict upper cotensor apex. -/
theorem degreeOne_selectedMateComponent_ne_transport
    (equator : HomotopyCategory.mk (strictChartVertex CX (strictEvaluatedEquator (𝟙 BG) 0)) ≅
      HomotopyCategory.mk ((triangleBoundaryProjection σ).app _ (overcategoryVertex υ.evaluation)))
    (hCX : categoricalEquivalences CX)
    (B : OriginalTriangleBoundary σ τ P υ F)
    (M : OriginalStrictHemisphereDiagram σ (𝟙 BG) q 0 J')
    (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶
      fatHemisphereSourceInSlice (triangleEdgeInSlice σ) 0) :
    ∃ (B' : OriginalTriangleBoundary σ τ P υ F)
      (m : pointRepresentable (strictChartVertex J' P₀) ⟶
        pointRepresentable (overcategoryVertex P.evaluation)),
      HasFixedSphereTransport σ (𝟙 BG) q 0 J' M.product m s ∧
      ∀ η : HomotopyCategory.mk ((nervePullback (𝟙 BG) ≫ CX).app _ (sliceVertex L)) ≅
          HomotopyCategory.mk ((CY ≫ F).app _ (sliceVertex L)),
        projectedRepresentedClass (triangleBoundaryProjection σ) m =
          (strictProductProjectionIsoOf σ (𝟙 BG) q B' CX CY J' hJ' η sphere).hom →
        η ≠ Arrow.leftFunc.mapIso (arrow_iso_of_areHomotopic mate (Edge.id (sliceVertex L))).some := by
  obtain ⟨B', m, hm, hne⟩ :=
    degreeOne_fixedSphereTransport_class σ CX CY J' hJ' mate sphere equator hCX B M s
  refine ⟨B', m, hm, fun η hη heq ↦ hne ?_⟩
  rw [hη, heq]
  rfl

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
