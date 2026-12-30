module

public import HigherToposTheory.Chapter6.RealizationPrismWeighted
public import Examples.RealizationArrowVertex
import all Examples.RealizationArrowVertex

/-!
# Strictifying the actual swap prism

The augmentation moves both vertices of the walking isomorphism. The
strict arrow here is constructed from the prism, not chosen to be the
constant simplicial transformation with value the swap.
-/

public section

open CategoryTheory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.RealizationConnectivity
open HigherToposTheory.RealizationConnectivity.PrismSupply
open scoped Simplicial

universe u

namespace HigherToposTheory.SpacesSliceMapping.VertexExample

attribute [local instance] coherentIso_kanComplex

theorem swap_strictArrow (v : coherentIso.{u} _⦋0⦌) :
    swap.app _ v ≠ v ∧
    AreHomotopic (SSet.yonedaEquiv.symm (spacesEdge swap.{u}).edge)
      (SSet.yonedaEquiv.symm (realizationEdge (strictArrow
        (simplicialRightConeDiagram.app (simplexCategoryNerve.{u+1}).op ≫ swapConeArrow))).edge) := by
  have h := areHomotopic_apex_realizationEdge swapConeArrow.{u}
    (swapConeArrow_colimit 0) (swapConeArrow_colimit 1)
  rw [swapConeArrow_apex] at h
  exact ⟨swap_moves v, h⟩

end HigherToposTheory.SpacesSliceMapping.VertexExample
