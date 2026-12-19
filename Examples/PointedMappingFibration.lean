module

import HigherToposTheory.Chapter4.PointedColimitSectionCriterion
import all Examples.StrictFilteredRightCones
import LeanFormalizations.Quasicategories.FilteredColimitKanHomotopyEquivalences

open CategoryTheory Limits MorphismProperty SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories
open StrictFilteredRightConeExamples
open scoped Simplicial

namespace PointedMappingFibrationExamples

noncomputable section

private abbrev TwoLarge := (SimplicialObject.const (Type 1)).obj (ULift.{1} Bool)

private abbrev cocone := colimit.cocone stages

private theorem colimitKan : cocone.pt.KanComplex :=
  kanComplex_colimit_of_filtered stages stages_kan

private abbrev coneNerve := strictKanCoconeNerve cocone stages_kan colimitKan

private abbrev i := simplicialRightConeDiagram.app ((SSet.uliftFunctor.{1, 0}).obj (nerve ℕ))

-- The nonconstant diagram collapses the two vertices of its first stage.
-- Maps from its pointed-space pullback into a two-point space form the
-- section space over the actual extended strict cocone.
example :
    sectionSpace (mappingRightFibration pointedSpacesProjection TwoLarge).hom coneNerve ≅
      (CategoryTheory.ihom (pullback coneNerve pointedSpacesProjection)).obj TwoLarge :=
  mappingRightSectionIso pointedSpacesProjection TwoLarge coneNerve

example :
    (monomorphisms SSet.{1}).rlp
      (sectionSpaceRestriction i (mappingRightFibration pointedSpacesProjection TwoLarge).hom coneNerve) := by
  apply rlp_monomorphisms_mappingRightSectionRestriction_strictKanCocone cocone stages_kan colimitKan
  have h : colimit.desc stages cocone = 𝟙 _ :=
    colimit.hom_ext (fun j ↦ (colimit.ι_desc _ _).trans (Category.comp_id _).symm)
  rw [h]
  exact simplicialGeometricWeakEquivalences.of_isIso _

-- The colimit of the same nonconstant diagram gives a colimiting cone in spaces.
example : IsColimitDiagram coneNerve := by
  apply isColimitDiagram_strictKanCoconeNerve_of_geometric cocone stages_kan colimitKan
  have h : colimit.desc stages cocone = 𝟙 _ :=
    colimit.hom_ext (fun j ↦ (colimit.ι_desc _ _).trans (Category.comp_id _).symm)
  rw [h]
  exact simplicialGeometricWeakEquivalences.of_isIso _

example (y : spaces.{0} _⦋0⦌) :
    actualPointOvercategoryIdentity y ≫ (pointedMappingYoneda y).left = (pointedMappingIdentity y).left :=
  pointedMappingYoneda_identity y

end

end PointedMappingFibrationExamples
