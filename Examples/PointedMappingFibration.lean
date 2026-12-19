module

import HigherToposTheory.Chapter4.PointedColimitGeometricConverse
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

private abbrev K := (SSet.uliftFunctor.{1, 0}).obj (nerve ℕ)

private instance : FunctorToTypes.Small.{0} K := fun d ↦ by
  change Small.{0} (ULift.{1} ((nerve ℕ).obj d))
  infer_instance

private abbrev i := simplicialRightConeDiagram.app K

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
private theorem coneNerve_isColimit : IsColimitDiagram coneNerve := by
  apply isColimitDiagram_strictKanCoconeNerve_of_geometric cocone stages_kan colimitKan
  have h : colimit.desc stages cocone = 𝟙 _ :=
    colimit.hom_ext (fun j ↦ (colimit.ι_desc _ _).trans (Category.comp_id _).symm)
  rw [h]
  exact simplicialGeometricWeakEquivalences.of_isIso _

example : covariantHEquivalences (simplicialRightCone K)
    ((Over.mapPullbackAdj i).counit.app (Over.mk (pullback.snd pointedSpacesProjection coneNerve))) :=
  ((pointedColimitConditions_tfae coneNerve).out 1 2).1 coneNerve_isColimit

private abbrev emptyConeNerve := strictKanCoconeNerve emptyToPoint
  (fun _ ↦ kanComplex_const Empty) (kanComplex_const PUnit)

-- Empty stages with a one-point apex give a cone which is not colimiting.
private theorem emptyConeNerve_not_colimiting : ¬ IsColimitDiagram emptyConeNerve := by
  intro h
  have hW := (isColimitDiagram_strictKanCoconeNerve_iff_geometric emptyToPoint
    (fun _ ↦ kanComplex_const Empty) (kanComplex_const PUnit)).1 h
  have hp : HigherToposTheory.IsWeaklyContractible Point :=
    (HigherToposTheory.isWeaklyContractible_iff_of_iso
      (stdSimplex.isTerminalObj₀.uniqueUpToIso pointIsTerminal)).1
        (isWeaklyContractible_stdSimplex ⦋0⦌)
  obtain ⟨x⟩ := ((isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hW).2 hp).nonempty
  let c : Cocone emptyStages := ⟨(SimplicialObject.const Type).obj Empty, 𝟙 emptyStages⟩
  exact (show Empty from (colimit.desc emptyStages c).app (Opposite.op ⦋0⦌) x).elim

example : ¬ covariantHEquivalences (simplicialRightCone K)
    ((Over.mapPullbackAdj i).counit.app (Over.mk (pullback.snd pointedSpacesProjection emptyConeNerve))) :=
  fun h ↦ emptyConeNerve_not_colimiting (((pointedColimitConditions_tfae emptyConeNerve).out 2 1).1 h)

example (y : spaces.{0} _⦋0⦌) :
    actualPointOvercategoryIdentity y ≫ (pointedMappingYoneda y).left = (pointedMappingIdentity y).left :=
  pointedMappingYoneda_identity y

end

end PointedMappingFibrationExamples
