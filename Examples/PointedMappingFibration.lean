module

import HigherToposTheory.Chapter4.ColimitSpaceTotalHomotopyType
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter4.PointedSectionSpaces
import HigherToposTheory.Chapter3.LeftFibrationCotensor
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import all Examples.StrictFilteredRightCones
import LeanFormalizations.Quasicategories.FilteredColimitKanHomotopyEquivalences

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst)
open HigherToposTheory
open LeanFormalizations.Quasicategories
open StrictFilteredRightConeExamples
open scoped Simplicial SSet.modelCategoryQuillen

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

private abbrev pointedConeProjection := pullback.snd pointedSpacesProjection coneNerve

-- Product with the coherent interval gives a comparison by a trivial Kan
-- fibration. The covariant criterion applies to this enlarged total space.
private abbrev enlargedConeProjection :
    pullback pointedSpacesProjection coneNerve ⊗ SSet.coherentIso ⟶ simplicialRightCone K :=
  fst _ _ ≫ pointedConeProjection

example : covariantHEquivalences (simplicialRightCone K)
    ((Over.mapPullbackAdj i).counit.app (Over.mk enlargedConeProjection)) := by
  have hcanonical : leftFibrations pointedConeProjection :=
    leftFibrations_strictKanCoconePointedProjection cocone stages_kan colimitKan
  let f : Over.mk enlargedConeProjection ⟶ Over.mk pointedConeProjection :=
    Over.homMk (fst _ _) rfl
  have hf : (monomorphisms SSet.{1}).rlp f.left := coherentIso.rlp_cylinder_fst _
  have hKan : (HomotopicalAlgebra.fibrations SSet.{1}) f.left := by
    rw [SSet.modelCategoryQuillen.fibrations_eq]
    exact antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ hf
  rw [kanFibrations_eq_left_inf_right] at hKan
  have hfst : leftFibrations f.left := hKan.1
  have hp : leftFibrations enlargedConeProjection := leftFibrations.comp_mem _ _ hfst hcanonical
  have hclass : LeftFibrationCovariantZigzag (Over.mk enlargedConeProjection)
      (Over.mk pointedConeProjection) :=
    LeftFibrationCovariantZigzag.of_vertexFibres f hp hcanonical
      ((covariantHEquivalences_iff_geometric_vertexFibres f hp hcanonical).1
        (covariantHEquivalences_of_rlp_monomorphisms f hf))
  exact ((classifiedLeftFibrationColimitConditions_tfae coneNerve enlargedConeProjection hp
    hclass).out 1 2).1 coneNerve_isColimit

-- Over the original index, enlarge the classifier by the coherent interval.
-- Its total space still has the homotopy type of the colimit apex.
example : toKanHomotopyCategory.obj (liftedColimitApex coneNerve) ≅
    toKanHomotopyCategory.obj
      (pullback pointedSpacesProjection (i ≫ coneNerve) ⊗ SSet.coherentIso) := by
  let p := pointedColimitDiagramProjection coneNerve
  let f : Over.mk (fst _ SSet.coherentIso ≫ p) ⟶ Over.mk p := Over.homMk (fst _ _) rfl
  exact classifiedColimitApexTotalIso coneNerve coneNerve_isColimit f
    (covariantHEquivalences_of_rlp_monomorphisms f (coherentIso.rlp_cylinder_fst _))

-- The construction extends the actual nonconstant diagram that collapses
-- two points in its first transition.
example : ∃ q : simplicialRightCone K ⟶ spaces.{0},
    i ≫ q = strictKanDiagramNerve stages stages_kan ∧ IsColimitDiagram q :=
  exists_colimitDiagram_spaces (strictKanDiagramNerve stages stages_kan)

-- Paths in the small Kan model give sections into the cotensor of the
-- actual pointed-spaces projection over the nonconstant diagram.
example :
    sectionSpace (leftFibrationCotensorProjection pointedSpacesProjection (Δ[1] : SSet.{1}))
      (strictKanDiagramNerve stages stages_kan) ≅
      (CategoryTheory.ihom (Δ[1] : SSet.{1})).obj
        ((SSet.uliftFunctor.{1, 0}).obj (pointedSectionKan (strictKanDiagramNerve stages stages_kan)).obj) :=
  leftFibrationCotensorSectionsIso pointedSpacesProjection (strictKanDiagramNerve stages stages_kan) _ ≪≫
    (CategoryTheory.ihom (Δ[1] : SSet.{1})).mapIso (pointedSectionKanIso _).symm

-- Evaluation at the initial point of the interval agrees with
-- precomposition in the internal hom for this diagram.
example :
    let p := pointedSpacesProjection.{0}
    let b := strictKanDiagramNerve stages stages_kan
    let a := (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1])
    sectionSpacePostcompose _ _ (leftFibrationCotensorMap p a)
        (leftFibrationCotensorMap_projection p a) b ≫ (leftFibrationCotensorSectionsIso p b Δ[0]).hom =
      (leftFibrationCotensorSectionsIso p b Δ[1]).hom ≫
        (MonoidalClosed.pre a).app (sectionSpace p b) :=
  leftFibrationCotensorSectionsIso_cotensorMap _ _ _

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
