module

import HigherToposTheory.Chapter1.RealizedIntervalGrid
import HigherToposTheory.Chapter1.SingularCoveringLifts
import HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
import HigherToposTheory.Chapter5.SimplicialCoveringHomology
import all HigherToposTheory.Chapter5.SimplyConnectedWallConverse
import all HigherToposTheory.Chapter5.WallDiskClasses
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.KanReplacement

open CategoryTheory HomologicalComplex SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial Topology unitInterval

universe u

namespace HigherToposTheory.WallBoundary

noncomputable section

open RealizedMappingCylinder

/-- Homological Whitehead applies to the actual initial vertex of the interval. -/
example :
    simplicialGeometricWeakEquivalences (stdSimplex.δ.{u} (1 : Fin 2)) := by
  let f := stdSimplex.δ.{u} (1 : Fin 2)
  have ha : anodyneExtensions f := by
    change anodyneExtensions (stdSimplex.δ.{u} (1 : Fin 2))
    rw [← initialVertexHornIso_hom_ι]
    exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _) (anodyneExtensions.horn_ι 0)
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  have : QuasiIso (SSet.chainComplexMap f R) := quasiIso_chainComplexMap_of_anodyneExtensions R ha
  have hf (n : ℕ) : IsIso (SSet.homologyMap f R n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance
  let := standardSimplex_simplyConnected 0
  let := standardSimplex_simplyConnected 1
  exact simplyConnectedHomologicalWhitehead f
    (SimplexCategory.toTopHomeo ⦋0⦌).toHomotopyEquiv.simplyConnectedSpace
    (SimplexCategory.toTopHomeo ⦋1⦌).toHomotopyEquiv.simplyConnectedSpace hf

private abbrev interval : SSet.{1} := RealizedGrid.intervalGrid 0

private abbrev intervalId : interval ⟶ interval := 𝟙 _

private def intervalPoint (t : I) : SSet.toTop.obj interval :=
  (RealizedGrid.intervalHomeomorph.{1} 0).symm t

private def rangePoint (t : I) : sourceSubspace intervalId :=
  (realizationSourceIsoRange (mappingCylinderPair intervalId)).hom (intervalPoint t)

private def movingRangeCube : RelGenLoop (Fin 0) (basedCylinderRange intervalId (rangePoint 1)) := by
  refine RelGenLoop.mk
    ⟨fun z ↦ source intervalId (intervalPoint z.1),
      (source intervalId).hom.continuous.comp
        ((RealizedGrid.intervalHomeomorph.{1} 0).symm.continuous.comp continuous_fst)⟩
    (fun _ ↦ ⟨rangePoint 0, realizationSourceIsoRange_hom_val (mappingCylinderPair intervalId) _⟩) ?_
  intro s t hs
  rcases hs with rfl | ⟨i, _⟩
  · exact (realizationSourceIsoRange_hom_val (mappingCylinderPair intervalId) _).symm
  · exact Fin.elim0 i

/-- The range-to-source transfer retains the moving endpoints on the actual interval cylinder. -/
example :
    let p := cubeFromSourceRange intervalId (rangePoint 1) movingRangeCube
    p (0, fun i ↦ Fin.elim0 i) ≠ p (1, fun i ↦ Fin.elim0 i) := by
  intro p he
  change source intervalId (intervalPoint 0) = source intervalId (intervalPoint 1) at he
  have h := (isClosedEmbedding_realization (cylLeft intervalId)).injective he
  exact zero_ne_one ((RealizedGrid.intervalHomeomorph.{1} 0).symm.injective h)

/-- Generation in degree two supplies the bounds for the actual interval's point stage. -/
example : HasFiniteWallStage (Δ[1] : SSet.{1}) 1 := by
  let := standardSimplex_simplyConnected 1
  exact initialFiniteWallStage Δ[1]
    (SimplexCategory.toTopHomeo ⦋1⦌).toHomotopyEquiv.simplyConnectedSpace

private abbrev kanInterval : KanCat.{1} :=
  ⟨kanReplacement.obj Δ[1], kanComplex_kanReplacement _⟩

/-- Apply the converse to the Kan replacement of the actual interval. -/
example : ∃ K : SSet.{1}, K.Finite ∧
    ∃ f : K ⟶ kanInterval.obj, simplicialGeometricWeakEquivalences f := by
  let f : (Δ[1] : SSet.{1}) ⟶ kanInterval.obj := kanReplacementUnit.app _
  have hf : simplicialGeometricWeakEquivalences f :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_kanReplacementUnit _)
  have hCompact := isCompactObject_spaces_of_finite kanInterval f hf
  let := standardSimplex_simplyConnected 1
  have hInterval : SimplyConnectedSpace (toTop.obj (Δ[1] : SSet.{1})) :=
    (SimplexCategory.toTopHomeo ⦋1⦌).toHomotopyEquiv.simplyConnectedSpace
  let e := realizedWhitehead (toTop.map f) hf
  exact simplyConnectedWallConverse kanInterval hCompact (e.simplyConnectedSpace_iff.mp hInterval)

end

end HigherToposTheory.WallBoundary
