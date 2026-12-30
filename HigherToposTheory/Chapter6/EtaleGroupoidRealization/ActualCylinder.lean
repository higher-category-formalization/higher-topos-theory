module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.AcrossCylinder
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.RowReaders
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LowerCylinder
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftLegs
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.PrismApply
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.PrismReturn
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictTransfer
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexTriangles
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSpan
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftReturn
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftMateClient
import all HigherToposTheory.Chapter6.EtaleCoequalizerGroupoidReduction
public import HigherToposTheory.Chapter6.EtaleSmallColimitsAssembly
import all HigherToposTheory.Chapter6.EtaleSmallColimitsAssembly

/-!
HTT 6.3.5.13 (b″), pp. 625–626. The terminal shift and the orientation
of its base-change square follow Keima Akasaka (Hub #4060, comment 8021263839).
Read both faces of the lifted square with a single classifier, so their
diagonal and the commutativity witness of the original square agree.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection
open PointwiseKanExtension BicartesianDualClassification ProperGeometricMorphisms

/-- Read row 1 at its two endpoints and row 0 over the very transport defined by H. -/
private theorem actualCylinderFaces
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q) :
    CylinderFaces.{u, u + 2} X q hq := by
  intro hclass e _ H h h₀ hv
  obtain ⟨f, m, hf, he, hm, _, hi, _⟩ := cellCorners X q hq.1 hclass e H h
  let χ := inverseImages X
  let P := transport q e H h
  let g := pullback.snd q (row e 1)
  have hP := transport_proj q e H h
  have nodes := shiftCornerNodes X e
  have points := shiftEdgePoints X e
  have E := shiftRowReaderEquivalences X q e m P hP (f := f) hf hm hq.1 he
  exact shiftCornerFaces_of_readers X q e m hi hq H h h₀ hv
    (rowEndpointReader_readsLabel q e χ m 1 g rfl 1 nodes.1 rfl
      (lowerReaderBase X q e 1 g rfl 1) points.2.2.1)
    (rowEndpointReader_readsLabel q e χ m 1 g rfl 0 nodes.2.1 rfl
      (lowerReaderBase X q e 1 g rfl 0) points.2.2.2.1)
    (rowEndpointReader_readsLabel q e χ m 0 (P ≫ g) hP 1 nodes.2.2.1 rfl
      (lowerReaderBase X q e 0 (P ≫ g) hP 1) points.2.2.2.2.1)
    (rowEndpointReader_readsLabel q e χ m 0 (P ≫ g) hP 0 nodes.2.2.2.1 rfl
      (lowerReaderBase X q e 0 (P ≫ g) hP 0) points.2.2.2.2.2)
    E.1 E.2.1 E.2.2.1 E.2.2.2

private theorem reindexActualPrism {s : Sq ⟶ Tops.{u}} (E : EtaleSquareSpanTransport s) :
    ReindexPrism E :=
  fun P Q D A T R hp hq hd ha ht hr law ↦
    spanPrismEquation_of_presentation E P Q D A T R hp hq hd ha ht hr law

/-- The prism is the one attached to the given pullback square, independently
of which lift of its cylinder is tested. -/
private theorem actualShiftCornerFaces
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q) :
    ShiftCornerFaces.{u, u + 2} X q hq :=
  shiftFacesOfCylinders (fun E ↦ reindexActualPrism E) (actualCylinderFaces X q hq)

private theorem actualEtaleShiftComparison
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q) :
    EtaleShiftComparison X q hq :=
  comparisonOfShiftCornerFaces (actualShiftCornerFaces X q hq)

/-- The groupoid input for the given augmented realization in the small-colimit assembly. -/
public theorem actualGroupoidLeg :
    EtaleSmallColimitsAssembly.EtaleGroupoidRealizationEtale.{u} :=
  groupoidLegOfShiftCornerFaces fun X _ {_} q hq ↦ actualShiftCornerFaces X q hq

open AugmentedParallelPair

/-- Only the separate groupoid resolution remains in the parallel-pair reduction. -/
private theorem coequalizerOfActualShift
    (hRes : ∀ (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
      (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})),
      IsGeometricRealization (X ≫ rTopEt.{u}.ι) V → Nonempty (EtaleGroupoidResolution X V))
    {U : AugmentedParallelPair.index.{u + 2} ⟶ (rTop.{u} : SSet.{u + 2})}
    (hU : AugmentedParallelPair.IsCoequalizerDiagram U)
    (hEt : Subcomplex.range (nerveMap positiveInclusion.{u + 2} ≫ U) ≤ rTopEt.{u}) :
    SSet.yonedaEquiv (augmentationIndex.{u + 2} ≫ U) ∈ rTopEt.{u}.obj (op ⦋1⦌) :=
  coequalizerOfShiftMate (fun X _ {_} q hq ↦ actualEtaleShiftComparison X q hq) hRes hU hEt

end HigherToposTheory.ShiftSection
