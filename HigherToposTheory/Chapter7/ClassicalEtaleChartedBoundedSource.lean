module

public import HigherToposTheory.Chapter1.DiagramModelMorphismClasses
public import HigherToposTheory.Chapter5.AdjunctionUnitComparison
public import HigherToposTheory.Chapter7.HypercoverMappingFunctor
public import Mathlib.CategoryTheory.MorphismProperty.Factorization
import all HigherToposTheory.Chapter7.ClassicalEtaleBoundedEndpointSlices
import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedSourceFamily
import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedHomIso
import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedHomSlice
import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedSliceIso
import all HigherToposTheory.Chapter7.BoundedHypercoverSourceTransport
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedEndpointComparison
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedPointedSourceChart

/-! The source comparison obtained by restriction of the whole coefficient chart. -/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisEquivalenceRecognition SliceClassification

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)

private def evaluatedToIntrinsicSlice (Y : KanCat.{u}) :=
  homotopyPrecomp (boundedSourceTestSlice J X Y) (boundedSourceTransportViaPrintedPairing J X)

private theorem evaluatedToIntrinsicSlice_isIso (Y : KanCat.{u}) :
    IsIso (natTransHom (evaluatedToIntrinsicSlice J (X := X) Y)) := by
  apply (natTransHom_isIso_iff _).2
  intro i
  rw [evaluatedToIntrinsicSlice, homEdge_homotopyPrecomp]
  exact boundedSourceTransportViaPrintedPairing_isIso_actual J X _

private def intrinsicToChartSlice (Y : KanCat.{u}) :=
  homotopyPrecomp (boundedSourceTestSlice J X Y) (chartSourceChange J hX)

private theorem intrinsicToChartSlice_isIso (Y : KanCat.{u}) :
    IsIso (natTransHom (intrinsicToChartSlice J hX Y)) := by
  apply (natTransHom_isIso_iff _).2
  intro i
  rw [intrinsicToChartSlice, homEdge_homotopyPrecomp]
  exact chartSourceChange_isIso J hX _

private theorem pairedStrictSource_slice (Y : KanCat.{u}) :
    strictSlice J (X := X) Y ≫ pairedStrictSource J hX =
      strictFixedLabels J (X := X) Y ≫ oppositeStrictPairing C := by
  unfold pairedStrictSource
  rw [← Category.assoc]
  exact congrArg (· ≫ oppositeStrictPairing C) (strictFamilyLabels_slice J hX Y)

private theorem chartSource_slice_lift (Y : KanCat.{u}) :
    UL.map (boundedSourceTestSlice J X Y ≫ chartSource J hX) ≫ spacesValueUniverseLift.{u} =
      strictSlice J (X := X) Y ≫ UL.map (chartSource J hX) ≫ spacesValueUniverseLift.{u} := by
  rw [Functor.map_comp, Category.assoc]

private theorem evaluated_slice_lift (Y : KanCat.{u}) :
    UL.map (boundedSourceTestSlice J X Y ≫ uncurry (boundedMappingDiagram J X)) ≫
        spacesValueUniverseLift.{u} =
      colimitConeDiagram (liftedOriginalEvaluationCone J X Y) := by
  rw [Functor.map_comp, Category.assoc]
  exact liftedEvaluatedBase_slice J X Y

/-- The base of the original evaluated cone in the lifted universe. -/
public def liftedOriginalEvaluationBase (Y : KanCat.{u}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (BoundedMappingIndex J X) ⟶ spaces.{u + 1} :=
  colimitConeDiagram (liftedOriginalEvaluationCone J X Y)

/-- The base of the original bounded source cone. -/
public def originalBoundedSourceBase (Y : KanCat.{u}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (BoundedMappingIndex J X) ⟶ spaces.{u + 1} :=
  colimitConeDiagram (boundedSourceCone J X Y)

variable
  (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
  (dI : letI := I; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))

/-- Use the actual evaluated cone and the actual original source cone as endpoints
of the comparison obtained by restricting the whole chart. -/
public def chartedBoundedSourceBaseIso (Y : KanCat.{u}) :
    functorHomotopyObj (liftedOriginalEvaluationBase J (X := X) Y) ≅
      functorHomotopyObj (originalBoundedSourceBase J (X := X) Y) :=
  let E := evaluatedToIntrinsicSlice J (X := X) Y
  let N := intrinsicToChartSlice J hX Y
  let P := pairedCompletedSlice J hX Y
  letI := evaluatedToIntrinsicSlice_isIso J (X := X) Y
  letI := intrinsicToChartSlice_isIso J hX Y
  letI := liftMappingHomotopy_isIso E
  letI := liftMappingHomotopy_isIso N
  letI := pairedCompletedSlice_isIso J hX I hIcof hIw dI Y
  eqToIso (congrArg functorHomotopyObj (evaluated_slice_lift J (X := X) Y).symm) ≪≫
    asIso (natTransHom (liftMappingHomotopy E)) ≪≫
    asIso (natTransHom (liftMappingHomotopy N)) ≪≫
    eqToIso (congrArg functorHomotopyObj (chartSource_slice_lift J hX Y)) ≪≫
    (asIso (natTransHom P)).symm ≪≫
    eqToIso (congrArg functorHomotopyObj (pairedStrictSource_slice J hX Y)) ≪≫
    fixedCompletedHomEndpointIso C J X (HoyoisLocalizedComparison.constantCoefficient Y.obj) ≪≫
    eqToIso (congrArg functorHomotopyObj (boundedSourceBase_slice J X Y))

end

end HigherToposTheory.HoyoisTestSpaceNaturality
