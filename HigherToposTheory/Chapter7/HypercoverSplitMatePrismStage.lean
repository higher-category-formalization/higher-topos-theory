module

import all HigherToposTheory.Chapter7.HypercoverSplitMatePrism
import all HigherToposTheory.Chapter7.HypercoverSplitMateRawStage
import all HigherToposTheory.Chapter7.HypercoverSplitReplacementChart
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverZeroTensor
import all HigherToposTheory.Chapter7.HypercoverPointedSource.RawSourceRefinementTransport
import LeanFormalizations.Quasicategories.KanQuillenCriterion

/-! The actual raw stage of the Book split mate, with its original
replacement and the homotopy from the same localization tetrahedron. -/

open CategoryTheory Opposite SSet HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison HypercoverIndex HoyoisDegreeZero LocalModelStructure

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

/-- The source coordinate, replacement chart and maps on the original stage cospan.
The compatibility of the augmentation is strict and the comparison is a Kan homotopy. -/
structure RawVerdierStage (a : Index (ObjectClass.split J X)) {F G : Cᵒᵖ ⥤ SSet.{u}} (η : F ⟶ G)
    {U V : spaces.{u + 1} _⦋0⦌} (m : Edge U V) where
  localStage : KanCat.{u + 1}
  sourceLeg : (SSet.uliftFunctor.{u + 1, u}).obj
      (simplicialPresheafMappingSpace a.obj.left F) ⟶
    (spaces.vertexEquiv U).obj
  localChart : (SSet.uliftFunctor.{u + 1, u}).obj
      (simplicialPresheafMappingSpace a.obj.left G) ⟶
    localStage.obj
  globalChart : (SSet.uliftFunctor.{u + 1, u}).obj
      (simplicialPresheafMappingSpace (HypercoverFiniteRefinement.representableSSet X)
        G) ⟶
    (spaces.vertexEquiv V).obj
  augmentation : (spaces.vertexEquiv V).obj ⟶ localStage.obj
  augmentation_weakEquivalence : simplicialGeometricWeakEquivalences augmentation
  augmentation_eq : globalChart ≫ augmentation =
    (SSet.uliftFunctor.{u + 1, u}).map
      (simplicialPresheafMappingPrecomp G a.obj.hom) ≫ localChart
  comparison : Nonempty (SSet.Homotopy (sourceLeg ≫ (spacesHom m).hom ≫ augmentation)
    ((SSet.uliftFunctor.{u + 1, u}).map
      (simplicialPresheafMappingPostcomp a.obj.left η) ≫ localChart))


variable (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

private abbrev splitMate := fullColimitComparison (J := J) (X := X) M dM hMcof hMw K

private def splitMatePrism : SplitMatePrismData M dM K (splitMate (J := J) (X := X) M hMcof hMw dM K) :=
  (exists_splitMatePrismData (J := J) (X := X) M dM K hMcof hMw).some

/-- All original strict stages read the same actual split mate and
replacement chart. -/
def splitMateVerdierStage (a : Index (ObjectClass.split J X)) :
    RawVerdierStage a (coefficientUnit M dM K.obj) (splitMate (J := J) (X := X) M hMcof hMw dM K) := by
  let P := splitMatePrism (J := J) (X := X) M hMcof hMw dM K
  let T := spaces.vertexEquiv (originalPrismLocalVertex M dM K a)
  refine ⟨T, originalRawSourceLeg K a,
    rawLocalStage M dM K a, rawReplacementToLarge (X := X) M dM K,
    (spacesHom (originalStageAugmentation M dM K a)).hom,
    splitReplacementAugmentation_weakEquivalence M hMcof hMw dM K a,
    splitReplacementAugmentation_readback M dM K a, ?_⟩
  obtain ⟨H, _⟩ := exists_splitMateRawStageHomotopy M hMcof hMw dM K a
    (P.stage a).mateAugmentation (P.stage a).unitDiagonal
  exact ⟨H⟩

theorem splitMateVerdierStage_global_eq (a b : Index (ObjectClass.split J X)) :
    (splitMateVerdierStage M hMcof hMw dM K a).globalChart =
      (splitMateVerdierStage M hMcof hMw dM K b).globalChart :=
  rfl

theorem splitMateVerdierStage_globalEquivalence (a : Index (ObjectClass.split J X)) :
    HasSimplicialHomotopyInverse (splitMateVerdierStage M hMcof hMw dM K a).globalChart := by
  obtain ⟨hG, _, _⟩ := augmentation_isWeakEquivalence M hMcof hMw dM a K.obj
  let : ((SSet.uliftFunctor.{u + 1, u}).obj
      (simplicialPresheafMappingSpace (HypercoverFiniteRefinement.representableSSet X)
        (HypercoverZeroTensor.originalReplacement M dM K.obj))).KanComplex := (kanComplex_ulift_iff _).2 hG
  let := (spaces.vertexEquiv (largeTarget M dM (X := X) K)).property
  change HasSimplicialHomotopyInverse (rawReplacementToLarge (X := X) M dM K)
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (splitReplacementChart_weakEquivalence (X := X) M dM K))

/-- The target prism starts on the same raw source leg as the checked
pointed source provider. -/
theorem splitMateVerdierStage_sourceLeg (a : Index (ObjectClass.split J X)) :
    (splitMateVerdierStage M hMcof hMw dM K a).sourceLeg = originalRawSourceLeg K a :=
  rfl

end

end HigherToposTheory.HoyoisEquivalenceRecognition
