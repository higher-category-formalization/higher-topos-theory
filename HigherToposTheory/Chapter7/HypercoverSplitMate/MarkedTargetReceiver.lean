module

import HigherToposTheory.Chapter7.HypercoverNativePositive
import all HigherToposTheory.Chapter7.HypercoverSplitMate.MarkedTargetPaths
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.ActualAlignedEndpointComponents
import all HigherToposTheory.Chapter7.HypercoverSplitMateSphereSource
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalMarkedApexReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismComparison
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismStage
import all HigherToposTheory.Chapter7.HypercoverPointedSource.NativePrismPathCoordinates

/-! The canonical raw target path condition needed by the pointed DHI
receiver at the original split mate. -/

open CategoryTheory Opposite SSet Limits HomotopicalAlgebra MorphismProperty
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex HoyoisDegreeZero HoyoisFullDHI HoyoisLocalizedComparison
open VerdierClasses LocalModelStructure SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

set_option maxHeartbeats 750000 in
/-- The source proof supplies the sphere legs at the selected rectified point.
Only the target path readback remains as an input. -/
theorem splitMate_positive_of_markedTargetPaths
    (hTarget : ∀ z : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌,
      Nonempty (SplitMateMarkedTargetPaths M hMcof hMw dM K
        (exists_nativePrismPathCoordinates (K := K) z).some)) :
    NativeSplitPositiveAt M dM hMcof hMw (X := X) K := by
  let m := splitTargetMate (J := J) (X := X) M hMcof hMw dM K
  refine ⟨m, Iso.refl _, ?_, fun z n => ?_⟩
  · exact (Category.id_comp _).symm
  let A := (exists_nativePrismPathCoordinates (K := K) z).some
  let paths := nativePrismSpherePaths K A
  obtain ⟨hColimit⟩ := splitPrismSphereColimitProvider (J := J) (X := X) K z n
  obtain ⟨T⟩ := hTarget z
  let source := originalMarkedRawSphereEquiv K A.point M hMcof hMw dM T.point T.strictPath n paths hColimit
  let readback := T.readback
  let R : OriginalMarkedApexReadback M hMcof hMw dM K m z n :=
    { cover := A.cover
      point := A.point
      globalPoint := T.point
      strictPath := T.strictPath
      globalChart := (splitTargetRawStage M hMcof hMw dM K A.cover).globalChart
      globalEquivalence := splitMateVerdierStage_globalEquivalence M hMcof hMw dM K A.cover
      targetPath := T.apexPath
      stage := fun j => splitTargetRawStage M hMcof hMw dM K j.obj.left
      global_eq := fun j => splitMateVerdierStage_global_eq M hMcof hMw dM K j.obj.left A.cover
      comparison := fun j => (markedStageComparison M hMcof hMw dM K j.obj.left).raw
      paths := fun j => (readback j).choose
      source := source
      source_leg := fun j c => by
        let := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).property
        let : (simplicialPresheafMappingSpace j.obj.left.obj.left (constantCoefficient K.obj)).KanComplex :=
          originalMarkedSource_kan M hMw dM K j.obj.left
        have he := (readback j).choose_spec
        change _ = edgeGroupTransport n (readback j).choose.source _
        rw [he]
        have he' : markedSourcePath M hMcof hMw dM K A j = paths.path j := Edge.ext rfl
        rw [he']
        have hLeg := originalMarkedRawSphereEquiv_leg K A.point M hMcof hMw dM T.point T.strictPath
          n paths hColimit j (Quot.mk _ c)
        change source ((splitVerdierPointedColimit M hMcof hMw dM K n A.point T.point T.strictPath).cocone.ι.app
          (op j) (Quot.mk _ c)) = edgeGroupTransport n (paths.path j)
            (SimplicialHomotopyGroup.map (originalRawSourceLeg K j.obj.left) _ rfl
              (uliftMap _ _ _ (sphereClassesEquivHomotopyGroup (mark j).hom.left A.point (Quot.mk _ c))))
        exact hLeg }
  exact originalBasedMap_bijective_of_markedApexPaths M hMcof hMw dM K m z n R

end

end HigherToposTheory.HoyoisEquivalenceRecognition
