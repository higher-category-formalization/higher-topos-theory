module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.MarkedTargetPaths
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter7.HypercoverPointedSource.RawSourceRefinementTransport

/-! The target-prism receiver uses the source owner's chosen raw paths. -/

open CategoryTheory Opposite SSet Limits HomotopicalAlgebra MorphismProperty
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex HoyoisDegreeZero HoyoisFullDHI HoyoisLocalizedComparison
open VerdierClasses LocalModelStructure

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

variable {z : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌}
  (A : NativePrismPathCoordinates (K := K) z)

set_option maxHeartbeats 1000000 in
private theorem splitMateMarkedSource_path_comp (j : JoinedPrismMark A.cover) :
    homMk (originalSourceRefinementPath K (mark j) A.point) ≫
      homMk (markedSourcePath M hMcof hMw dM K A j) = homMk A.anchor := by
  let r : j.obj.left ⟶ A.cover := j.obj.hom
  let e := (SliceClassification.homEdge (originalRawSourceRefinementHomotopy K r)
    (nativePrismRawPoint A.point)).ofEq rfl (nativePrismRawRefinementPoint_eq r A.point)
  have href : e = originalSourceRefinementPath K r A.point := by
    apply Edge.ext
    exact originalRawSourceRefinementHomotopy_edge K r A.point
  have hmark : markedSourcePath M hMcof hMw dM K A j = A.paths.path j := Edge.ext rfl
  calc
    _ = homMk e ≫ homMk (A.paths.path j) :=
      congrArg₂ (fun h q => homMk h ≫ homMk q) href.symm hmark
    _ = homMk A.anchor := A.path_comp j

end

end HigherToposTheory.HoyoisEquivalenceRecognition
