module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.MarkedTargetReceiver

import all HigherToposTheory.Chapter7.HypercoverSplitMate.SplitMateTargetPathAssembly
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismRawLoopFamily

/-! The canonical pointed target paths on the original Book split mate. -/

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

/-- All positive homotopy groups of the unchanged Book split mate are
identified by the original strict pointed comparison. -/
theorem splitMate_nativePositive :
    NativeSplitPositiveAt M dM hMcof hMw (X := X) K :=
  splitMate_positive_of_markedTargetPaths M hMcof hMw dM K
    (fun z => splitMate_markedTargetPaths M hMcof hMw dM K (exists_nativePrismPathCoordinates (K := K) z).some
      originalPrismRawLoop_refine)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
