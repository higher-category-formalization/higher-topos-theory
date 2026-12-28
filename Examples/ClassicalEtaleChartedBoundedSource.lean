module

import all HigherToposTheory.Chapter7.ClassicalEtaleChartedBoundedSource
import all HigherToposTheory.Chapter7.ClassicalEtaleBoundedEndpointSlices
import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedHomSlice
import all HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedPointedSourceChart
import all HigherToposTheory.Chapter7.BoundedHypercoverSourceTransport
import all Examples.ClassicalEtaleCech
import all Examples.ClassicalEtalePostnikovNaturality
import HigherToposTheory.Chapter7.ClassicalEtaleRaisedCoefficientEdge
import HigherToposTheory.Chapter1.DiscreteSpaces

/-! Both original cone bases at the moving bounded Čech chart over Spec ℤ. -/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality HypercoverIndex HoyoisEquivalenceRecognition HoyoisLocalizedComparison
  HoyoisTestSpaceNaturality SliceClassification

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The native site data supplies the injective model and factorization. At the bounded
Čech stage the original endpoint formulas hold on the same Boolean coefficient. -/
private theorem movingChartedBaseIso :
    let C := Site movingBase
    let J := topology movingBase
    let X := ⊤_ C
    let Y := discreteKan Bool
    ∃ d : BoundedSplitHypercover.Index J X,
      let i := ULift.up (opObjEquiv.symm (boundedVertex J X d))
      ((constantCoefficientDiagram C boolFlip).app (op X)).app (op ⦋0⦌) false = true ∧
      (liftedOriginalEvaluationBase J (X := X) Y).app (op ⦋0⦌) i =
        (strictSlice J (X := X) Y ≫ UL.map (uncurry (boundedMappingDiagram J X)) ≫
          spacesValueUniverseLift).app (op ⦋0⦌) i ∧
      (originalBoundedSourceBase J (X := X) Y).app (op ⦋0⦌) i =
        (UL.map (boundedInclusionOp J X ≫ mappingSpaces (constantCoefficient Y.obj)) ≫
          spacesValueUniverseLift).app (op ⦋0⦌) i ∧
      Nonempty (functorHomotopyObj (colimitConeDiagram (liftedOriginalEvaluationCone J X Y)) ≅
        functorHomotopyObj (colimitConeDiagram (boundedSourceCone J X Y))) := by
  obtain ⟨b, _, _, _, _⟩ := movingCechRefinements
  obtain ⟨d, _⟩ := exists_bounded_refinement b.obj
  let J := topology movingBase
  let X := ⊤_ (Site movingBase)
  let Y := discreteKan Bool
  let D := HoyoisFullDHI.fixedGlobalSectionsSiteData J
  let i := ULift.up (opObjEquiv.symm (boundedVertex J X d))
  refine ⟨d, rfl, ?_, ?_, ⟨?_⟩⟩
  · exact congrArg (fun r ↦ r.app (op ⦋0⦌) i) (liftedEvaluatedBase_slice J X Y).symm
  · exact congrArg (fun r ↦ r.app (op ⦋0⦌) i) (boundedSourceBase_slice J X Y).symm
  · exact chartedBoundedSourceBaseIso J (terminalIsTerminal (C := Site movingBase))
      D.I D.hIcof D.hIw D.dI Y

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
