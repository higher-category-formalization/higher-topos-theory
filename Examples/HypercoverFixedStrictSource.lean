module

import HigherToposTheory.Chapter7.HypercoverFixedStrictSource
import HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison
import all Examples.BoundedHypercoverColimitPrism

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HypercoverIndexExample

open HypercoverIndex HypercoverInitiality HoyoisTestSpaceNaturality HoyoisFullDHI
  HoyoisLocalizedComparison HypercompletePresentation StrictHypercoverMapping

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The mounted source comparison reads back to its chart unit along two
distinct original opposite refinements for the same replacement factor. -/
theorem fixedReplacementSourceStrict_moves :
    let D := fixedGlobalSectionsSiteData J
    let K := discreteKan Bool
    let G := mapHomotopyCategory (boundedNativeCoefficientFunctor J base)
    let P := functorHomotopyObj (boundedInclusionOp J base ≫ strictDiagram K)
    ∀ (f : injectiveFixedTest D.I D.dI K ⟶ localCoefficient D.M D.dM K.obj),
      let U := fixedReplacementEdge J D.M D.I D.hMcof D.hMw D.hIcof D.hIw D.dM D.dI K f
      ∀ {v : (presheaves (nerve Site)) _⦋0⦌}
        (hv : chartedCoefficientVertex Site (injectiveFixedTest D.I D.dI K) = v)
        (hBridge : IsIso (fixedReplacementSourceChartBridge J base D.I D.dI K hv))
        (sourceUnit : G.obj (HomotopyCategory.mk (edgeSource U)) ≅ G.obj (HomotopyCategory.mk v))
        (sourceChange : P ≅ P),
        ∃ (i j : BoundedSplitHypercover.Index J base)
          (r s : decode splitClass i ⟶ decode splitClass j),
          (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base r) ≠
            (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base s) ∧
          ∀ t : decode splitClass i ⟶ decode splitClass j,
            let p := SSet.yonedaEquiv.symm ((opEdge (Edge.mk' (boundedRefinement J base t))).edge)
            let W := mapHomotopyCategory ((pre p).app spaces.{0})
            let source := fixedReplacementSourceStrictOfChart J base D.M D.I D.hMcof D.hMw
              D.hIcof D.hIw D.dM D.dI K f hv hBridge sourceUnit sourceChange
            W.map (source.hom ≫ sourceChange.hom ≫
              fixedReplacementSourceChartBridge J base D.I D.dI K hv) = W.map sourceUnit.hom := by
  intro D K G P f U v hv hBridge sourceUnit sourceChange
  let := hBridge
  let bridge : P ≅ G.obj (HomotopyCategory.mk v) :=
    asIso (fixedReplacementSourceChartBridge J base D.I D.dI K hv)
  have h := fixedReplacementSourceStrict_comp_chart J base D.M D.I D.hMcof D.hMw
    D.hIcof D.hIw D.dM D.dI K f (v := v) sourceUnit bridge sourceChange
  obtain ⟨i, j, r, s, hrs, _, _⟩ := boundedColimitPrism_moves
  refine ⟨i, j, r, s, hrs, fun t ↦ ?_⟩
  let p := SSet.yonedaEquiv.symm ((opEdge (Edge.mk' (boundedRefinement J base t))).edge)
  exact congrArg (mapHomotopyCategory ((pre p).app spaces.{0})).map h

end
end HigherToposTheory.HypercoverIndexExample
