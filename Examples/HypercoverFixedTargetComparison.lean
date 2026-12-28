module

import HigherToposTheory.Chapter7.HypercoverFixedTargetComparison
import HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison
import all Examples.BoundedHypercoverColimitPrism

open CategoryTheory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverIndexExample

open HypercoverIndex HypercoverInitiality HoyoisTestSpaceNaturality HoyoisFullDHI
open LocalModelStructure HoyoisLocalizedComparison HypercompletePresentation

noncomputable section

set_option maxHeartbeats 800000

/-- The forward class of the selected inverse, after the original coefficient
cylinder, restricts to the same two distinct original refinement paths. -/
theorem fixedCoherentMountedTargetIso_moves :
    let D := fixedGlobalSectionsSiteData J
    let K := discreteKan Bool
    let G := mapHomotopyCategory (boundedNativeCoefficientFunctor J base)
    let P := localCoefficient D.M D.dM K.obj
    let strictEnd := boundedInclusionOp J base ≫ mappingSpaces (A := ObjectClass.split J base) P
    let nativeEnd := fixedChartNativeDiagram Site J base P
    let compare := @natTransHom (BoundedMappingIndex J base) spaces.{0} strictEnd nativeEnd
      (fixedCompletedHomMap Site J base P)
    ∀ f : injectiveFixedTest D.I D.dI K ⟶ P,
      let U := fixedReplacementEdge J D.M D.I D.hMcof D.hMw D.hIcof D.hIw D.dM D.dI K f
      let mounted := G.obj (HomotopyCategory.mk (edgeTarget U))
      let completed := functorHomotopyObj nativeEnd
      let strict := functorHomotopyObj strictEnd
      ∀ (unit : mounted ≅ completed) (inverse : completed ≅ strict)
        (endpointChange : strict ≅ strict), inverse.inv = compare →
      let target := fixedCoherentMountedTargetIso J base D.M D.I D.hMcof D.hMw
        D.hIcof D.hIw D.dM D.dI K f unit inverse endpointChange
      let original := @natTransHom (BoundedMappingIndex J base) spaces.{0}
        (boundedInclusionOp J base ≫ strictDiagram (J := J) (X := base) K) strictEnd
        (originalCoefficientAt J base D.M D.dM K)
      ∃ (i j : BoundedSplitHypercover.Index J base) (r s : decode splitClass i ⟶ decode splitClass j),
        (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base r) ≠
          (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base s) ∧
        ∀ t : decode splitClass i ⟶ decode splitClass j,
          let p := SSet.yonedaEquiv.symm ((opEdge (Edge.mk' (boundedRefinement J base t))).edge)
          let W := mapHomotopyCategory ((pre p).app spaces.{0})
          W.map (original ≫ target.inv ≫ unit.hom) =
            W.map (original ≫ endpointChange.hom ≫ compare) := by
  intro D K G P strictEnd nativeEnd compare f U mounted completed strict unit inverse
    endpointChange hSelected target original
  have hTarget : target.inv ≫ unit.hom = endpointChange.hom ≫ compare :=
    fixedCoherentMountedTargetIso_inv_comp J base D.M D.I D.hMcof D.hMw
      D.hIcof D.hIw D.dM D.dI K f unit inverse endpointChange hSelected
  obtain ⟨i, j, r, s, hrs, _, _⟩ := boundedColimitPrism_moves
  refine ⟨i, j, r, s, hrs, fun t ↦ ?_⟩
  rw [hTarget]

end
end HigherToposTheory.HypercoverIndexExample
