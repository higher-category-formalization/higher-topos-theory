module

import HigherToposTheory.Chapter7.HypercoverJointFixedCospanReadback
import HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison
import all Examples.BoundedHypercoverColimitPrism

open CategoryTheory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverIndexExample

open HypercoverIndex HypercoverInitiality HoyoisTestSpaceNaturality HoyoisFullDHI
open HoyoisLocalizedComparison HypercompletePresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- The same fixed chart square restricts along each of the distinct original
Boolean refinements, with its original strict cocone at both stages. -/
theorem jointFixedReplacement_strict_comm_moves :
    let D := fixedGlobalSectionsSiteData J
    let K := discreteKan Bool
    ∀ (f : injectiveFixedTest D.I D.dI K ⟶ localCoefficient D.M D.dM K.obj)
      (data : JointFixedReplacementChart J base D.M D.I D.hMcof D.hMw D.hIcof D.hIw D.dM D.dI K f),
      let U := fixedReplacementEdge J D.M D.I D.hMcof D.hMw D.hIcof D.hIw D.dM D.dI K f
      let G := mapHomotopyCategory (boundedNativeCoefficientFunctor J base)
      ∃ (i j : BoundedSplitHypercover.Index J base) (r s : decode splitClass i ⟶ decode splitClass j),
        (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base r) ≠
          (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base s) ∧
        checkedPrism i ∧ checkedPrism j ∧
        ∀ t : decode splitClass i ⟶ decode splitClass j,
          let p := SSet.yonedaEquiv.symm ((opEdge (Edge.mk' (boundedRefinement J base t))).edge)
          let W := mapHomotopyCategory ((pre p).app spaces.{0})
          W.map (G.map (homMk (vertexEdge U)) ≫ data.targetStrict.hom) =
            W.map (data.sourceStrict.hom ≫ natTransHom (originalCoefficientAt J base D.M D.dM K)) := by
  intro D K f data U G
  obtain ⟨i, j, r, s, hrs, hi, hj⟩ := boundedColimitPrism_moves
  refine ⟨i, j, r, s, hrs, hi, hj, fun t ↦ ?_⟩
  exact congrArg (mapHomotopyCategory ((pre (SSet.yonedaEquiv.symm
    ((opEdge (Edge.mk' (boundedRefinement J base t))).edge))).app spaces.{0})).map
    (jointFixedReplacement_strict_comm J base D.M D.I D.hMcof D.hMw D.hIcof D.hIw D.dM D.dI K f data)

end
end HigherToposTheory.HypercoverIndexExample
