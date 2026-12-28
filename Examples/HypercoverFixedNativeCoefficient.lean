module

import HigherToposTheory.Chapter7.HypercoverFixedNativeCoefficient
import HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison
import all Examples.BoundedHypercoverColimitPrism

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverIndexExample

open HypercoverIndex HypercoverInitiality HoyoisTestSpaceNaturality HoyoisFullDHI
open HoyoisLocalizedComparison HypercompletePresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- At the Boolean test, one literal factor and its native unit square restrict to both
distinct original refinements. The two stages retain the whole strict cocone prisms. -/
theorem fixedNativeCoefficientSquare_moves :
    let D := fixedGlobalSectionsSiteData J
    let K := discreteKan Bool
    let G := mapHomotopyCategory (boundedNativeCoefficientFunctor J base)
    ∃ (f : injectiveFixedTest D.I D.dI K ⟶ localCoefficient D.M D.dM K.obj),
      fixedInjectiveUnit D.I D.dI K ≫ f = coefficientUnit D.M D.dM K.obj ∧
      let U := fixedReplacementEdge J D.M D.I D.hMcof D.hMw D.hIcof D.hIw D.dM D.dI K f
      ∃ (source : functorHomotopyObj (testSlice J base K ≫ smallIntrinsicSource J base) ≅
          G.obj (HomotopyCategory.mk (edgeSource U)))
        (target : functorHomotopyObj (testSlice J base K ≫ smallIntrinsicLocalized J base D.a D.L) ≅
          G.obj (HomotopyCategory.mk (edgeTarget U)))
        (i j : BoundedSplitHypercover.Index J base) (r s : decode splitClass i ⟶ decode splitClass j),
        (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base r) ≠
          (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base s) ∧
        checkedPrism i ∧ checkedPrism j ∧
        ∀ t : decode splitClass i ⟶ decode splitClass j,
          let p := SSet.yonedaEquiv.symm ((opEdge (Edge.mk' (boundedRefinement J base t))).edge)
          let W := mapHomotopyCategory ((pre p).app spaces.{0})
          W.map (natTransHom (intrinsicCoefficientAt J base D.a D.L D.ha D.hL K) ≫ target.hom) =
            W.map (source.hom ≫ G.map (homMk (vertexEdge U))) := by
  dsimp only
  let D := fixedGlobalSectionsSiteData J
  obtain ⟨f, hf, source, target, h⟩ := exists_fixedReplacementNativeDiagramSquare J D.M D.I
    D.hMcof D.hMw D.hIcof D.hIw D.dM D.dI D.a D.L D.ha D.hL D.F D.hF base (discreteKan Bool)
  obtain ⟨i, j, r, s, hrs, hi, hj⟩ := boundedColimitPrism_moves
  refine ⟨f, hf, source, target, i, j, r, s, hrs, hi, hj, fun t ↦ ?_⟩
  exact congrArg (mapHomotopyCategory ((pre (SSet.yonedaEquiv.symm
    ((opEdge (Edge.mk' (boundedRefinement J base t))).edge))).app spaces.{0})).map h

end
end HigherToposTheory.HypercoverIndexExample
