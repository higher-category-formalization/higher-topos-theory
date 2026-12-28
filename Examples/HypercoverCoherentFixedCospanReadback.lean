module

import HigherToposTheory.Chapter7.HypercoverCoherentFixedCospanReadback
import HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison
import all Examples.BoundedHypercoverAugmentation
import all Examples.BoundedHypercoverColimitPrism

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.HypercoverIndexExample

open HypercoverIndex HypercoverInitiality HoyoisTestSpaceNaturality HoyoisFullDHI
open HoyoisLocalizedComparison SliceClassification

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- On the Boolean site, the actual fixed coefficient and augmentation
squares both restrict along the two distinct original refinements. -/
theorem fixedCoherentCospanReadback_moves :
    let D := fixedGlobalSectionsSiteData J
    let K := discreteKan Bool
    let A := boundedAugmentationTransport J terminalBase D.a D.L D.ha D.hL D.haLex D.hLLex
    ∃ (f : injectiveFixedTest D.I D.dI K ⟶ localCoefficient D.M D.dM K.obj)
      (R : FixedCospanReadback J base D.a D.L D.ha D.hL D.M D.dM terminalBase D.haLex D.hLLex A K)
      (i j : BoundedSplitHypercover.Index J base) (r s : decode splitClass i ⟶ decode splitClass j),
      fixedInjectiveUnit D.I D.dI K ≫ f = coefficientUnit D.M D.dM K.obj ∧
      (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base r) ≠
        (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base s) ∧
      checkedPrism i ∧ checkedPrism j ∧
      ∀ t : decode splitClass i ⟶ decode splitClass j,
        let p := SSet.yonedaEquiv.symm ((opEdge (Edge.mk' (boundedRefinement J base t))).edge)
        natTransWhiskerLeft p rfl rfl
          (natTransHom (intrinsicCoefficientAt J base D.a D.L D.ha D.hL K) ≫ R.targetIso.hom) =
          natTransWhiskerLeft p rfl rfl
            (R.sourceIso.hom ≫ natTransHom (originalCoefficientAt J base D.M D.dM K)) ∧
        natTransWhiskerLeft p rfl rfl
          (natTransHom (homotopyPrecomp (testSlice J base K) A) ≫ R.targetIso.hom) =
          natTransWhiskerLeft p rfl rfl
            (R.augmentationSourceIso.hom ≫ natTransHom (originalAugmentationAt J base D.M D.dM K)) := by
  dsimp only
  let D := fixedGlobalSectionsSiteData J
  obtain ⟨f, hf, ⟨R⟩⟩ :=
    exists_fixedCoherentCospanReadback_of_site J base terminalBase (discreteKan Bool)
  obtain ⟨i, j, r, s, hrs, hi, hj⟩ := boundedColimitPrism_moves
  refine ⟨f, R, i, j, r, s, hf, hrs, hi, hj, fun t ↦ ⟨?_, ?_⟩⟩
  · exact congrArg (natTransWhiskerLeft _ rfl rfl) R.unit_comm
  · exact congrArg (natTransWhiskerLeft _ rfl rfl) R.augmentation_comm

end
end HigherToposTheory.HypercoverIndexExample
