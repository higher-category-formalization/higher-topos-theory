module

import HigherToposTheory.Chapter7.HypercoverFixedCospanReadback
import HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison
import all Examples.BoundedHypercoverAugmentation
import all Examples.BoundedHypercoverColimitPrism

open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HypercoverIndexExample

open HypercoverIndex HypercoverInitiality HoyoisTestSpaceNaturality HoyoisFullDHI SliceClassification

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- At the named Boolean test and the chosen ordinary-site presentations, both cospan
equations restrict along the same two original refinements. Their source and target
stages have the original strict cocone readback. -/
theorem fixedCospanReadback_moves
    (B : let D := fixedGlobalSectionsSiteData J
      FixedCoefficientReadback J base D.a D.L D.ha D.hL D.M D.dM (discreteKan Bool)) :
    let D := fixedGlobalSectionsSiteData J
    let K := discreteKan Bool
    let A := boundedAugmentationTransport J terminalBase D.a D.L D.ha D.hL D.haLex D.hLLex
    ∃ (R : FixedCospanReadback J base D.a D.L D.ha D.hL D.M D.dM terminalBase D.haLex D.hLLex A K)
      (i j : BoundedSplitHypercover.Index J base) (r s : decode splitClass i ⟶ decode splitClass j),
      R.toFixedCoefficientReadback = B ∧
      (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base r) ≠
        (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base s) ∧
      checkedPrism i ∧ checkedPrism j ∧
      ∀ t : decode splitClass i ⟶ decode splitClass j,
        let p := SSet.yonedaEquiv.symm ((opEdge (Edge.mk' (boundedRefinement J base t))).edge)
        natTransWhiskerLeft p rfl rfl
          (natTransHom (intrinsicCoefficientAt J base D.a D.L D.ha D.hL K) ≫ B.targetIso.hom) =
          natTransWhiskerLeft p rfl rfl
            (B.sourceIso.hom ≫ natTransHom (originalCoefficientAt J base D.M D.dM K)) ∧
        natTransWhiskerLeft p rfl rfl
          (natTransHom (homotopyPrecomp (testSlice J base K) A) ≫ B.targetIso.hom) =
          natTransWhiskerLeft p rfl rfl
            (R.augmentationSourceIso.hom ≫ natTransHom (originalAugmentationAt J base D.M D.dM K)) := by
  dsimp only
  let D := fixedGlobalSectionsSiteData J
  let R := boundedAugmentationFixedCospanReadback J base D.a D.L D.ha D.hL D.M D.dM
    terminalBase D.haLex D.hLLex D.hMcof D.hMw (discreteKan Bool) B
  have hB : R.toFixedCoefficientReadback = B := rfl
  have hTarget := congrArg FixedCoefficientReadback.targetIso hB
  obtain ⟨i, j, r, s, hrs, hi, hj⟩ := boundedColimitPrism_moves
  refine ⟨R, i, j, r, s, hB, hrs, hi, hj, fun t ↦ ⟨?_, ?_⟩⟩
  · exact congrArg (natTransWhiskerLeft _ rfl rfl) B.unit_comm
  · rw [← hTarget]
    exact congrArg (natTransWhiskerLeft _ rfl rfl) R.augmentation_comm

end
end HigherToposTheory.HypercoverIndexExample
