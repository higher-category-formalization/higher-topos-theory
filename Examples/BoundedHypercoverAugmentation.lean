module

import HigherToposTheory.Chapter6.NToposRemarks
import HigherToposTheory.Chapter7.BoundedHypercoverAugmentation
import HigherToposTheory.Chapter7.HypercompletionExistence
import all Examples.HypercoverShapeCoefficients
import all Examples.BoundedHypercoverColimit

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift snd)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverIndexExample

open HypercoverIndex HypercoverInitiality HoyoisTestSpaceNaturality SliceClassification
open LocalModelStructure
open LeanFormalizations.Quasicategories

noncomputable section

local notation "Shv" => SSet.Subcomplex.toSSet (SiteSheaves.sheavesOnSite (nerveTopology J))
local notation "Hyp" => SSet.Subcomplex.toSSet (hypercompletion Shv)

private def terminalBase : IsTerminal base :=
  IsTerminal.ofUniqueHom (fun _ ↦ PUnit.unit) (fun _ _ ↦ Subsingleton.elim _ _)

/-- The augmentation is natural on an original refinement paired with Boolean negation.
The two original refinements give different stage maps, and negation changes the product edge.
The actual augmentation is invertible at both ends of the mixed edge. -/
private theorem boundedAugmentation_moves :
    ∃ (a : presheaves (nerve Site) ⟶ Shv) (L : Shv ⟶ Hyp)
      (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
      (hL : IsQuasicategoryLeftAdjoint L (hypercompletion Shv).ι)
      (haLex : IsLeftExact a) (hLLex : IsLeftExact L)
      (i j : BoundedSplitHypercover.Index J base) (r s : decode splitClass i ⟶ decode splitClass j),
      r.hom.left ≫ (decode splitClass j).obj.hom = (decode splitClass i).obj.hom ∧
      (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base r) ≠
        (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base s) ∧
      let p := SSet.yonedaEquiv.symm
        ((opEdge (Edge.mk' (boundedRefinement J base r))).edge)
      let f := SSet.yonedaEquiv.symm (spacesEdgeOfHom flip).edge
      let g := SSet.yonedaEquiv.symm (spacesEdgeOfHom (𝟙 (discreteKan Bool))).edge
      let e := Edge.mk' (SSet.yonedaEquiv (lift p f))
      let H := boundedAugmentationTransport J terminalBase a L ha hL haLex hLLex
      let π := StrictHypercoverMapping.namedGlobalSections J terminalBase a L ha hL haLex hLLex
      let F := uncurry ((π.inverseImage ≫ π.pushforward) ≫
        FilteredDiagonalBaseChange.diagonalFunctor (BoundedMappingIndex J base) spaces.{0})
      let T := BoundedMappingIndex J base ⊗ spaces.{0}
      lift p f ≠ lift p g ∧
        IsIso (homMk (homEdge H (T.δ 1 e.edge))) ∧
        IsIso (homMk (homEdge H (T.δ 0 e.edge))) ∧
        homMk (e.map F) ≫ homMk (homEdge H _) =
          homMk (homEdge H _) ≫ homMk (e.map (smallIntrinsicLocalized J base a L)) := by
  obtain ⟨a, ha, _⟩ := exists_topologicalLocalization_sheavesOnSite (nerveTopology J)
  let : (Shv : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, hL⟩ := (isInfinityTopos_sheavesOnSite
    (nerveTopology J)).exists_accessibleLeftExactLocalization_hypercompletion
  obtain ⟨i, j, r, s, hrs⟩ := bounded_moving_refinements
  have hIso := boundedAugmentationTransport_isIso J terminalBase a L ha.adjunction hL.adjunction
    ha.leftExact hL.leftExact
  refine ⟨a, L, ha.adjunction, hL.adjunction, ha.leftExact, hL.leftExact, i, j, r, s,
    r.hom.w, hrs, ?_, hIso _, hIso _, homEdge_naturality _ _⟩
  intro h
  apply flip_ne_id
  apply SSet.yonedaEquiv.symm.injective
  simpa only [CartesianMonoidalCategory.lift_snd] using
    congrArg (· ≫ snd (BoundedMappingIndex J base) spaces.{0}) h

end

end HigherToposTheory.HypercoverIndexExample
