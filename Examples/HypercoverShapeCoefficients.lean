module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter7.HypercoverShapeCoefficients
import all Examples.BoundedHypercoverColimit

open CategoryTheory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverIndexExample

open HypercoverIndex HypercoverInitiality HoyoisTestSpaceNaturality SliceClassification
open LocalModelStructure
open LeanFormalizations.Quasicategories

noncomputable section

local notation "Shv" =>
  SSet.Subcomplex.toSSet (SiteSheaves.sheavesOnSite (nerveTopology J))

private def flip : discreteKan Bool ⟶ discreteKan Bool :=
  discreteKanFunctor.map (TypeCat.ofHom Bool.not)

private theorem flip_ne_id : (spacesEdgeOfHom flip).edge ≠
    (spacesEdgeOfHom (𝟙 (discreteKan Bool))).edge := by
  intro h
  have he : spacesEdgeOfHom flip = spacesEdgeOfHom (𝟙 (discreteKan Bool)) := Edge.ext h
  have hf := congrArg spacesHom he
  rw [spacesHom_spacesEdgeOfHom, spacesHom_spacesEdgeOfHom] at hf
  exact Bool.noConfusion (show true = false from congrArg (fun f ↦ f.hom.app (op ⦋0⦌) false) hf)

/-- The named coefficient unit is natural on an original refinement paired with Boolean negation.
The two original refinements give different stage maps, and the Boolean flip gives a different
product edge from the identity test map. -/
private theorem coefficientCylinder_moves (a : presheaves (nerve Site) ⟶ Shv)
    (L : Shv ⟶ (hypercompletion Shv : SSet.{1}))
    (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletion Shv).ι) :
    ∃ (i j : BoundedSplitHypercover.Index J base)
      (r s : decode splitClass i ⟶ decode splitClass j),
      (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base r) ≠
        (boundedToSpaces J base).app (op ⦋1⦌) (boundedRefinement J base s) ∧
      let p := SSet.yonedaEquiv.symm
        ((opEdge (Edge.mk' (boundedRefinement J base r))).edge)
      let f := SSet.yonedaEquiv.symm (spacesEdgeOfHom flip).edge
      let g := SSet.yonedaEquiv.symm (spacesEdgeOfHom (𝟙 (discreteKan Bool))).edge
      let e := Edge.mk' (SSet.yonedaEquiv (lift p f))
      let H := simplicialHomotopyOfCylinder (smallIntrinsicCoefficientCylinder J base a L ha hL)
        (smallIntrinsicCoefficientCylinder_source J base a L ha hL)
        (smallIntrinsicCoefficientCylinder_target J base a L ha hL)
      lift p f ≠ lift p g ∧
        homMk (e.map (smallIntrinsicSource J base)) ≫ homMk (homEdge H _) =
          homMk (homEdge H _) ≫ homMk (e.map (smallIntrinsicLocalized J base a L)) := by
  obtain ⟨i, j, r, s, hrs⟩ := bounded_moving_refinements
  refine ⟨i, j, r, s, hrs, ?_, homEdge_naturality _ _⟩
  intro h
  apply flip_ne_id
  apply SSet.yonedaEquiv.symm.injective
  simpa only [CartesianMonoidalCategory.lift_snd] using
    congrArg (· ≫ snd (BoundedMappingIndex J base) spaces.{0}) h

end

end HigherToposTheory.HypercoverIndexExample
