module

import all HigherToposTheory.Chapter7.ClassicalEtaleFixedOrdinaryInsertion
import all Examples.ClassicalEtaleJointProColimit

/-! Read Boolean negation through both shape maps at the fixed classical apex. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open SliceClassification HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality ToposShape

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false
open EtaleSchemeComponents CoherentHypercoverIndex HypercoverIndex
open scoped HigherToposTheory.HypercoverExInfinity
set_option maxHeartbeats 900000

private theorem movingFixedOrdinaryInsertion :
    let X := movingBase
    let Y : finiteKanTests.{0}.FullSubcategory := ⟨discreteKan Bool, booleanTruncated⟩
    let v := testPoint Y
    let t : Y ⟶ Y := finiteKanTests.homMk boolFlip
    let β := edgeULiftUp.{2} booleanCoefficientEdge
    let A := liftTests (ordinaryEtaleTests X)
    let P := liftTests (coherentPostnikovTests X)
    let o := spacesπ₀.map (homMk (β.map A))
    let z := spacesπ₀.map (homMk (β.map P))
    let u := (ordinaryPostnikovComponents X).hom.app Y
    let w := (postnikovColimitIso X).hom.app Y
    (spacesEdgeOfHom t.hom).edge ≠ (spacesEdgeOfHom (𝟙 Y.obj)).edge ∧
    ∃ (b : ConnectedAffineSplitEtaleIndex X) (f g : splitActual X b ⟶ movingTarget)
      (d : BoundedSplitHypercover.Index (topology X) (⊤_ (Site X)))
      (hd : IsConnectedAffineHypercover X (decode (etaleSplitClass X) d))
      (r : (⟨decode (etaleSplitClass X) d, hd⟩ : ConnectedAffineSplitEtaleIndex X) ⟶ b),
      let a := jointCodeVertex X d hd
      let p := ((strictToRefinementClass X ⋙ classicalComparison X).map r).op
      let j := op ((strictToRefinementClass X ⋙ classicalComparison X).obj b)
      let l := liftTestTypes.map ((actualClassicalRepresentedTests X Y.obj).map p)
      let m := liftTestTypes.map ((actualClassicalTestMap X (kanTestToHomotopy.map t.hom)).app j)
      f ≠ g ∧
      (colimitConeLeg (proTestCocone X ≫ evalAtVertex v spaces.{1}) a).edge =
        (colimitConeLeg (source X Y.obj) ((jointLiftedInclusion X).app (op ⦋0⦌) a)).edge ∧
      o ≫ u = u ≫ z ∧
      l ≫ ordinaryInsertion X Y _ ≫ o = m ≫ ordinaryInsertion X Y j ∧
      l ≫ ordinaryInsertion X Y _ ≫ u ≫ z ≫ w = m ≫ proApexInsertion X Y j := by
  let X := movingBase
  let Y : finiteKanTests.{0}.FullSubcategory := ⟨discreteKan Bool, booleanTruncated⟩
  let t : Y ⟶ Y := finiteKanTests.homMk boolFlip
  obtain ⟨hn, b, f, g, d, hd, r, hfg, hj, hm⟩ := movingProColimitInsertion
  have hb : edgeULiftUp.{2} booleanCoefficientEdge = edgeULiftUp (strictFiniteEdge t.hom Y.property Y.property) :=
    congrArg edgeULiftUp (Edge.ext (Subtype.ext booleanCoefficient_edge_val))
  dsimp only
  rw [hb]
  refine ⟨hn, b, f, g, d, hd, r, hfg, hj, ?_, ?_, ?_⟩
  · exact ordinaryPostnikov_strict X t
  · let p := ((strictToRefinementClass X ⋙ classicalComparison X).map r).op
    rw [← Category.assoc, ordinaryInsertion_refinement X Y p]
    exact (ordinaryInsertion_strict X t (op ((strictToRefinementClass X ⋙ classicalComparison X).obj b))).symm
  · have h := (postnikovColimitIso X).hom.naturality t
    change testAction (liftTests (coherentPostnikovTests X)) t ≫ _ = _ at h
    rw [h, ← Category.assoc ((ordinaryPostnikovComponents X).hom.app Y),
      ← Category.assoc (ordinaryInsertion X Y _), ordinaryInsertion_postnikov]
    exact hm


end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
