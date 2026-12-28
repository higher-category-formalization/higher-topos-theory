module

import all HigherToposTheory.Chapter7.ClassicalEtaleJointProColimit
import all Examples.ClassicalEtaleJointColimitMoving

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open SliceClassification HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality ToposShape

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open EtaleSchemeComponents CoherentHypercoverIndex HypercoverIndex
open scoped HigherToposTheory.HypercoverExInfinity

/-- Use only the moving chart and its strict refinement from the Boolean witness.
All apex maps and the evaluated leg below use the source fixed by the pro-object comparison. -/
private theorem movingProColimitInsertion :
    let X := movingBase
    let Y : finiteKanTests.{0}.FullSubcategory := ⟨discreteKan Bool, booleanTruncated⟩
    let v : (jointUL.obj FinitePostnikovTests.{0}) _⦋0⦌ := ULift.up (testVertex Y.obj Y.property)
    let t : Y ⟶ Y := finiteKanTests.homMk boolFlip
    (spacesEdgeOfHom t.hom).edge ≠ (spacesEdgeOfHom (𝟙 Y.obj)).edge ∧
    ∃ (b : ConnectedAffineSplitEtaleIndex X) (f g : splitActual X b ⟶ movingTarget)
      (d : BoundedSplitHypercover.Index (topology X) (⊤_ (Site X)))
      (hd : IsConnectedAffineHypercover X (decode (etaleSplitClass X) d))
      (r : (⟨decode (etaleSplitClass X) d, hd⟩ : ConnectedAffineSplitEtaleIndex X) ⟶ b),
      let a := jointCodeVertex X d hd
      let p := ((strictToRefinementClass X ⋙ classicalComparison X).map r).op
      let j := op ((strictToRefinementClass X ⋙ classicalComparison X).obj b)
      f ≠ g ∧
      (colimitConeLeg (proTestCocone X ≫ evalAtVertex v spaces.{1}) a).edge =
        (colimitConeLeg (source X Y.obj) ((jointLiftedInclusion X).app (op ⦋0⦌) a)).edge ∧
      liftTestTypes.map ((actualClassicalRepresentedTests X Y.obj).map p) ≫
          proApexInsertion X Y _ ≫ (proColimitComponents X).map t =
        liftTestTypes.map ((actualClassicalTestMap X (kanTestToHomotopy.map t.hom)).app j) ≫
          proApexInsertion X Y j := by
  obtain ⟨hne, b, f, g, d, hd, hfg, ⟨r⟩, _⟩ := movingJointTestColimit
  refine ⟨hne, b, f, g, d, hd, ObjectProperty.homMk r, hfg, proTestCocone_leg movingBase _ _, ?_⟩
  rw [← Category.assoc, proApexInsertion_refinement, proApexInsertion_testMap]

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
