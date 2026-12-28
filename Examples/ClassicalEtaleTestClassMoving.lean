module

import all Examples.ClassicalEtaleFixedOrdinaryMoving
import all HigherToposTheory.Chapter7.ClassicalEtaleTestClassInsertion

/-! Boolean negation survives passage to homotopy classes at the moving chart. -/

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

private theorem boolFlip_class_ne_id :
    let Y : finiteKanTests.{0}.FullSubcategory := ⟨discreteKan Bool, booleanTruncated⟩
    let t : Y ⟶ Y := finiteKanTests.homMk boolFlip
    strictTestClass.map t ≠ 𝟙 (strictTestClass.obj Y) := by
  intro Y t
  rw [← strictTestClass.map_id]
  intro h
  have hh := congrArg includeHomTests.map h
  have he : homMk (spacesEdgeOfHom boolFlip) = homMk (spacesEdgeOfHom (𝟙 (discreteKan Bool))) :=
    (homMk_spacesEdgeOfHom_eq_iff_homotopy _ _).2
      ((toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 hh)
  have hp := mapπ₀_spacesHom_eq_of_homMk_eq he
  rw [spacesHom_spacesEdgeOfHom, spacesHom_spacesEdgeOfHom] at hp
  exact Bool.noConfusion (show true = false from congrArg (π₀DiscreteKanEquiv Bool)
    (congrFun hp (π₀.mk (X := (discreteKan Bool).obj) false)))

private theorem movingClassInsertion :
    let X := movingBase
    let Y : finiteKanTests.{0}.FullSubcategory := ⟨discreteKan Bool, booleanTruncated⟩
    let v := testPoint Y
    let t : Y ⟶ Y := finiteKanTests.homMk boolFlip
    let T := strictTestClass.obj Y
    let a := strictTestClass.map t
    let β := edgeULiftUp.{2} booleanCoefficientEdge
    let A := liftTests (ordinaryEtaleTests X)
    let P := liftTests (coherentPostnikovTests X)
    let o := (ordinaryOnClasses X).map a
    let z := (postnikovOnClasses X).map a
    let u := (ordinaryPostnikovClasses X).hom.app T
    let w := (postnikovColimitClasses X).hom.app T
    a ≠ 𝟙 T ∧
    o = spacesπ₀.map (homMk (β.map A)) ∧
    z = spacesπ₀.map (homMk (β.map P)) ∧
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
      l ≫ ordinaryClassInsertion X T _ ≫ o = m ≫ ordinaryClassInsertion X T j ∧
      l ≫ ordinaryClassInsertion X T _ ≫ u ≫ z ≫ w = m ≫ proApexInsertion X Y j := by
  let X := movingBase
  let Y : finiteKanTests.{0}.FullSubcategory := ⟨discreteKan Bool, booleanTruncated⟩
  let t : Y ⟶ Y := finiteKanTests.homMk boolFlip
  have hb : edgeULiftUp.{2} booleanCoefficientEdge = edgeULiftUp (strictFiniteEdge t.hom Y.property Y.property) :=
    congrArg edgeULiftUp (Edge.ext (Subtype.ext booleanCoefficient_edge_val))
  dsimp only
  rw [(shapeClass_strict X t).1, (shapeClass_strict X t).2.1, hb]
  refine ⟨boolFlip_class_ne_id, rfl, rfl, ?_⟩
  · have h := movingFixedOrdinaryInsertion
    dsimp only at h
    rw [hb] at h
    exact h


end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
