module

import HigherToposTheory.Chapter7.ClassicalEtalePostnikovNaturality
import all HigherToposTheory.Chapter7.ClassicalEtaleRefinements
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter7.SkyscraperSheaves
import all Examples.ClassicalEtaleCech

/-! The original Čech radial over Spec ℤ on the moving Boolean coefficient. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

noncomputable section

section MovingExample

open EtaleSchemeComponents

private abbrev movingBase := Spec (.of ℤ)

local instance : IsLocallyNoetherian movingBase :=
  inferInstanceAs (IsLocallyNoetherian (Spec (.of ℤ)))

private def boolFlip : discreteKan Bool ⟶ discreteKan Bool :=
  discreteKanFunctor.map (TypeCat.ofHom Bool.not)

private theorem boolFlip_edge_ne_id :
    (spacesEdgeOfHom boolFlip).edge ≠ (spacesEdgeOfHom (𝟙 (discreteKan Bool))).edge := by
  intro h
  have he : spacesEdgeOfHom boolFlip = spacesEdgeOfHom (𝟙 (discreteKan Bool)) := Edge.ext h
  have hm := congrArg spacesHom he
  rw [spacesHom_spacesEdgeOfHom, spacesHom_spacesEdgeOfHom] at hm
  exact Bool.noConfusion
    (show true = false from congrArg (fun f => f.hom.app (op ⦋0⦌) false) hm)

set_option backward.isDefEq.respectTransparency false in
/-- The original Čech chart over Spec ℤ retains its augmentation readback and
its ordinary pro-object radial commutes with the nonidentity Boolean test edge. -/
private theorem movingClassicalProEvaluation :
    let Y := discreteKan Bool
    let X := movingBase
    let h : TruncatedTest Y := ⟨0, isTruncatedObject_ofKan_discreteKan Bool⟩
    (spacesEdgeOfHom boolFlip).edge ≠ (spacesEdgeOfHom (𝟙 Y)).edge ∧
    ∃ (b : ConnectedAffineSplitEtaleIndex X) (f g : splitActual X b ⟶ movingTarget),
      f ≠ g ∧
      let a := op ((strictToRefinementClass X).obj b)
      let j := (classicalComparison X).op.obj a
      let S := (actualClassicalRepresentedTestsRestriction X Y).hom.app a
      let t := kanTestToHomotopy.map boolFlip
      ∀ c : (connectedEtaleRepresentedTests X Y).obj a,
        (classicalProEvaluation X).map t
            (classicalProRadial X Y j (ULift.up (S c))) =
          classicalProRadial X Y j
            (ULift.up (S ((connectedClassicalTestMap X (Y := Y) (Z := Y) t).app a c))) ∧
        (actualClassicalColimitIsoPostnikov X Y h).hom
            (ULift.up (colimit.ι (actualClassicalRepresentedTests X Y) j (S c))) =
          (connectedPostnikovRadial X Y h a) (ULift.up c) := by
  obtain ⟨b, f, g, hne, _⟩ := movingCechRefinements
  refine ⟨boolFlip_edge_ne_id, b, f, g, hne, fun c => ⟨?_, ?_⟩⟩
  · let Y := discreteKan Bool
    let a := op ((strictToRefinementClass movingBase).obj b)
    let j := (classicalComparison movingBase).op.obj a
    let t := kanTestToHomotopy.map boolFlip
    have hmap := ConcreteCategory.congr_hom (NatTrans.congr_app
      (actualClassicalRepresentedTestsRestriction_testMap movingBase (Y := Y) (Z := Y) t) a) c
    let z : ULift.{1} ((actualClassicalRepresentedTests movingBase Y).obj j) :=
      ULift.up ((actualClassicalRepresentedTestsRestriction movingBase Y).hom.app a c)
    have hrad := ConcreteCategory.congr_hom
      (classicalProRadial_testMap movingBase (Y := Y) (Z := Y) t j) z
    exact hrad.symm.trans (congrArg (fun z => classicalProRadial movingBase Y j (ULift.up z)) hmap.symm)
  · exact actualClassicalColimitIsoPostnikov_leg movingBase _ _ _ c

end MovingExample

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
