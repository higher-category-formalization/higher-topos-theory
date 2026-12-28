module

import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovNaturality
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedPointedSourceChart
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedSourceChartComparison
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedStageComponents
import all HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import all HigherToposTheory.Chapter7.SpaceColimitComponents
import all Examples.ClassicalEtaleCech
import HigherToposTheory.Chapter1.DiscreteSpaces
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovCoefficient
import all Examples.ClassicalEtalePostnikovNaturality
import all HigherToposTheory.Chapter7.ClassicalEtaleRefinements
import all HigherToposTheory.Chapter7.ClassicalEtaleMovingSourceFamily

/-! The original moving Spec ℤ chart and Boolean coefficient. -/

open AlgebraicGeometry CategoryTheory MonoidalClosed CategoryTheory.Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality HoyoisEquivalenceRecognition

universe u

noncomputable section

open EtaleSchemeComponents HypercoverIndex in
/-- The moving Čech chart supplies an actual bounded refinement at which the
original evaluated radial leg commutes with Boolean negation. -/
private theorem movingEvaluationLeg :
    (spacesEdgeOfHom boolFlip).edge ≠
        (spacesEdgeOfHom (𝟙 (discreteKan Bool))).edge ∧
      ∃ (b : ConnectedAffineSplitEtaleIndex movingBase) (f g : splitActual movingBase b ⟶ movingTarget)
        (d : BoundedSplitHypercover.Index (topology movingBase) (⊤_ (Site movingBase))),
        f ≠ g ∧
        Nonempty (decode (ObjectClass.split (topology movingBase) (⊤_ (Site movingBase))) d ⟶ b.obj) ∧
        let i := opObjEquiv.symm (boundedVertex (topology movingBase) (⊤_ (Site movingBase)) d)
        homMk (colimitConeLeg (evaluated (Q movingBase) (discreteKan Bool)) i) ≫
            evalCoefficientApex (Q movingBase) boolFlip =
          evalCoefficientStage (Q movingBase) boolFlip i ≫
            homMk (colimitConeLeg (evaluated (Q movingBase) (discreteKan Bool)) i) := by
  obtain ⟨b, f, g, hfg, _⟩ := movingCechRefinements
  obtain ⟨d, hd⟩ := exists_bounded_refinement b.obj
  exact ⟨boolFlip_edge_ne_id, b, f, g, d, hfg, hd, evalCoefficient_leg _ boolFlip _⟩

section

open HoyoisTestSpaceNaturality EtaleSchemeComponents HypercoverIndex

set_option backward.isDefEq.respectTransparency false

private theorem movingLiftedStrictCoefficient_vertex (i : Fin 2) :
    (liftedStrictCoefficient boolFlip).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      ULift.up (spaces.ofKan (discreteKan Bool)) := by
  change ULift.up ((SSet.yonedaEquiv.symm (spacesEdgeOfHom boolFlip).edge).app
    (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) = _
  rw [edge_app (spacesEdgeOfHom boolFlip)]
  fin_cases i <;> rfl

set_option maxHeartbeats 550000 in
private theorem movingCoherentCoefficientConeBase :
    let J := topology movingBase
    let X := ⊤_ (Site movingBase)
    let V := spaces.{1}
    let k := liftedStrictCoefficient boolFlip
    (spacesEdgeOfHom boolFlip).edge ≠ (spacesEdgeOfHom (𝟙 (discreteKan Bool))).edge ∧
      ∃ (b : ConnectedAffineSplitEtaleIndex movingBase) (f g : splitActual movingBase b ⟶ movingTarget)
        (d : BoundedSplitHypercover.Index J X),
        f ≠ g ∧ Nonempty (decode (ObjectClass.split J X) d ⟶ b.obj) ∧
        let j : (D movingBase) _⦋0⦌ := ULift.up (opObjEquiv.symm (boundedVertex J X d))
        ∃ r : (Δ[1] : SSet.{2}) ⟶ (ihom (simplicialRightCone (D movingBase))).obj V,
          (∀ i : Fin 2, r.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
            functionSpaceVertexEquiv _ _ (source movingBase (discreteKan Bool))) ∧
          r ≫ (MonoidalClosed.pre (simplicialRightConeDiagram.app (D movingBase))).app V ≫
              evalAtVertex j V =
            k ≫ literalBoundedMappingClassifier J (terminalIsTerminal (C := Site movingBase)) ≫
              evalAtVertex j V := by
  obtain ⟨hne, b, f, g, d, hfg, hd, _⟩ := movingEvaluationLeg
  let J := topology movingBase
  let X := ⊤_ (Site movingBase)
  let k := liftedStrictCoefficient boolFlip
  let j : (D movingBase) _⦋0⦌ := ULift.up (opObjEquiv.symm (boundedVertex J X d))
  let hX := terminalIsTerminal (C := Site movingBase)
  obtain ⟨r, hV, hR⟩ := exists_coefficientSourceFamily_onStrictInterval J hX boolFlip (fun i ↦ by
    fin_cases i <;> exact movingLiftedStrictCoefficient_vertex _)
  refine ⟨hne, b, f, g, d, hfg, hd, r, ?_, ?_⟩
  · intro i
    fin_cases i <;> exact hV _
  · let p := (MonoidalClosed.pre (simplicialRightConeDiagram.app (D movingBase))).app spaces.{1}
    let x := evalAtVertex j spaces.{1}
    change r ≫ p ≫ x = k ≫ literalBoundedMappingClassifier J hX ≫ x
    rw [← Category.assoc r p x, hR, Category.assoc]

end

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
