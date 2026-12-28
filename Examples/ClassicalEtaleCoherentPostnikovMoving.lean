module

import all HigherToposTheory.Chapter7.ClassicalEtaleCoherentPostnikovCone
import all Examples.ClassicalEtaleChartedColimitMoving
import all Examples.ClassicalEtalePostnikovNaturality
import all Examples.SmallEtaleHypercompleteShape

/-! The coherent bounded coefficient edge on the two original Čech refinements. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open EtaleSchemeComponents ToposShape

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev booleanTruncated : TruncatedTest (discreteKan Bool) :=
  ⟨0, isTruncatedObject_ofKan_discreteKan Bool⟩

private abbrev booleanCoefficient := Examples.SmallEtaleHypercompleteShape.boolTruncatedTest

private theorem booleanCoefficient_edge_val :
    (SSet.yonedaEquiv booleanCoefficient).val = (spacesEdgeOfHom boolFlip).edge := by
  have h := congrArg SSet.yonedaEquiv Examples.SmallEtaleHypercompleteShape.boolTruncatedTest_ι
  rw [SSet.yonedaEquiv_comp] at h
  exact h.trans (Equiv.apply_symm_apply _ _)

/-- The edge in the existing coherent Boolean diagram, with its displayed
endpoints regarded as the original truncated Kan test. -/
private def booleanCoefficientEdge :
    FinitePostnikovTests.{0}.Edge (testVertex (discreteKan Bool) booleanTruncated)
      (testVertex (discreteKan Bool) booleanTruncated) where
  edge := SSet.yonedaEquiv booleanCoefficient
  src_eq := Subtype.ext (by
    change spaces.map (SimplexCategory.δ (n := 0) 1).op (SSet.yonedaEquiv booleanCoefficient).val = _
    rw [booleanCoefficient_edge_val]
    exact (spacesEdgeOfHom boolFlip).src_eq)
  tgt_eq := Subtype.ext (by
    change spaces.map (SimplexCategory.δ (n := 0) 0).op (SSet.yonedaEquiv booleanCoefficient).val = _
    rw [booleanCoefficient_edge_val]
    exact (spacesEdgeOfHom boolFlip).tgt_eq)

private abbrev booleanCoherentWeakMap :=
  liftTestTypes.map (spacesπ₀.map (homMk (booleanCoefficientEdge.map (coherentPostnikovTests movingBase))))

private theorem booleanCoherentWeakMap_eq :
    booleanCoherentWeakMap = postnikovWeakTestMap movingBase boolFlip booleanTruncated booleanTruncated :=
  coherentPostnikovTests_weakMap movingBase boolFlip _ _ booleanCoefficientEdge
    (Edge.ext booleanCoefficient_edge_val)

/-- The two different original Čech refinements give compatible values after
taking components of the coherent Postnikov apex on Boolean negation. -/
private theorem movingCoherentPostnikovRadial :
    let X := movingBase
    let Y := discreteKan Bool
    let P := boundedShapeProtruncation X
    let p := coherentPostnikovConeOn X booleanCoefficient
    let q := oppositeCoconeDiagram (boundedRepresentedConeOn X booleanCoefficient)
    booleanCoefficient ≫ (finitelyTruncatedObjects spaces.{0}).ι ≠
        SSet.yonedaEquiv.symm (spacesEdgeOfHom (𝟙 Y)).edge ∧
      IsLimitDiagram p ∧ IsLimitDiagram q ∧
      p.app (op ⦋0⦌) (simplicialLeftConeVertex P.index) =
        q.app (op ⦋0⦌) (simplicialLeftConeVertex _) ∧
      ∃ (b : ConnectedAffineSplitEtaleIndex X) (f g : splitActual X b ⟶ movingTarget),
        f ≠ g ∧ ∃ (w : OriginalIndex X),
          let D := actualClassicalRepresentedTests X Y
          let l := classicalArrow X (V := movingClassicalStage) b f
          let r := classicalArrow X (V := movingClassicalStage) b g
          let j := op ((classicalClass X).obj movingClassicalStage)
          let t := actualClassicalTestMap X (kanTestToHomotopy.map boolFlip)
          let e := (chartedActualClassicalColimitIsoPostnikov X Y booleanTruncated).hom
          ∃ (s₁ s₂ : w ⟶ l.left),
            ∀ c : D.obj j,
              D.map (l.hom.op ≫ ((classicalComparison X).map s₁).op) c =
                D.map (r.hom.op ≫ ((classicalComparison X).map s₂).op) c ∧
              booleanCoherentWeakMap
                  (e (ULift.up (colimit.ι D (op ((classicalComparison X).obj l.left)) (D.map l.hom.op c)))) =
                e (ULift.up (colimit.ι D (op ((classicalComparison X).obj r.left))
                  (D.map r.hom.op (t.app j c)))) := by
  dsimp only
  obtain ⟨hp, hq, hapex⟩ := coherentPostnikovConeOn_comparison movingBase booleanCoefficient
  refine ⟨Examples.SmallEtaleHypercompleteShape.movingBoundedPostnikovPresentation.1, hp, hq, hapex, ?_⟩
  rw [booleanCoherentWeakMap_eq]
  exact movingChartedActualClassicalColimit.2

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
