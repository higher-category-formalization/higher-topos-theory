module

import all HigherToposTheory.Chapter7.ClassicalEtaleChartedActualColimit
import all Examples.ClassicalEtaleRepresentedTests
import all Examples.ClassicalEtalePostnikovNaturality

/-! Boolean coefficient naturality across the original two-copy Čech refinements. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open EtaleSchemeComponents

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Following one of the distinct Čech refinements before applying Boolean negation
gives the same Postnikov value as applying negation and following the other refinement.
The original common refinement witnesses equality of the two stages' test classes. -/
private theorem movingChartedActualClassicalColimit :
    let X := movingBase
    let Y := discreteKan Bool
    let h : TruncatedTest Y := ⟨0, isTruncatedObject_ofKan_discreteKan Bool⟩
    (spacesEdgeOfHom boolFlip).edge ≠ (spacesEdgeOfHom (𝟙 Y)).edge ∧
      ∃ (b : ConnectedAffineSplitEtaleIndex X) (f g : splitActual X b ⟶ movingTarget),
        f ≠ g ∧
        ∃ (w : (OriginalIndex X)),
          let D := actualClassicalRepresentedTests X Y
          let p := classicalArrow X (V := movingClassicalStage) b f
          let q := classicalArrow X (V := movingClassicalStage) b g
          let j := op ((classicalClass X).obj movingClassicalStage)
          let t := actualClassicalTestMap X (kanTestToHomotopy.map boolFlip)
          let e := (chartedActualClassicalColimitIsoPostnikov X Y h).hom
          ∃ (r s : w ⟶ p.left),
            ∀ c : D.obj j,
              D.map (p.hom.op ≫ ((classicalComparison X).map r).op) c =
                D.map (q.hom.op ≫ ((classicalComparison X).map s).op) c ∧
              postnikovWeakTestMap X boolFlip h h
                  (e (ULift.up (colimit.ι D (op ((classicalComparison X).obj p.left)) (D.map p.hom.op c)))) =
                e (ULift.up (colimit.ι D (op ((classicalComparison X).obj q.left))
                  (D.map q.hom.op (t.app j c)))) := by
  let X := movingBase
  let Y := discreteKan Bool
  let h : TruncatedTest Y := ⟨0, isTruncatedObject_ofKan_discreteKan Bool⟩
  let D := actualClassicalRepresentedTests X Y
  let t := actualClassicalTestMap X (kanTestToHomotopy.map boolFlip)
  let e := (chartedActualClassicalColimitIsoPostnikov X Y h).hom
  let j := op ((classicalClass X).obj movingClassicalStage)
  obtain ⟨b, f, g, hne, w, r, s, hw⟩ := movingActualClassicalTests
  refine ⟨boolFlip_edge_ne_id, b, f, g, hne, w, r, s, fun c ↦ ⟨(hw c).1, ?_⟩⟩
  let p := classicalArrow X (V := movingClassicalStage) b f
  let q := classicalArrow X (V := movingClassicalStage) b g
  have hnat := congrArg (liftTestTypes.map (colimit.ι D j) ≫ ·)
    (chartedActualClassicalColimitIsoPostnikov_natural X boolFlip h h)
  rw [← Category.assoc, ← liftTestTypes.map_comp, ι_colimMap, liftTestTypes.map_comp, Category.assoc] at hnat
  let c' : ULift.{1, 0} (D.obj j) := ULift.up c
  have hc := ConcreteCategory.congr_hom hnat c'
  change e (ULift.up (colimit.ι D j (t.app j c))) =
    postnikovWeakTestMap X boolFlip h h (e (ULift.up (colimit.ι D j c))) at hc
  have hp := ConcreteCategory.congr_hom (colimit.w D p.hom.op) c
  have hq := ConcreteCategory.congr_hom (colimit.w D q.hom.op) (t.app j c)
  change colimit.ι D _ (D.map p.hom.op c) = colimit.ι D j c at hp
  change colimit.ι D _ (D.map q.hom.op (t.app j c)) = colimit.ι D j (t.app j c) at hq
  change postnikovWeakTestMap X boolFlip h h
      (e (ULift.up (colimit.ι D _ (D.map p.hom.op c)))) =
    e (ULift.up (colimit.ι D _ (D.map q.hom.op (t.app j c))))
  rw [hp, hq]
  exact hc.symm

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
