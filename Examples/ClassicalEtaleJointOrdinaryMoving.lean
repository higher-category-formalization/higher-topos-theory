module

import all HigherToposTheory.Chapter7.ClassicalEtaleJointOrdinaryFamily
import all Examples.ClassicalEtaleChartedConeIntervalMoving

/-! Boolean negation on the joint source carries the first original Čech
representative to the second representative with negated coefficient. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open EtaleSchemeComponents HoyoisTestSpaceNaturality

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem movingJointOrdinaryRadial :
    let X := movingBase
    let Y := discreteKan Bool
    let i := jointLiftedInclusion X
    let C := restrictedCone X i Y
    let e := (classicalRestrictedIso X i Y).hom
    (spacesEdgeOfHom boolFlip).edge ≠ (spacesEdgeOfHom (𝟙 Y)).edge ∧
    ∃ (R : jointUL.{0}.obj spaces.{0} ⟶ (ihom (simplicialRightCone (liftedJointIndex X))).obj spaces.{1})
      (H : SSet.Homotopy C C), coefficientInterval H = liftedStrictCoefficient boolFlip ≫ R ∧
      ∃ (b : ConnectedAffineSplitEtaleIndex X) (f g : splitActual X b ⟶ movingTarget),
        f ≠ g ∧ ∃ (w : OriginalIndex X),
          let a := op ((strictToRefinementClass X).obj b)
          let D := actualClassicalRepresentedTests X Y
          let p := classicalArrow X (V := movingClassicalStage) b f
          let q := classicalArrow X (V := movingClassicalStage) b g
          let j := op ((classicalClass X).obj movingClassicalStage)
          let t := actualClassicalTestMap X (kanTestToHomotopy.map boolFlip)
          ∃ (r s : w ⟶ p.left),
            liftTestTypes.map ((actualClassicalRepresentedTestsRestriction X Y).hom.app a) ≫
                liftTestTypes.map (colimit.ι D ((classicalComparison X).op.obj a)) ≫
                e ≫ (restrictedSourceIso X i Y).hom =
              chartedPostnikovRadial X Y booleanTruncated a ≫ (chartedPostnikovToSource X Y booleanTruncated).hom ∧
            ∀ c : D.obj j,
              D.map (p.hom.op ≫ ((classicalComparison X).map r).op) c =
                D.map (q.hom.op ≫ ((classicalComparison X).map s).op) c ∧
              spacesπ₀.map (coneCoefficientAtApex H)
                  (e (ULift.up (colimit.ι D (op ((classicalComparison X).obj p.left)) (D.map p.hom.op c)))) =
                e (ULift.up (colimit.ι D (op ((classicalComparison X).obj q.left))
                  (D.map q.hom.op (t.app j c)))) := by
  let X := movingBase
  let Y := discreteKan Bool
  let i := jointLiftedInclusion X
  obtain ⟨R, _, _, hR⟩ := jointOrdinaryFamily X
  obtain ⟨H, hH, hnat⟩ := hR boolFlip
  obtain ⟨hne, _, _, b, f, g, hfg, w, r, s, _, hw⟩ := movingChartedConeInterval
  refine ⟨hne, R, H, hH, b, f, g, hfg, w, r, s, classicalRestrictedIso_leg X i Y booleanTruncated _,
    fun c ↦ ⟨(hw c).1, ?_⟩⟩
  let D := actualClassicalRepresentedTests X Y
  let p := classicalArrow X (V := movingClassicalStage) b f
  let q := classicalArrow X (V := movingClassicalStage) b g
  let j := op ((classicalClass X).obj movingClassicalStage)
  let t := actualClassicalTestMap X (kanTestToHomotopy.map boolFlip)
  let e := (classicalRestrictedIso X i Y).hom
  have hc := congrArg (liftTestTypes.map (colimit.ι D j) ≫ ·) hnat
  rw [← Category.assoc, ← liftTestTypes.map_comp, ι_colimMap, liftTestTypes.map_comp, Category.assoc] at hc
  let c₀ : ULift.{1, 0} (D.obj j) := ULift.up c
  have he := ConcreteCategory.congr_hom hc c₀
  change e (ULift.up (colimit.ι D j (t.app j c))) =
    spacesπ₀.map (coneCoefficientAtApex H) (e (ULift.up (colimit.ι D j c))) at he
  have hp := ConcreteCategory.congr_hom (colimit.w D p.hom.op) c
  have hq := ConcreteCategory.congr_hom (colimit.w D q.hom.op) (t.app j c)
  change colimit.ι D _ (D.map p.hom.op c) = colimit.ι D j c at hp
  change colimit.ι D _ (D.map q.hom.op (t.app j c)) = colimit.ι D j (t.app j c) at hq
  change spacesπ₀.map (coneCoefficientAtApex H)
      (e (ULift.up (colimit.ι D _ (D.map p.hom.op c)))) =
    e (ULift.up (colimit.ι D _ (D.map q.hom.op (t.app j c))))
  rw [hp, hq]
  exact he.symm

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
