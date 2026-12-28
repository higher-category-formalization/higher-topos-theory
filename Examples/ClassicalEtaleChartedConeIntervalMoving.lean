module

import all HigherToposTheory.Chapter7.ClassicalEtaleChartedConeInterval
import all HigherToposTheory.Chapter7.ClassicalEtaleChartedConeIntervalLegs
import all HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison
import all Examples.ClassicalEtaleCoherentPostnikovMoving
import all Examples.ClassicalEtalePostnikovNaturality

/-! The original bounded colimit cones on the Boolean coefficient interval over Spec ℤ. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality HoyoisFullDHI HypercoverInitiality

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Boolean negation compares both actual colimit cones and preserves their
specified charted base restrictions at both ends of the coefficient interval. -/
private theorem movingChartedBoundedConeInterval :
    let X := movingBase
    let J := topology X
    let hX := terminalIsTerminal (C := Site X)
    let D := fixedGlobalSectionsSiteData J
    let Y := discreteKan Bool
    let q := chartedLiftedEvaluationInterval J (X := ⊤_ (Site X)) boolFlip
    let r := chartedBoundedSourceInterval J (X := ⊤_ (Site X)) boolFlip
    let p := boundedIntervalBase J (X := ⊤_ (Site X))
    let e := chartedBoundedBaseEdge J hX D.I D.hIcof D.hIw D.dI Y
    (spacesEdgeOfHom boolFlip).edge ≠ (spacesEdgeOfHom (𝟙 Y)).edge ∧
      (∀ i : Fin 2,
        (functionSpaceVertexEquiv _ _).symm (q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
          liftedOriginalEvaluationCone J (⊤_ (Site X)) Y ∧
        (functionSpaceVertexEquiv _ _).symm (r.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
          boundedSourceCone J (⊤_ (Site X)) Y) ∧
      ∃ t : Edge (functionSpaceVertexEquiv _ _ q) (functionSpaceVertexEquiv _ _ r),
        IsIso (homMk t) ∧ ((t.map (arrowEndpoint _ 0)).map p).edge = e.edge ∧
          ((t.map (arrowEndpoint _ 1)).map p).edge = e.edge := by
  dsimp only
  let J := topology movingBase
  let hX := terminalIsTerminal (C := Site movingBase)
  let D := fixedGlobalSectionsSiteData J
  refine ⟨boolFlip_edge_ne_id, ?_, exists_chartedBoundedConeInterval J hX D.I D.hIcof D.hIw D.dI boolFlip⟩
  intro i
  constructor
  · change (functionSpaceVertexEquiv _ _).symm
      ((coefficientInterval _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) = _
    rw [coefficientInterval_vertex]
    fin_cases i <;> rfl
  · change (functionSpaceVertexEquiv _ _).symm
      ((coefficientInterval _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) = _
    rw [coefficientInterval_vertex]
    fin_cases i <;> rfl

section

open EtaleSchemeComponents

universe u

set_option backward.isDefEq.respectTransparency false

private abbrev intervalSourceTransport (X : Scheme.{u}) (Y : KanCat.{u}) (h : TruncatedTest Y)
    (v : ApexComparison X Y) :=
  (postnikovTestLift X Y h).hom ≫ πEdge v

/-- Recover the original connected scheme-component radial at a comparison
endpoint having the charted action on components. -/
private theorem connectedRadial_intervalSource (X : Scheme.{u}) [IsLocallyNoetherian X]
    (Y : KanCat.{u}) (h : TruncatedTest Y) (v : ApexComparison X Y)
    (hv : πEdge v = πEdge (chartedApex X Y)) (a : (OriginalIndex X)ᵒᵖ) :
    chartedPostnikovRadial X Y h a ≫ intervalSourceTransport X Y h v =
      liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a) ≫ (connectedSourceIso X Y).hom := by
  change chartedPostnikovRadial X Y h a ≫ (postnikovTestLift X Y h).hom ≫ πEdge v = _
  rw [hv]
  exact chartedPostnikovRadial_source X Y h a

set_option maxHeartbeats 800000 in
/-- Boolean negation acts through the actual interval comparison on the two
distinct original Čech refinements and their original common refinement. -/
private theorem movingChartedConeInterval :
    let X := movingBase
    let Y := discreteKan Bool
    let h := booleanTruncated
    (spacesEdgeOfHom boolFlip).edge ≠ (spacesEdgeOfHom (𝟙 Y)).edge ∧
      ∃ t : ChartedConeIntervalEdge X boolFlip, IsIso (homMk t) ∧
        ∃ (b : ConnectedAffineSplitEtaleIndex X) (f g : splitActual X b ⟶ movingTarget),
          f ≠ g ∧ ∃ (w : OriginalIndex X),
            let a := op ((strictToRefinementClass X).obj b)
            let q := intervalSourceTransport X Y h (chartedIntervalApexRight X (f := boolFlip) t)
            let D := actualClassicalRepresentedTests X Y
            let l := classicalArrow X (V := movingClassicalStage) b f
            let r := classicalArrow X (V := movingClassicalStage) b g
            let j := op ((classicalClass X).obj movingClassicalStage)
            let β := actualClassicalTestMap X (kanTestToHomotopy.map boolFlip)
            let e := (chartedActualClassicalColimitIsoPostnikov X Y h).hom
            ∃ (s₁ s₂ : w ⟶ l.left),
              chartedPostnikovRadial X Y h a ≫ q =
                liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a) ≫
                  (connectedSourceIso X Y).hom ∧
              ∀ c : D.obj j,
                D.map (l.hom.op ≫ ((classicalComparison X).map s₁).op) c =
                  D.map (r.hom.op ≫ ((classicalComparison X).map s₂).op) c ∧
                q (booleanCoherentWeakMap
                    (e (ULift.up (colimit.ι D (op ((classicalComparison X).obj l.left)) (D.map l.hom.op c))))) =
                  q (e (ULift.up (colimit.ι D (op ((classicalComparison X).obj r.left))
                    (D.map r.hom.op (β.app j c))))) := by
  dsimp only
  obtain ⟨t, ht, hL, hR⟩ := exists_chartedConeInterval_readsLegs movingBase boolFlip
  obtain ⟨_, _, _, _, b, f, g, hfg, w, s₁, s₂, hmove⟩ := movingCoherentPostnikovRadial
  have hcomp := (chartedIntervalApex_components movingBase (f := boolFlip) t hL hR).2
  let q := intervalSourceTransport movingBase (discreteKan Bool) booleanTruncated
    (chartedIntervalApexRight movingBase (f := boolFlip) t)
  refine ⟨boolFlip_edge_ne_id, t, ht, b, f, g, hfg, w, s₁, s₂, ?_, ?_⟩
  · exact connectedRadial_intervalSource movingBase _ _ _ hcomp _
  · intro c
    exact ⟨(hmove c).1, congrArg (fun x ↦ q x) (hmove c).2⟩

end

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
