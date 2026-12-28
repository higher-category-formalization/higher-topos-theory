module

import all HigherToposTheory.Chapter7.ClassicalEtaleJointCoefficientComparison
import all HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison
import all Examples.BoundedConnectedAffineMappingCone
import all Examples.BoundedConnectedAffineHypercoverRestriction
import all Examples.ConnectedAffineEtaleBasis

/-! The coherent comparison on Boolean negation at a literal proper-open joint stage. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality HoyoisFullDHI SliceClassification
open Examples.ConnectedAffineEtaleBasis Examples.BoundedConnectedAffineHypercoverRestriction
open Examples.BoundedConnectedAffineMappingCone

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev properOpenBase : Scheme := Examples.ConnectedAffineEtaleBasis.base

local instance : IsLocallyNoetherian properOpenBase :=
  inferInstanceAs (IsLocallyNoetherian (Spec (.of ℤ)))

/-- Both vertices of Boolean negation retain the original evaluated and source
apices and radial simplices at a jointly qualified proper-open stage. -/
private theorem movingJointCoefficient :
    let J := topology properOpenBase
    let x := ⊤_ (Site properOpenBase)
    let W := discreteKan Bool
    let B := jointUL.{0}.obj (Δ[1] : SSet.{1})
    let k := jointUL.{0}.map coefficient
    let q := (k ≫ liftedEvaluationFamily J x) ≫ jointConePre properOpenBase
    let D := fixedGlobalSectionsSiteData J
    let E := homotopyPrecomp k (coefficientClassifierComparison J
      (terminalIsTerminal (C := Site properOpenBase)) D.I D.hIcof D.hIw D.dI)
    ∃ (r : B ⟶ (ihom (simplicialRightCone (liftedJointIndex properOpenBase))).obj spaces.{1})
      (a : (liftedJointIndex properOpenBase) _⦋0⦌)
      (t : Edge (functionSpaceVertexEquiv _ _ q) (functionSpaceVertexEquiv _ _ r)),
      IsIso (homMk t) ∧
      ((ihom B).map (coneProjection (liftedJointIndex properOpenBase))).app (op ⦋1⦌) t.edge =
        ((ihom B).map (jointBasePre properOpenBase)).app (op ⦋1⦌) (natTransEdge E).edge ∧
      ∀ i : Fin 2,
        let v : B _⦋0⦌ := ULift.up (stdSimplex.obj₀Equiv.symm i)
        let qe := (functionSpaceVertexEquiv _ _).symm (q.app (op ⦋0⦌) v)
        let rs := (functionSpaceVertexEquiv _ _).symm (r.app (op ⦋0⦌) v)
        let j := (jointLiftedInclusion properOpenBase).app (op ⦋0⦌) a
        IsColimitDiagram qe ∧ IsColimitDiagram rs ∧
          colimitConeApex qe = colimitConeApex (liftedOriginalEvaluationCone J x W) ∧
          colimitConeApex rs = colimitConeApex (boundedSourceCone J x W) ∧
          (colimitConeLeg qe a).edge = (colimitConeLeg (liftedOriginalEvaluationCone J x W) j).edge ∧
          (colimitConeLeg rs a).edge = (colimitConeLeg (boundedSourceCone J x W) j).edge := by
  dsimp only
  let D := fixedGlobalSectionsSiteData (topology properOpenBase)
  let k := jointUL.{0}.map coefficient
  obtain ⟨r, _, hv, hc, t, ht, hp⟩ :=
    exists_jointCoefficientConeComparison properOpenBase D.I D.hIcof D.hIw D.dI k
  obtain ⟨e, _, _, _, _, _, hs, _⟩ := properOpenIncoming
  let v := SSet.yonedaEquiv ((stdSimplex.δ (1 : Fin 2) ≫ e) ≫ (boundedEtaleFullIndex properOpenBase).ι)
  let a : (liftedJointIndex properOpenBase) _⦋0⦌ :=
    ULift.up (opObjEquiv.symm ⟨v, (mem_fullSubcategory_obj_zero _ _).2 hs⟩)
  refine ⟨r, a, t, ht, hp, fun i ↦ ?_⟩
  let b : (jointUL.{0}.obj (Δ[1] : SSet.{1})) _⦋0⦌ :=
    ULift.up (stdSimplex.obj₀Equiv.symm i)
  have hb : k.app (op ⦋0⦌) b = ULift.up (spaces.ofKan (discreteKan Bool)) := by
    change ULift.up ((SSet.yonedaEquiv.symm (spacesEdgeOfHom flip).edge).app
      (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) = _
    rw [edge_app]
    fin_cases i <;> rfl
  obtain ⟨he, hr⟩ := hv b (discreteKan Bool) hb
  refine ⟨(hc b).1, (hc b).2, ?_, ?_, ?_, ?_⟩
  · exact (congrArg colimitConeApex he).trans (jointCone_apex properOpenBase _)
  · exact (congrArg colimitConeApex hr).trans (jointCone_apex properOpenBase _)
  · exact (congrArg (fun q ↦ (colimitConeLeg q a).edge) he).trans (jointCone_leg properOpenBase _ a)
  · exact (congrArg (fun q ↦ (colimitConeLeg q a).edge) hr).trans (jointCone_leg properOpenBase _ a)

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
