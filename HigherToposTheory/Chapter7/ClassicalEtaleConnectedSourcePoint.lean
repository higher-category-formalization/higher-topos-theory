module

import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovAnchoredCoefficient
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedZeroTensorSource
import all HigherToposTheory.Chapter7.EtaleClassicalRepresentedTests
import all HigherToposTheory.Chapter7.EtaleClassicalPostnikovTests

/-! Read the connected represented-test augmentation at a strict scheme chart. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories.SimplicialComponents (of)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open EtaleSchemeComponents HypercoverIndex HoyoisEquivalenceRecognition HoyoisDegreeZero HypercoverZeroTensor

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

private theorem connectedSourceIso_mk (Y : KanCat.{u})
    (a : ConnectedAffineSplitEtaleIndex X) (g : colimit a.obj.obj.left ⟶ Y.obj) :
    let j := op ((strictToRefinementClass X).obj a)
    let c := connectedEtaleZeroClass X Y a g
    let v := (colimConstAdj (J := (Site X)ᵒᵖ)).homEquiv _ _ g
    (sourceApexIso X Y).hom ((connectedSourceIso X Y).hom
        (ULift.up (colimit.ι (connectedEtaleRepresentedTests X Y) j
          ((connectedEtaleRepresentedTestsIso X Y).hom.app j c)))) =
      spacesπ₀.map (homMk (originalComponentLeg Y a.obj))
        (π₀.mk (originalComparisonStagePoint Y a.obj v)) := by
  dsimp only
  let j := op ((strictToRefinementClass X).obj a)
  let c := connectedEtaleZeroClass X Y a g
  let v := (colimConstAdj (J := (Site X)ᵒᵖ)).homEquiv _ _ g
  let z := ULift.up (colimit.ι (connectedEtaleRepresentedTests X Y) j
    ((connectedEtaleRepresentedTestsIso X Y).hom.app j c))
  have h := ConcreteCategory.congr_hom (connectedEtaleClassicalColimitIso_leg X Y j) c
  change ((connectedSourceIso X Y).hom ≫ (sourceApexIso X Y).hom) z = _
  simp only [connectedSourceIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, types_comp_apply, Functor.mapIso_hom]
  change (liftedZeroTensorSourceIso Y).hom (ULift.up ((connectedEtaleClassicalColimitIso X Y).hom
    (colimit.ι (connectedEtaleRepresentedTests X Y) j
      ((connectedEtaleRepresentedTestsIso X Y).hom.app j c)))) = _
  rw [show (connectedEtaleClassicalColimitIso X Y).hom
    (colimit.ι (connectedEtaleRepresentedTests X Y) j ((connectedEtaleRepresentedTestsIso X Y).hom.app j c)) = _ from h]
  change (liftedZeroTensorSourceIso (J := topology X) (X := ⊤_ (Site X)) Y).hom
      (ULift.up (colimit.ι (zeroDiagram (ObjectClass.split (topology X) (⊤_ (Site X)))
        (originalCoefficient Y.obj)) (op (of.{u} a.obj)) (zeroRepresentative X Y a.obj g))) = _
  rw [liftedZeroTensorSourceIso_stage]
  change (fullSourceComponents Y).legs.app _
    ((liftedZeroTensorDiagramIso Y).hom.app (op (of.{u} a.obj))
      (ULift.up (zeroTensorClass (presheafTensorFst a.obj.obj.left Δ[0] ≫ v)))) = _
  rw [← zeroCotensorClassesEquiv_mk v]
  simp only [liftedZeroTensorDiagramIso, Iso.trans_hom, NatTrans.comp_app, types_comp_apply]
  change (fullSourceComponents Y).legs.app _ ((liftedMappingComponentsIso (originalCoefficient Y.obj)).hom.app (op (of.{u} a.obj))
    (ULift.up (coherentComponentStageChart (originalCoefficient Y.obj) a.obj
      ((zeroCotensorClassesEquiv _ _).symm ((zeroCotensorClassesEquiv _ _) (π₀.mk
        (simplicialPresheafMappingVertexEquiv _ _ v))))))) = _
  rw [Equiv.symm_apply_apply]
  exact liftedStageCocone_mk Y a.obj v

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
