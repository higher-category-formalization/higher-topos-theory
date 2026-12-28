module

import all HigherToposTheory.Chapter7.ClassicalEtaleBoundedSourceApexAction
import all HigherToposTheory.Chapter7.ClassicalEtaleConnectedSourcePoint
import all HigherToposTheory.Chapter7.ClassicalEtaleConnectedCoefficientClass

/-! The bounded source coefficient map is the actual scheme-component action. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open EtaleSchemeComponents HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality
  HoyoisDegreeZero

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

private theorem sourceApexMap_full {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    sourceApexMap X f ≫ (sourceApexIso X Z).hom =
      (sourceApexIso X Y).hom ≫
        spacesπ₀.map (fullSourceApexCoefficient (topology X) (⊤_ (Site X)) f) := by
  apply (cancel_epi (connectedSourceIso X Y).hom).1
  apply (isColimitOfPreserves liftTestTypes (colimit.isColimit (connectedEtaleRepresentedTests X Y))).hom_ext
  intro a
  change liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a) ≫ _ =
    liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a) ≫ _
  rw [← Category.assoc, ← Category.assoc]
  rw [← Category.assoc, Category.assoc (liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a)),
    ← connectedSourceIso_coefficient X f a]
  apply ConcreteCategory.hom_ext
  rintro ⟨c⟩
  let b : ConnectedAffineSplitEtaleIndex X := ⟨a.unop.obj, a.unop.property⟩
  let j := op ((strictToRefinementClass X).obj b)
  change (connectedEtaleRepresentedTests X Y).obj j at c
  let I := connectedEtaleRepresentedTestsIso X Y
  obtain ⟨g, hg⟩ := zeroRepresentative_surjective X Y b.obj (I.inv.app j c)
  have hc : I.hom.app j (connectedEtaleZeroClass X Y b g) = c := by
    change I.hom.app j (zeroRepresentative X Y b.obj g) = c
    rw [hg, Iso.inv_hom_id_app_apply]
  rw [← hc]
  change (sourceApexIso X Z).hom ((connectedSourceIso X Z).hom
      (ULift.up (colimit.ι (connectedEtaleRepresentedTests X Z) j
        ((connectedClassicalTestMap X (kanTestToHomotopy.map f)).app j
          (I.hom.app j (connectedEtaleZeroClass X Y b g)))))) =
    spacesπ₀.map (fullSourceApexCoefficient (topology X) (⊤_ (Site X)) f)
      ((sourceApexIso X Y).hom ((connectedSourceIso X Y).hom
        (ULift.up (colimit.ι (connectedEtaleRepresentedTests X Y) j
          (I.hom.app j (connectedEtaleZeroClass X Y b g))))))
  rw [connectedClassicalTestMap_zeroClass, connectedSourceIso_mk, connectedSourceIso_mk,
    connectedZeroClass_adjunct_post]
  have hleg := congrArg spacesπ₀.map (fullSourceApexCoefficient_leg (topology X) (⊤_ (Site X)) f b.obj)
  simp only [Functor.map_comp] at hleg
  rw [← types_comp_apply, hleg, types_comp_apply, strictStageCoefficient_onClass]

private theorem chartedSourceApexMap_eq {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    let J := topology X
    let A := HypercoverIndex.ObjectClass.split J (⊤_ (Site X))
    letI : (BoundedMappingIndex J (⊤_ (Site X))).Quasicategory :=
      (quasicategory_ulift_iff _).2 (smallBoundedIndex_op_filtered A).1
    letI : (D X).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
    apexComponentsMap (T := D X) (boundedSourceCone_isColimit
      (J := J) (X := ⊤_ (Site X)) Y) (chartedSourceCoefficient J f) =
      sourceApexMap X f := by
  dsimp only
  apply (cancel_mono (sourceApexIso X Z).hom).1
  exact (chartedSourceApexMap_full X f).trans (sourceApexMap_full X f).symm

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
