module

public import HigherToposTheory.Chapter7.ClassicalEtaleChartedConnectedColimit
import all HigherToposTheory.Chapter7.ClassicalEtaleChartedConnectedColimit

/-! The corrected Postnikov comparison on the actual classical represented-test colimit. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

/-- The corrected comparison uses the same oriented classical refinement colimit
isomorphism as `actualClassicalColimitIsoPostnikov`. Its second factor is the
comparison through the charted original source apex. -/
public def chartedActualClassicalColimitIsoPostnikov (Y : KanCat.{u}) (h : TruncatedTest Y) :
    ULift.{u + 1} (colimit (actualClassicalRepresentedTests X Y)) ≅ boundedPostnikovWeakTest X Y h :=
  (liftTestTypes.mapIso (connectedToActualClassicalColimit X Y)).symm ≪≫
    chartedConnectedEtaleColimitIsoPostnikov X Y h

private theorem chartedActualClassicalColimitIsoPostnikov_connected (Y : KanCat.{u})
    (h : TruncatedTest Y) :
    (liftTestTypes.mapIso (connectedToActualClassicalColimit X Y)).hom ≫
        (chartedActualClassicalColimitIsoPostnikov X Y h).hom =
      (chartedConnectedEtaleColimitIsoPostnikov X Y h).hom := by
  change (liftTestTypes.mapIso (connectedToActualClassicalColimit X Y)).hom ≫
    (liftTestTypes.mapIso (connectedToActualClassicalColimit X Y)).inv ≫ _ = _
  exact Iso.hom_inv_id_assoc _ _

/-- The actual classical leg at the image of an original chart reads as the
charted radial at that chart. -/
private theorem chartedActualClassicalColimitIsoPostnikov_leg (Y : KanCat.{u}) (h : TruncatedTest Y)
    (a : (OriginalIndex X)ᵒᵖ) :
    liftTestTypes.map ((actualClassicalRepresentedTestsRestriction X Y).hom.app a) ≫
        liftTestTypes.map (colimit.ι (actualClassicalRepresentedTests X Y) ((classicalComparison X).op.obj a)) ≫
        (chartedActualClassicalColimitIsoPostnikov X Y h).hom =
      chartedPostnikovRadial X Y h a := by
  rw [← liftTestTypes.map_comp_assoc, ← connectedToActualClassicalColimit_leg, liftTestTypes.map_comp,
    Category.assoc]
  change _ ≫ (liftTestTypes.mapIso (connectedToActualClassicalColimit X Y)).hom ≫ _ = _
  rw [chartedActualClassicalColimitIsoPostnikov_connected, chartedConnectedEtaleColimitIsoPostnikov_leg]

/-- Naturality on the whole actual classical colimit uses the literal coefficient
action and the already checked coefficient square of the oriented refinement functor. -/
public theorem chartedActualClassicalColimitIsoPostnikov_natural {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (hy : TruncatedTest Y) (hz : TruncatedTest Z) :
    liftTestTypes.map (colimMap (actualClassicalTestMap X (kanTestToHomotopy.map f))) ≫
        (chartedActualClassicalColimitIsoPostnikov X Z hz).hom =
      (chartedActualClassicalColimitIsoPostnikov X Y hy).hom ≫ postnikovWeakTestMap X f hy hz := by
  let t := kanTestToHomotopy.map f
  let e (K : KanCat.{u}) := liftTestTypes.mapIso (connectedToActualClassicalColimit X K)
  have hcomp : liftTestTypes.map (colimMap (connectedClassicalTestMap X t)) ≫ (e Z).hom =
      (e Y).hom ≫ liftTestTypes.map (colimMap (actualClassicalTestMap X t)) := by
    change _ ≫ liftTestTypes.map _ = liftTestTypes.map _ ≫ _
    rw [← liftTestTypes.map_comp, ← liftTestTypes.map_comp, connectedToActualClassicalColimit_testMap]
  apply (cancel_epi (e Y).hom).1
  rw [← Category.assoc, ← hcomp, Category.assoc, chartedActualClassicalColimitIsoPostnikov_connected,
    ← Category.assoc, chartedActualClassicalColimitIsoPostnikov_connected]
  exact chartedConnectedEtaleColimitIsoPostnikov_natural X f hy hz

/-- The corrected whole-colimit isomorphism is the original comparison followed
by the change of comparison through the common source apex. -/
private theorem chartedActualClassicalColimitIsoPostnikov_transport (Y : KanCat.{u})
    (h : TruncatedTest Y) :
    (actualClassicalColimitIsoPostnikov X Y h).hom ≫
        (originalPostnikovToSource X Y h ≪≫ (chartedPostnikovToSource X Y h).symm).hom =
      (chartedActualClassicalColimitIsoPostnikov X Y h).hom := by
  let e := liftTestTypes.mapIso (connectedToActualClassicalColimit X Y)
  apply (cancel_epi e.hom).1
  have hold : e.hom ≫ (actualClassicalColimitIsoPostnikov X Y h).hom =
      (connectedEtaleColimitIsoPostnikov X Y h).hom := by
    change e.hom ≫ e.inv ≫ _ = _
    exact Iso.hom_inv_id_assoc _ _
  rw [← Category.assoc, hold, chartedActualClassicalColimitIsoPostnikov_connected]
  apply (isColimitOfPreserves liftTestTypes
    (colimit.isColimit (connectedEtaleRepresentedTests X Y))).hom_ext
  intro a
  change liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a) ≫ _ =
    liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a) ≫ _
  rw [← Category.assoc, chartedConnectedEtaleColimitIsoPostnikov_leg]
  exact chartedPostnikovRadial_transport X Y h a

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
