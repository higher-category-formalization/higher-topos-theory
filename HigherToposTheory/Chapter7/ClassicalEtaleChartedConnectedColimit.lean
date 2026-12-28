module

public import HigherToposTheory.Chapter7.ClassicalEtalePostnikovNaturality
public import HigherToposTheory.Chapter7.ClassicalEtaleRepresentedTests
import all HigherToposTheory.Chapter7.ClassicalEtaleChartedPostnikovNaturality

/-! The corrected Postnikov comparison on the whole original connected colimit. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

/-- Compare the original connected represented-test colimit to the literal bounded
Postnikov test through the common source apex and the charted comparison. -/
public def chartedConnectedEtaleColimitIsoPostnikov (Y : KanCat.{u}) (h : TruncatedTest Y) :
    ULift.{u + 1} (colimit (connectedEtaleRepresentedTests X Y)) ≅ boundedPostnikovWeakTest X Y h :=
  connectedSourceIso X Y ≪≫ (chartedPostnikovToSource X Y h).symm

private theorem chartedConnectedEtaleColimitIsoPostnikov_leg (Y : KanCat.{u}) (h : TruncatedTest Y)
    (a : (OriginalIndex X)ᵒᵖ) :
    liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a) ≫
        (chartedConnectedEtaleColimitIsoPostnikov X Y h).hom =
      chartedPostnikovRadial X Y h a :=
  rfl

/-- The charted comparison commutes with the literal coefficient action on the
whole connected colimit. -/
public theorem chartedConnectedEtaleColimitIsoPostnikov_natural {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (hy : TruncatedTest Y) (hz : TruncatedTest Z) :
    liftTestTypes.map (colimMap (connectedClassicalTestMap X (kanTestToHomotopy.map f))) ≫
        (chartedConnectedEtaleColimitIsoPostnikov X Z hz).hom =
      (chartedConnectedEtaleColimitIsoPostnikov X Y hy).hom ≫ postnikovWeakTestMap X f hy hz := by
  apply (isColimitOfPreserves liftTestTypes
    (colimit.isColimit (connectedEtaleRepresentedTests X Y))).hom_ext
  intro a
  change liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a) ≫ _ =
    liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a) ≫ _
  rw [← Category.assoc, ← liftTestTypes.map_comp, ι_colimMap, liftTestTypes.map_comp, Category.assoc]
  rw [chartedConnectedEtaleColimitIsoPostnikov_leg, ← Category.assoc, chartedConnectedEtaleColimitIsoPostnikov_leg]
  exact chartedPostnikovRadial_natural X f hy hz a

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
