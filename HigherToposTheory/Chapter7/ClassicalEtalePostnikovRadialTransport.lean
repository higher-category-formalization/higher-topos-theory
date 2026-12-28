module

import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovAnchoredCoefficient
import all HigherToposTheory.Chapter7.ClassicalEtaleChartedBoundedApex
import all HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison

/-! Transport the stipulated radial legs to the coherently chosen original apex comparison. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality HoyoisFullDHI

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (X : Scheme.{u})

private abbrev chartedApex (Y : KanCat.{u}) : ApexComparison X Y :=
  let D := fixedGlobalSectionsSiteData (topology X)
  chartedBoundedSourceApexEdge (topology X) (terminalIsTerminal (C := Site X))
    D.I D.hIcof D.hIw D.dI Y

private theorem chartedApex_isIso (Y : KanCat.{u}) : IsIso (homMk (chartedApex X Y)) :=
  let D := fixedGlobalSectionsSiteData (topology X)
  chartedBoundedSourceApexEdge_isIso (topology X) (terminalIsTerminal (C := Site X))
    D.I D.hIcof D.hIw D.dI Y

private def chartedPostnikovToSource (Y : KanCat.{u}) (h : TruncatedTest Y) :
    boundedPostnikovWeakTest X Y h ≅ liftedSourceApex X Y :=
  letI : IsIso (homMk (chartedApex X Y)) := chartedApex_isIso X Y
  postnikovTestLift X Y h ≪≫ spacesπ₀.mapIso (asIso (homMk (chartedApex X Y)))

private def originalPostnikovToSource (Y : KanCat.{u}) (h : TruncatedTest Y) :
    boundedPostnikovWeakTest X Y h ≅ liftedSourceApex X Y :=
  letI : IsIso (homMk (chosenApex X Y)) :=
    (exists_boundedSourceCone_legComparison Y (chosenBase X Y)
      (exists_boundedSourceComparison Y).choose_spec).choose_spec.1
  postnikovTestLift X Y h ≪≫ spacesπ₀.mapIso (asIso (homMk (chosenApex X Y)))

private def chartedPostnikovRadial [IsLocallyNoetherian X] (Y : KanCat.{u})
    (h : TruncatedTest Y) (a : (OriginalIndex X)ᵒᵖ) :
    ULift.{u + 1} ((connectedEtaleRepresentedTests X Y).obj a) ⟶ boundedPostnikovWeakTest X Y h :=
  liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a) ≫
    (connectedSourceIso X Y).hom ≫ (chartedPostnikovToSource X Y h).inv

private theorem chartedPostnikovRadial_transport [IsLocallyNoetherian X] (Y : KanCat.{u})
    (h : TruncatedTest Y) (a : (OriginalIndex X)ᵒᵖ) :
    connectedPostnikovRadial X Y h a ≫
        (originalPostnikovToSource X Y h ≪≫ (chartedPostnikovToSource X Y h).symm).hom =
      chartedPostnikovRadial X Y h a := by
  unfold chartedPostnikovRadial originalPostnikovToSource
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Functor.mapIso_hom, asIso_hom]
  simpa only [Category.assoc] using congrArg (· ≫ (chartedPostnikovToSource X Y h).inv)
    (connectedPostnikovRadial_readback X Y h a)

private theorem chartedPostnikovRadial_source [IsLocallyNoetherian X] (Y : KanCat.{u})
    (h : TruncatedTest Y) (a : (OriginalIndex X)ᵒᵖ) :
    chartedPostnikovRadial X Y h a ≫ (chartedPostnikovToSource X Y h).hom =
      liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a) ≫ (connectedSourceIso X Y).hom := by
  simp only [chartedPostnikovRadial, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem chartedPostnikovRadial_coefficient [IsLocallyNoetherian X]
    {Y Z : KanCat.{u}} (f : Y ⟶ Z) (hy : TruncatedTest Y) (hz : TruncatedTest Z)
    (hn : liftedEvalApexMap X f ≫ πEdge (chartedApex X Z) =
      πEdge (chartedApex X Y) ≫ sourceApexMap X f) (a : (OriginalIndex X)ᵒᵖ) :
    liftTestTypes.map ((connectedClassicalTestMap X (kanTestToHomotopy.map f)).app a) ≫
        chartedPostnikovRadial X Z hz a =
      chartedPostnikovRadial X Y hy a ≫ postnikovWeakTestMap X f hy hz := by
  have h : postnikovWeakTestMap X f hy hz ≫ (chartedPostnikovToSource X Z hz).hom =
      (chartedPostnikovToSource X Y hy).hom ≫ sourceApexMap X f := by
    simp only [chartedPostnikovToSource, Iso.trans_hom, Functor.mapIso_hom, asIso_hom]
    rw [← Category.assoc, postnikovTestLift_coefficient, Category.assoc, hn, Category.assoc]
  apply (cancel_mono (chartedPostnikovToSource X Z hz).hom).1
  rw [Category.assoc, chartedPostnikovRadial_source, Category.assoc, h,
    ← Category.assoc (chartedPostnikovRadial X Y hy a), chartedPostnikovRadial_source]
  exact connectedSourceIso_coefficient X f a

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
