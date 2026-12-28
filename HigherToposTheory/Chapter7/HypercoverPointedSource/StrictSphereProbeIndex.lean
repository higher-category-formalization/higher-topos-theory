module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedSphereProbeColimit
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter7.CohomologyProductFunctoriality

/-! The strict marked ordinary index of the compact sphere probe. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.HoyoisEquivalenceRecognition
open CohomologyProductFunctoriality

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))

private abbrev strictSphereProbeIndex :
    (MarkedSource a)ᵒᵖ ⥤ (liftedMarkedSlice a).HomotopyCategory :=
  AsSmall.up ⋙ toNerveHomotopyCategory (AsSmall.{u+1} (MarkedSource a)ᵒᵖ) ⋙
    mapHomotopyCategory (OrdinaryNerveAdjunction.asSmallNerveIso (MarkedSource a)ᵒᵖ).inv ⋙
    homotopyCategoryULiftUp.{u+2} (nerve (MarkedSource a)ᵒᵖ) ⋙
    strictMarkedComponentFunctor a ⋙ homotopyCategoryULiftUp.{u+3} (coherentMarkedSlice a)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
