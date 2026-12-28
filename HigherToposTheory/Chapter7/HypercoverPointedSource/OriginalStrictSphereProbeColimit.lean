module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedSphereProbeColimit
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictSphereProbeIndex
import all HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
import all HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedSourceFinality
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.ActualPointedSourceCone
import all HigherToposTheory.Chapter5.CoherentPointedReindexing
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter7.CohomologyProductFunctoriality

/-! The compact sphere components on the actual source still form a
colimit after restriction to the ordinary original strict marked arrows. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex CohomologyProductFunctoriality HoyoisLocalizedComparison

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 175000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : Index (ObjectClass.split J X)) (v : a.obj.left ⟶ constantCoefficient K.obj)

private theorem strictSphereProbeIndex_final : (strictSphereProbeIndex a).Final := by
  let : (AsSmall.up : (MarkedSource a)ᵒᵖ ⥤ AsSmall.{u+1} (MarkedSource a)ᵒᵖ).IsEquivalence :=
    AsSmall.equiv.isEquivalence_functor
  let : (toNerveHomotopyCategory (AsSmall.{u+1} (MarkedSource a)ᵒᵖ)).IsEquivalence :=
    isEquivalence_toNerveHomotopyCategory _
  let : (mapHomotopyCategory (OrdinaryNerveAdjunction.asSmallNerveIso (MarkedSource a)ᵒᵖ).inv).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _).isEquivalence_mapHomotopyCategory
  let : (homotopyCategoryULiftUp.{u+2} (nerve (MarkedSource a)ᵒᵖ)).IsEquivalence :=
    (homotopyCategoryULiftEquivalence _).isEquivalence_inverse
  let : (homotopyCategoryULiftUp.{u+3} (coherentMarkedSlice a)).IsEquivalence :=
    (homotopyCategoryULiftEquivalence _).isEquivalence_inverse
  let : (strictMarkedComponentFunctor a).Final := originalStrictMarkedComponentFunctor_final a
  unfold strictSphereProbeIndex
  apply Functor.final_equivalence_comp

private abbrev strictSphereProbeComponentsCocone
    (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) (n : ℕ) :=
  (spaceComponentsCocone (K := liftedMarkedSlice a) (markedSphereProbeCone K a v l n)).whisker
    (strictSphereProbeIndex a)

/-- Compact pointed sphere components give a colimit over the actual
original ordinary strict marked index. -/
def isColimit_strictSphereProbeComponents
    (l : CoherentPointedReindexing.Lift (actualSourceCoconeBasepoint K a v)) (n : ℕ) :
    IsColimit (strictSphereProbeComponentsCocone K a v l n) := by
  let : (strictSphereProbeIndex a).Final := strictSphereProbeIndex_final a
  exact (Functor.Final.isColimitWhiskerEquiv (strictSphereProbeIndex a) _).symm
    (isColimit_markedSphereProbeComponents K a v l n)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
