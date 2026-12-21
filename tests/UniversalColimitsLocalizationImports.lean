import HigherToposTheory.Chapter6.UniversalColimitsLocalization

#check HigherToposTheory.IsQuasicategoryLeftAdjoint.hasUniversalColimits_of_leftExact
#check HigherToposTheory.IsLocalizationFunctor.hasUniversalColimits_of_leftExact
#check HigherToposTheory.exists_cartesianTransformation_joinInterval
#check HigherToposTheory.apexEquivalence_of_colimitCones
#check HigherToposTheory.colimitCones_iff_of_apexEquivalence

open CategoryTheory SSet HigherToposTheory

#check IsQuasicategoryLeftAdjoint.hasUniversalColimitsOfShape_of_leftExact
#check IsQuasicategoryLeftAdjoint.hasUniversalColimits_smallShapes_of_leftExact
#check IsLocalizationFunctor.hasUniversalColimits_smallShapes_of_leftExact
#check AdjunctionUnitTransformation.isColimitDiagram_comp_opCounit_iff

example {X Y : SSet.{1}} [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y}
    (hLoc : IsLocalizationFunctor L) (hL : IsLeftExact L)
    (hColim : ∀ (K : SSet.{1}) [FunctorToTypes.Small.{0} K] (d : K ⟶ X),
      ∃ c, IsInfinityColimit d c)
    (hUniv : ∀ (K : SSet.{1}) [FunctorToTypes.Small.{0} K], HasUniversalColimitsOfShape K X)
    (K : SSet.{1}) [FunctorToTypes.Small.{0} K] :
    HasUniversalColimitsOfShape K Y :=
  hLoc.hasUniversalColimits_smallShapes_of_leftExact hL hColim hUniv K
