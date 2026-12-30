module

import HigherToposTheory.Chapter6.LTopSheafRestrictionAndLegs
import HigherToposTheory.Chapter7.InfinityToposPoints

/-! HTT 6.3.5.21 applied to the ∞-topos of spaces. -/

open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.LTopSheafSlicePullbackCharts

universe u

example :
    PresheafAmbient.PreservesSmallColimits.{u + 1}
      (lTopSheafRestriction.{u} isInfinityTopos_spaces.{u}) ∧
    HigherToposTheory.IsLeftExact (lTopSheafRestriction.{u} isInfinityTopos_spaces.{u}) :=
  lemma_6_3_5_21.{u}.2.2 _ isInfinityTopos_spaces.{u}
